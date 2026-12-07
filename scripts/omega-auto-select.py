#!/usr/bin/env python3
"""Parallel global Omega-Exit node prober with anti-flap hysteresis & automatic failover."""
import concurrent.futures
import datetime
import os
import pathlib
import socket
import statistics
import subprocess
import sys
import time

CONFIG_DIR = pathlib.Path(
    os.environ.get(
        "OMEGA_EXIT_CONFIG_DIR",
        os.path.join(os.environ.get("XDG_CONFIG_HOME", os.path.expanduser("~/.config")), "omega-exit"),
    )
)
NODES_FILE = CONFIG_DIR / "nodes.tsv"
ACTIVE_FILE = CONFIG_DIR / "active_node"
CLI_SCRIPT = pathlib.Path(__file__).resolve().parent / "omega-exit"
LOG_FILE = pathlib.Path(os.environ.get("OMEGA_EXIT_AUTO_LOG", "/tmp/omega-exit-auto.log"))
HYSTERESIS_MS = float(os.environ.get("OMEGA_EXIT_HYSTERESIS_MS", "15.0"))
PROBES = 3
TIMEOUT_S = 1.5


def load_nodes():
    if not NODES_FILE.exists():
        return []
    nodes = []
    for raw in NODES_FILE.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("id\t"):
            continue
        parts = line.split("\t")
        if len(parts) >= 4:
            port = int(parts[4]) if len(parts) >= 5 and parts[4].isdigit() else 19430
            nodes.append({
                "id": parts[0],
                "label": parts[1],
                "ip": parts[2],
                "pub": parts[3],
                "port": port,
            })
    return nodes


def probe_node(node):
    rtts = []
    for _ in range(PROBES):
        t0 = time.monotonic()
        try:
            s = socket.create_connection((node["ip"], node["port"]), timeout=TIMEOUT_S)
            rtts.append((time.monotonic() - t0) * 1000.0)
            s.close()
        except Exception:
            pass
    ok = len(rtts)
    med = statistics.median(rtts) if ok > 0 else 9999.0
    score = med + (PROBES - ok) * 500.0
    return {**node, "ok": ok, "median_ms": med, "score": score}


def log_line(msg):
    ts = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    lines = []
    if LOG_FILE.exists():
        lines = LOG_FILE.read_text().splitlines()[-199:]
    lines.append(f"[{ts}] {msg}")
    LOG_FILE.write_text("\n".join(lines) + "\n")


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "switch"
    nodes = load_nodes()
    if not nodes:
        print(f"No exit nodes configured in {NODES_FILE}. Run: omega-exit add-node <id> <label> <ip> <pub> [port]", file=sys.stderr)
        sys.exit(1)

    with concurrent.futures.ThreadPoolExecutor(max_workers=len(nodes)) as pool:
        results = list(pool.map(probe_node, nodes))
    results.sort(key=lambda r: r["score"])

    current = ACTIVE_FILE.read_text().strip() if ACTIVE_FILE.exists() else ""
    cur_res = next((r for r in results if r["id"] == current), None)
    best = results[0]

    if mode == "probe":
        print(f"{'NODE':<8} {'MEDIAN':>9}  {'HEALTH':>6}  {'STATUS':<8}  REGION")
        for r in results:
            rtt_s = f"{r['median_ms']:.1f} ms" if r["ok"] > 0 else "DOWN"
            tag = "ACTIVE" if r["id"] == current else ("BEST" if r["id"] == best["id"] else "")
            print(f"{r['id']:<8} {rtt_s:>9}  {r['ok']}/{PROBES:<4}  {tag:<8}  {r['label']}")
        return

    if best["ok"] == 0:
        log_line("WARN all configured omega-exit nodes unreachable; keeping current config")
        return

    should_switch = False
    if not cur_res or cur_res["ok"] == 0:
        should_switch = True
        reason = f"failover ({current or 'none'} down -> {best['id']} {best['median_ms']:.1f}ms)"
    elif best["id"] != current and (cur_res["score"] - best["score"]) >= HYSTERESIS_MS:
        should_switch = True
        reason = (
            f"faster ({current} {cur_res['median_ms']:.1f}ms -> "
            f"{best['id']} {best['median_ms']:.1f}ms, saved {cur_res['median_ms'] - best['median_ms']:.1f}ms)"
        )
    else:
        reason = f"stay on {current} ({cur_res['median_ms']:.1f}ms; best={best['id']} {best['median_ms']:.1f}ms)"

    log_line(reason)
    if should_switch:
        subprocess.run([str(CLI_SCRIPT), "on", best["id"], "--from-auto"], check=True)
    elif mode == "force-print":
        print(f"Auto-router: {reason}")


if __name__ == "__main__":
    main()
