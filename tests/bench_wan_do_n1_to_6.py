#!/usr/bin/env python3
"""
Pilot #1 (omega-exit) REAL Multi-Region Cloud WAN N=1..6 Benchmark & Remote Failover Harness.
Provisions 6 ephemeral DigitalOcean Ubuntu droplets across 6 regions, deploys the compiled
pure seeded OM-2 bin/omega-exit-server-x86linux binary to all 6 VMs, drives encrypted OMTN01
tunnels through bin/omega-exit-client-a64linux --mux and bin/omega-exit-pool-a64linux, measures
N=1..6 real WAN throughput/p99/RSS/FD-delta + remote kill -9 failover, and unconditionally
destroys all 6 droplets on exit (zero lingering billing, zero raw IPs written to output artifacts).
"""
import concurrent.futures
import json
import os
import socket
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POOL_BIN = os.path.join(ROOT, "bin", "omega-exit-pool-a64linux")
CLI_BIN = os.path.join(ROOT, "bin", "omega-exit-client-a64linux")
SRV_X86 = os.path.join(ROOT, "bin", "omega-exit-server-x86linux")
SRV_A64 = os.path.join(ROOT, "bin", "omega-exit-server-a64linux")
DO_SSH_KEY_ID = "61515889"
DO_SSH_KEY_PATH = os.path.expanduser("~/.ssh/id_ed25519_digitalocean")
TAG = "p2126-pilot1-ephemeral"
REGIONS = ["nyc3", "tor1", "nyc3", "tor1", "lon1", "fra1"]
FALLBACK_REGIONS = ["nyc3", "tor1", "lon1", "fra1"]
REMOTE_PORT = 4433
PAYLOAD_URL = "https://speed.cloudflare.com/__down?bytes=2000000"
PROBE_URL = "https://interplane.io/"


def run(cmd, check=True, timeout=180):
    return subprocess.run(cmd, check=check, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout)


def get_rss_kib(pid: int) -> int:
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return 0


def get_fd_count(pid: int) -> int:
    try:
        return len(os.listdir(f"/proc/{pid}/fd"))
    except OSError:
        return -1


def wait_port(host: str, port: int, timeout: float = 15.0) -> None:
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout:
        try:
            with socket.create_connection((host, port), timeout=1.0):
                return
        except OSError:
            time.sleep(0.15)
    raise RuntimeError(f"{host}:{port} did not open within {timeout}s")


def create_one_droplet(idx: int, region: str, fallbacks=None):
    cands = [region] + list(fallbacks or [])
    last_err = ""
    for reg in cands:
        name = f"p2126-exit-{idx+1}-{reg}"
        for size in ("s-1vcpu-1gb", "s-1vcpu-512mb-10gb"):
            r = run([
                "doctl", "compute", "droplet", "create", name,
                "--region", reg,
                "--size", size,
                "--image", "ubuntu-24-04-x64",
                "--ssh-keys", DO_SSH_KEY_ID,
                "--tag-names", TAG,
                "--wait",
                "--format", "ID,Name,PublicIPv4,Region,Status",
                "--no-header",
            ], check=False, timeout=240)
            if r.returncode == 0 and r.stdout.strip():
                parts = r.stdout.strip().split()
                return {"idx": idx, "id": parts[0], "name": parts[1], "ip": parts[2], "region": reg, "size": size}
            last_err = r.stderr.strip()
            time.sleep(1.0)
    raise RuntimeError(f"failed to create droplet idx={idx} ({cands}): {last_err}")


def wait_ssh_and_deploy(vm: dict, srv_key: str, cli_pub: str):
    ip = vm["ip"]
    ssh_base = [
        "ssh", "-i", DO_SSH_KEY_PATH,
        "-o", "StrictHostKeyChecking=no",
        "-o", "UserKnownHostsFile=/dev/null",
        "-o", "BatchMode=yes",
        "-o", "ConnectTimeout=8",
        f"root@{ip}",
    ]
    # Wait for SSH
    t0 = time.monotonic()
    while time.monotonic() - t0 < 90:
        r = run(ssh_base + ["echo READY"], check=False, timeout=15)
        if r.returncode == 0 and "READY" in r.stdout:
            break
        time.sleep(2.0)
    else:
        raise RuntimeError(f"SSH timeout on {vm['region']}")

    scp_base = [
        "scp", "-i", DO_SSH_KEY_PATH,
        "-o", "StrictHostKeyChecking=no",
        "-o", "UserKnownHostsFile=/dev/null",
        "-o", "BatchMode=yes",
        "-o", "ConnectTimeout=10",
    ]
    run(scp_base + [SRV_X86, f"root@{ip}:/tmp/omexitd"], timeout=60)
    run(scp_base + [srv_key, cli_pub, f"root@{ip}:/tmp/"], timeout=60)
    remote_cmd = (
        "chmod +x /tmp/omexitd && "
        "chmod 600 /tmp/srv.key && "
        f"setsid -f /tmp/omexitd serve {ip}:4433 "
        "--key /tmp/srv.key --allow-peer /tmp/cli.pub --workers 4 "
        ">/tmp/exit-srv.log 2>&1 </dev/null && sleep 0.4 && pgrep -x omexitd >/dev/null"
    )
    run(ssh_base + [remote_cmd], timeout=30)
    wait_port(ip, REMOTE_PORT, timeout=15.0)
    # Measure raw TCP connect RTT from Spark to remote VM
    rtts = []
    for _ in range(3):
        ts = time.monotonic_ns()
        with socket.create_connection((ip, REMOTE_PORT), timeout=5.0):
            pass
        rtts.append((time.monotonic_ns() - ts) / 1e6)
    vm["tcp_rtt_ms"] = round(sorted(rtts)[1], 2)
    return vm


def curl_via_socks(port: int, url: str, timeout: int = 25):
    t0 = time.monotonic_ns()
    r = subprocess.run(
        ["curl", "-sS", "-o", "/dev/null",
         "-w", "%{http_code} %{size_download}",
         "--max-time", str(timeout),
         "--proxy", f"socks5h://127.0.0.1:{port}", url],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout + 5
    )
    dt_ms = (time.monotonic_ns() - t0) / 1e6
    parts = r.stdout.strip().split()
    code = parts[0] if len(parts) >= 1 else "000"
    nbytes = int(parts[1]) if len(parts) >= 2 and parts[1].isdigit() else 0
    return r.returncode, code, nbytes, dt_ms


def cleanup_droplets(vms):
    ids = [v["id"] for v in vms if v.get("id")]
    if ids:
        print(f"Cleaning up {len(ids)} ephemeral DigitalOcean droplets...", flush=True)
        run(["doctl", "compute", "droplet", "delete", "-f"] + ids, check=False, timeout=120)
    # Sweep any tagged stragglers
    r = run(["doctl", "compute", "droplet", "list", "--tag-name", TAG, "--format", "ID", "--no-header"], check=False, timeout=30)
    extra = [line.strip() for line in r.stdout.splitlines() if line.strip()]
    if extra:
        run(["doctl", "compute", "droplet", "delete", "-f"] + extra, check=False, timeout=120)


def main():
    tmp = tempfile.mkdtemp(prefix="p2126_wan_")
    vms = []
    cli_procs = []
    try:
        # Generate fresh mutual-auth Ed25519 keypairs for this ephemeral cloud run
        run([SRV_A64, "keygen", os.path.join(tmp, "srv")])
        run([CLI_BIN, "keygen", os.path.join(tmp, "cli")])
        srv_key = os.path.join(tmp, "srv.key")
        srv_pub = os.path.join(tmp, "srv.pub")
        cli_key = os.path.join(tmp, "cli.key")
        cli_pub = os.path.join(tmp, "cli.pub")

        print(f"Provisioning 6 DigitalOcean droplets across {REGIONS}...", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            futs = [
                ex.submit(create_one_droplet, i, reg, [FALLBACK_REGIONS[i % len(FALLBACK_REGIONS)]])
                for i, reg in enumerate(REGIONS)
            ]
            for f in futs:
                vms.append(f.result())
        vms.sort(key=lambda v: v["idx"])
        print("All 6 droplets active. Deploying pure-OM-2 omega-exit-server-x86linux in parallel...", flush=True)

        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            list(ex.map(lambda v: wait_ssh_and_deploy(v, srv_key, cli_pub), vms))

        # Start 6 local pure-OM-2 encrypted OMTN01 tunnel clients (--mux) on ports 29801..29806
        for i, v in enumerate(vms):
            lport = 29801 + i
            v["local_port"] = lport
            p = subprocess.Popen(
                [CLI_BIN, "connect", f"127.0.0.1:{lport}",
                 "--server", f"{v['ip']}:{REMOTE_PORT}",
                 "--key", cli_key, "--peer", srv_pub, "--mux"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE
            )
            cli_procs.append(p)
            wait_port("127.0.0.1", lport, timeout=10.0)

        # Verify each individual remote VM end-to-end encrypted HTTPS 200
        per_vm = []
        for v in vms:
            rc, code, nbytes, dt_ms = curl_via_socks(v["local_port"], PROBE_URL, timeout=15)
            per_vm.append({
                "region": v["region"],
                "size": v["size"],
                "tcp_rtt_ms": v["tcp_rtt_ms"],
                "probe_rc": rc,
                "probe_http": code,
                "probe_bytes": nbytes,
                "probe_ms": round(dt_ms, 2),
            })
            print(f"  VM {v['region']}: tcp_rtt={v['tcp_rtt_ms']}ms https={code} bytes={nbytes} t={dt_ms:.1f}ms", flush=True)
            assert code == "200", f"VM {v['region']} failed HTTPS probe: rc={rc} http={code}"

        # N=1..6 Multi-VM Cloud WAN Scaling Benchmark via omega-exit-pool-a64linux
        scaling = []
        n_streams = 12
        for n in range(1, 7):
            pool_port = 29850 + n
            bk_ports = ",".join(str(vms[i]["local_port"]) for i in range(n))
            active_regions = [vms[i]["region"] for i in range(n)]
            p_pool = subprocess.Popen(
                [POOL_BIN, str(pool_port), bk_ports],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE
            )
            try:
                wait_port("127.0.0.1", pool_port, timeout=5.0)
                # Warmup 1 small probe
                wrc, wcode, _, _ = curl_via_socks(pool_port, PROBE_URL, timeout=15)
                assert wcode == "200"
                time.sleep(0.1)
                fd_pre = get_fd_count(p_pool.pid)
                rss_max = get_rss_kib(p_pool.pid)

                t0 = time.monotonic()
                results = []
                with concurrent.futures.ThreadPoolExecutor(max_workers=n_streams) as ex:
                    futs = [ex.submit(curl_via_socks, pool_port, PAYLOAD_URL, 30) for _ in range(n_streams)]
                    for f in futs:
                        results.append(f.result())
                        rss_max = max(rss_max, get_rss_kib(p_pool.pid))
                elapsed = time.monotonic() - t0
                time.sleep(0.2)
                fd_post = get_fd_count(p_pool.pid)

                ok_cnt = sum(1 for rc, code, nb, _ in results if rc == 0 and code == "200" and nb == 2000000)
                tot_bytes = sum(nb for _, code, nb, _ in results if code == "200")
                lats = sorted(dt for _, _, _, dt in results)
                p50 = round(lats[len(lats) // 2], 2)
                p99 = round(lats[int(len(lats) * 0.99)], 2)
                bps = int(tot_bytes / elapsed) if elapsed > 0 else 0
                mbps = round((bps * 8) / 1e6, 2)
                row = {
                    "n": n,
                    "regions": active_regions,
                    "streams": n_streams,
                    "ok_streams": ok_cnt,
                    "total_bytes": tot_bytes,
                    "elapsed_ms": int(elapsed * 1000),
                    "bps": bps,
                    "mbps": mbps,
                    "p50_ms": p50,
                    "p99_ms": p99,
                    "pool_rss_kib": rss_max,
                    "pool_fd_delta": max(0, fd_post - fd_pre),
                }
                scaling.append(row)
                print(f"  WAN N={n} ({','.join(active_regions)}): {mbps} Mbps ({ok_cnt}/{n_streams} ok) p50={p50}ms p99={p99}ms rss={rss_max}KiB fd_delta={row['pool_fd_delta']}", flush=True)
            finally:
                p_pool.terminate()
                try:
                    p_pool.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    p_pool.kill()

        # Live Remote VM Hard-Kill Failover (N=6 -> kill nyc1 remote server + client -> 6/6 HTTP 200!)
        pool_port = 29870
        bk_ports = ",".join(str(v["local_port"]) for v in vms)
        p_pool = subprocess.Popen([POOL_BIN, str(pool_port), bk_ports], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            wait_port("127.0.0.1", pool_port, timeout=5.0)
            rc_pre, code_pre, _, _ = curl_via_socks(pool_port, PROBE_URL, timeout=15)
            # Hard-kill VM 0 remote server over SSH AND kill local client 0!
            run([
                "ssh", "-i", DO_SSH_KEY_PATH,
                "-o", "StrictHostKeyChecking=no", "-o", "UserKnownHostsFile=/dev/null",
                "-o", "BatchMode=yes", "-o", "ConnectTimeout=8",
                f"root@{vms[0]['ip']}", "pkill -9 -x omexitd || true"
            ], check=False, timeout=15)
            cli_procs[0].kill()
            cli_procs[0].wait(timeout=2)
            time.sleep(0.1)
            fo_ok = 0
            for _ in range(6):
                rc_f, code_f, _, _ = curl_via_socks(pool_port, PROBE_URL, timeout=15)
                if rc_f == 0 and code_f == "200":
                    fo_ok += 1
            # Negative control: strict remote SSRF refusal on live cloud exit VMs
            rc_ssrf, _, _, _ = curl_via_socks(pool_port, "http://169.254.169.254/metadata/v1/", timeout=10)
            failover = {
                "killed_region": vms[0]["region"],
                "pre_kill_http": code_pre,
                "post_kill_http200_ok": fo_ok,
                "post_kill_total": 6,
                "cloud_metadata_ssrf_neg_rc": rc_ssrf,
            }
            print(f"  WAN FAILOVER (killed {vms[0]['region']}): pre={code_pre} post={fo_ok}/6 HTTP 200, metadata_ssrf_rc={rc_ssrf}", flush=True)
        finally:
            p_pool.terminate()
            try:
                p_pool.wait(timeout=2)
            except subprocess.TimeoutExpired:
                p_pool.kill()

        # Write sanitized public artifacts (ZERO raw IP addresses!)
        out = {
            "scope": "LIVE_CLOUD_WAN_DIGITALOCEAN_N1_TO_6",
            "provider": "DigitalOcean",
            "protocol": "OMTN01 (Ed25519 + X25519 + ChaCha20-Poly1305) over public Internet",
            "payload_url": PAYLOAD_URL,
            "per_vm_probes": per_vm,
            "scaling": scaling,
            "remote_kill_failover": failover,
        }
        with open(os.path.join(ROOT, "artifacts", "bench_wan_n1_to_6.json"), "w") as f:
            json.dump(out, f, indent=2)
        with open(os.path.join(ROOT, "artifacts", "bench_wan_n1_to_6.tsv"), "w") as f:
            f.write("n\tregions\tstreams\tok_streams\ttotal_bytes\telapsed_ms\tbps\tmbps\tp50_ms\tp99_ms\tpool_rss_kib\tpool_fd_delta\n")
            for r in scaling:
                f.write(
                    f"{r['n']}\t{','.join(r['regions'])}\t{r['streams']}\t{r['ok_streams']}\t"
                    f"{r['total_bytes']}\t{r['elapsed_ms']}\t{r['bps']}\t{r['mbps']}\t"
                    f"{r['p50_ms']}\t{r['p99_ms']}\t{r['pool_rss_kib']}\t{r['pool_fd_delta']}\n"
                )
        assert failover["pre_kill_http"] == "200"
        assert failover["post_kill_http200_ok"] == 6
        assert failover["cloud_metadata_ssrf_neg_rc"] != 0
        print("PILOT1_LIVE_CLOUD_WAN_N1_TO_6_PASS", flush=True)
    finally:
        for p in cli_procs:
            try:
                p.kill()
                p.wait(timeout=1)
            except Exception:
                pass
        cleanup_droplets(vms)
        subprocess.run(["rm", "-rf", tmp], check=False)


if __name__ == "__main__":
    main()
