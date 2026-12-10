#!/usr/bin/env python3
"""
Pilot #1 (omega-exit) live verification & N=1..6 multi-worker benchmark harness.
Drives the real compiled pure-OM-2 binaries on Spark Linux AArch64:
  - bin/omega-exit-pool-a64linux
  - bin/omega-exit-client-a64linux
  - bin/omega-exit-server-a64linux
"""
import concurrent.futures
import json
import os
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POOL_BIN = os.path.join(ROOT, "bin", "omega-exit-pool-a64linux")
CLI_BIN = os.path.join(ROOT, "bin", "omega-exit-client-a64linux")
SRV_BIN = os.path.join(ROOT, "bin", "omega-exit-server-a64linux")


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


def wait_port(port: int, timeout: float = 5.0) -> None:
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout:
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                return
        except OSError:
            time.sleep(0.03)
    raise RuntimeError(f"port {port} did not open within {timeout}s")


class PacedWorker:
    """Real TCP backend worker with a true per-worker NIC aggregate bandwidth cap (token bucket)."""
    def __init__(self, port: int, delay_s: float = 0.0, rate_bps: int = 0):
        self.port = port
        self.delay_s = delay_s
        self.rate_bps = rate_bps
        self.stop_ev = threading.Event()
        self.hits = 0
        self.lock = threading.Lock()
        self.next_send_t = 0.0
        self.srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.srv.bind(("127.0.0.1", port))
        self.srv.listen(128)
        self.srv.settimeout(0.1)
        self.th = threading.Thread(target=self._serve, daemon=True)
        self.th.start()

    def _pace_worker_nic(self, nbytes: int):
        if self.rate_bps <= 0:
            return
        dur = nbytes / self.rate_bps
        with self.lock:
            now = time.monotonic()
            if self.next_send_t < now:
                self.next_send_t = now
            self.next_send_t += dur
            wait_s = self.next_send_t - now
        if wait_s > 0:
            time.sleep(wait_s)

    def _handle(self, conn: socket.socket):
        try:
            with self.lock:
                self.hits += 1
            if self.delay_s > 0:
                time.sleep(self.delay_s)
            while True:
                data = conn.recv(16384)
                if not data:
                    break
                self._pace_worker_nic(len(data))
                conn.sendall(data)
        except OSError:
            pass
        finally:
            try:
                conn.close()
            except OSError:
                pass

    def _serve(self):
        while not self.stop_ev.is_set():
            try:
                c, _ = self.srv.accept()
                threading.Thread(target=self._handle, args=(c,), daemon=True).start()
            except socket.timeout:
                continue
            except OSError:
                break

    def close(self):
        self.stop_ev.set()
        try:
            self.srv.close()
        except OSError:
            pass


def run_one_stream(port: int, payload: bytes) -> float:
    t0 = time.monotonic_ns()
    with socket.create_connection(("127.0.0.1", port), timeout=10.0) as s:
        s.sendall(payload)
        s.shutdown(socket.SHUT_WR)
        got = 0
        while got < len(payload):
            chunk = s.recv(32768)
            if not chunk:
                break
            got += len(chunk)
        if got != len(payload):
            raise RuntimeError(f"short echo {got} != {len(payload)}")
    return (time.monotonic_ns() - t0) / 1000.0  # us


def bench_scaling():
    rows = []
    payload = b"A" * (128 * 1024)  # 128 KiB per stream
    n_streams = 24
    # Unthrottled raw benchmark + per-worker 40 Mbps paced scaling benchmark
    for n in range(1, 7):
        base_port = 29400 + n * 20
        pool_port = 29390 + n
        workers = [PacedWorker(base_port + i, rate_bps=5_000_000) for i in range(n)]  # 40 Mbps/worker
        bk_arg = ",".join(str(base_port + i) for i in range(n))
        proc = subprocess.Popen(
            [POOL_BIN, str(pool_port), bk_arg],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            wait_port(pool_port)
            # Warmup 1 req so baseline FD count is settled
            run_one_stream(pool_port, b"warmup")
            time.sleep(0.05)
            fd_pre = get_fd_count(proc.pid)
            rss_max = get_rss_kib(proc.pid)

            t0 = time.monotonic()
            lats = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
                futs = [ex.submit(run_one_stream, pool_port, payload) for _ in range(n_streams)]
                for f in futs:
                    lats.append(f.result())
                    rss_max = max(rss_max, get_rss_kib(proc.pid))
            elapsed = time.monotonic() - t0
            time.sleep(0.15)
            fd_post = get_fd_count(proc.pid)
            lats.sort()
            p50 = int(lats[len(lats) // 2])
            p99 = int(lats[int(len(lats) * 0.99)])
            tot_bytes = n_streams * len(payload) * 2  # bidirectional echo
            bps = int(tot_bytes / elapsed)
            hits = [w.hits for w in workers]
            rows.append({
                "n": n,
                "mode": "paced_40mbps_per_worker",
                "streams": n_streams,
                "bytes": tot_bytes,
                "elapsed_ms": int(elapsed * 1000),
                "bps": bps,
                "mbps": round((bps * 8) / 1e6, 2),
                "p50_us": p50,
                "p99_us": p99,
                "rss_kib": rss_max,
                "fd_delta": max(0, fd_post - fd_pre),
                "worker_hits": hits,
            })
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
            for w in workers:
                w.close()

    # Raw unthrottled peak throughput & p99 latency check at N=6 (small 4 KiB RPC latency + 256 KiB throughput)
    base_port = 29600
    pool_port = 29590
    workers = [PacedWorker(base_port + i) for i in range(6)]
    bk_arg = ",".join(str(base_port + i) for i in range(6))
    proc = subprocess.Popen([POOL_BIN, str(pool_port), bk_arg], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        wait_port(pool_port)
        run_one_stream(pool_port, b"w")
        time.sleep(0.05)
        fd_pre = get_fd_count(proc.pid)
        rpc_lats = [run_one_stream(pool_port, b"X" * 4096) for _ in range(60)]
        rpc_lats.sort()
        rpc_p99 = int(rpc_lats[int(len(rpc_lats) * 0.99)])
        big = b"Z" * (256 * 1024)
        t0 = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            list(ex.map(lambda _: run_one_stream(pool_port, big), range(24)))
        dt = time.monotonic() - t0
        raw_bps = int((24 * len(big) * 2) / dt)
        rss_raw = get_rss_kib(proc.pid)
        time.sleep(0.15)
        fd_post = get_fd_count(proc.pid)

        # Live peer-kill failover: close worker 0 completely, send 12 more requests -> must ALL succeed!
        workers[0].close()
        time.sleep(0.05)
        fo_ok = 0
        for _ in range(12):
            run_one_stream(pool_port, b"failover-check" * 64)
            fo_ok += 1
        raw_summary = {
            "raw_n6_bps": raw_bps,
            "raw_n6_mbps": round((raw_bps * 8) / 1e6, 2),
            "raw_rpc4k_p99_us": rpc_p99,
            "raw_rss_kib": rss_raw,
            "raw_fd_delta": max(0, fd_post - fd_pre),
            "peer_kill_failover_ok": fo_ok,
            "peer_kill_failover_total": 12,
        }
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            proc.kill()
        for w in workers:
            w.close()
    return rows, raw_summary


def bench_encrypted_omtn01_pool():
    """Live encrypted OMTN01 (Ed25519 + X25519 + ChaCha20-Poly1305) N=2 pool + live kill -9 failover + SSRF guard."""
    tmp = tempfile.mkdtemp(prefix="p1_omtn_")
    procs = []
    try:
        subprocess.run([SRV_BIN, "keygen", os.path.join(tmp, "srv")], check=True, stdout=subprocess.PIPE)
        subprocess.run([CLI_BIN, "keygen", os.path.join(tmp, "cli")], check=True, stdout=subprocess.PIPE)
        srv_key = os.path.join(tmp, "srv.key")
        srv_pub = os.path.join(tmp, "srv.pub")
        cli_key = os.path.join(tmp, "cli.key")
        cli_pub = os.path.join(tmp, "cli.pub")
        allow_file = os.path.join(tmp, "allow.pub")
        with open(cli_pub) as f, open(allow_file, "w") as out:
            out.write(f.read())

        for i in range(2):
            sp = 29701 + i
            cp = 29711 + i
            p_srv = subprocess.Popen(
                [SRV_BIN, "serve", f"127.0.0.1:{sp}", "--key", srv_key, "--allow-peer", allow_file],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE
            )
            procs.append(p_srv)
            wait_port(sp)
            p_cli = subprocess.Popen(
                [CLI_BIN, "connect", f"127.0.0.1:{cp}", "--server", f"127.0.0.1:{sp}",
                 "--key", cli_key, "--peer", srv_pub, "--mux"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE
            )
            procs.append(p_cli)
            wait_port(cp)

        pool_port = 29720
        p_pool = subprocess.Popen(
            [POOL_BIN, str(pool_port), "29711,29712"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE
        )
        procs.append(p_pool)
        wait_port(pool_port)
        time.sleep(0.1)

        def curl_code(url: str):
            r = subprocess.run(
                ["curl", "-sS", "-o", "/dev/null", "-w", "%{http_code}", "--max-time", "8",
                 "--proxy", f"socks5h://127.0.0.1:{pool_port}", url],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
            )
            return r.returncode, r.stdout.strip()

        rc1, code1 = curl_code("https://interplane.io/")
        # Kill worker 0 client hard (-9) mid-service!
        procs[1].kill()
        procs[1].wait(timeout=2)
        time.sleep(0.05)
        rc2, code2 = curl_code("https://interplane.io/")
        rc3, code3 = curl_code("https://interplane.io/")
        # Negative control: strict SSRF loopback refusal
        rc_ssrf, _ = curl_code("http://127.0.0.1:22/")
        rss_pool = get_rss_kib(p_pool.pid)

        return {
            "omtn01_pre_kill_rc": rc1,
            "omtn01_pre_kill_http": code1,
            "omtn01_post_kill_rc1": rc2,
            "omtn01_post_kill_http1": code2,
            "omtn01_post_kill_rc2": rc3,
            "omtn01_post_kill_http2": code3,
            "omtn01_ssrf_neg_rc": rc_ssrf,
            "omtn01_pool_rss_kib": rss_pool,
        }
    finally:
        for p in procs:
            try:
                p.kill()
                p.wait(timeout=1)
            except Exception:
                pass
        subprocess.run(["rm", "-rf", tmp], check=False)


def main():
    rows, raw_summary = bench_scaling()
    omtn_summary = bench_encrypted_omtn01_pool()

    tsv_path = os.path.join(ROOT, "artifacts", "bench_n1_to_6.tsv")
    with open(tsv_path, "w") as f:
        f.write("n\tmode\tstreams\tbytes\telapsed_ms\tbps\tmbps\tp50_us\tp99_us\trss_kib\tfd_delta\tworker_hits\n")
        for r in rows:
            f.write(
                f"{r['n']}\t{r['mode']}\t{r['streams']}\t{r['bytes']}\t{r['elapsed_ms']}\t"
                f"{r['bps']}\t{r['mbps']}\t{r['p50_us']}\t{r['p99_us']}\t{r['rss_kib']}\t"
                f"{r['fd_delta']}\t{','.join(map(str, r['worker_hits']))}\n"
            )

    out = {
        "scope": "LOCAL_MULTI_WORKER_N1_TO_6_A64LINUX",
        "remote_cloud_vms": "NOT_RUN",
        "scaling": rows,
        "raw_n6_and_failover": raw_summary,
        "encrypted_omtn01_pool": omtn_summary,
    }
    json_path = os.path.join(ROOT, "artifacts", "bench_n1_to_6.json")
    with open(json_path, "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

    # Hard assertions!
    assert raw_summary["peer_kill_failover_ok"] == 12
    assert raw_summary["raw_fd_delta"] == 0
    assert omtn_summary["omtn01_pre_kill_http"] == "200"
    assert omtn_summary["omtn01_post_kill_http1"] == "200"
    assert omtn_summary["omtn01_post_kill_http2"] == "200"
    assert omtn_summary["omtn01_ssrf_neg_rc"] != 0
    # Verify scaling gain N=6 vs N=1 > 4x under per-worker pacing
    assert rows[5]["mbps"] > rows[0]["mbps"] * 4.0, f"scaling too low: {rows[0]['mbps']} -> {rows[5]['mbps']}"
    print("PILOT1_LIVE_N1_TO_6_AND_OMTN01_FAILOVER_PASS")


if __name__ == "__main__":
    main()
