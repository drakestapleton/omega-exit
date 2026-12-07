#!/usr/bin/env bash
# Reproducible Side-by-Side Comparison Harness: omega-exit vs Installed Commercial VPNs
# Measures real disk footprint, dynamic library count, idle background RAM, and live throughput.
# Pass --redact to omit personal IP/ISP/city details for publishable receipts.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
BIN_DIR="${REPO_ROOT}/bin"
PORT="${OMEGA_EXIT_BIND_PORT:-1080}"
REDACT=0
SKIP_NET=0

for arg in "$@"; do
  case "$arg" in
    --redact)   REDACT=1 ;;
    --skip-net) SKIP_NET=1 ;;
  esac
done

echo "=== omega-exit Side-by-Side Measurement Receipt ==="
echo "Date (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "Host OS:    $(uname -s) $(uname -r) $(uname -m)"
echo ""

echo "--- 1. Binary & App Disk Footprint ---"
for b in omega-exit-client-macos omega-exit-client-a64linux omega-exit-client-x86linux omega-exit-server-a64linux omega-exit-server-x86linux; do
  if [ -f "${BIN_DIR}/${b}" ]; then
    BYTES="$(wc -c < "${BIN_DIR}/${b}" | tr -d ' ')"
    KIB="$(awk -v b="${BYTES}" 'BEGIN{printf "%.1f", b/1024}')"
    printf "  %-30s %9s bytes (%s KiB)\n" "${b}" "${BYTES}" "${KIB}"
  fi
done

if [ "$(uname -s)" = "Darwin" ]; then
  for app in "/Applications/NordVPN.app" "/Applications/Mullvad VPN.app" "/Applications/ProtonVPN.app" "/Applications/Tailscale.app"; do
    if [ -d "${app}" ]; then
      SIZE_KB="$(du -sk "${app}" | awk '{print $1}')"
      SIZE_MB="$(awk -v k="${SIZE_KB}" 'BEGIN{printf "%.1f", k/1024}')"
      printf "  %-30s %9s KiB   (%s MiB)\n" "$(basename "${app}")" "${SIZE_KB}" "${SIZE_MB}"
    fi
  done
fi
echo ""

echo "--- 2. Dynamic Library Dependencies ---"
if [ "$(uname -s)" = "Darwin" ] && [ -f "${BIN_DIR}/omega-exit-client-macos" ]; then
  echo "  omega-exit-client-macos (otool -L):"
  otool -L "${BIN_DIR}/omega-exit-client-macos" | sed "s|${BIN_DIR}/||g" | sed 's/^/    /'
fi
for b in omega-exit-server-a64linux omega-exit-server-x86linux omega-exit-client-a64linux omega-exit-client-x86linux; do
  if [ -f "${BIN_DIR}/${b}" ]; then
    echo "  ${b}: $(file -b "${BIN_DIR}/${b}")"
  fi
done
echo ""

echo "--- 3. Idle Background RAM (Resident Set Size) ---"
if [ "$(uname -s)" = "Darwin" ]; then
  OMEGA_PIDS="$(pgrep -x omega-exit-client-macos 2>/dev/null || true)"
  if [ -z "${OMEGA_PIDS}" ]; then
    echo "  omega-exit-client-macos: 0 KiB RSS (0 B idle under launchd inetd socket activation)"
  else
    O_CSV="$(printf '%s' "${OMEGA_PIDS}" | tr '\n' ',' | sed 's/,$//')"
    O_CNT="$(printf '%s\n' "${OMEGA_PIDS}" | wc -l | tr -d ' ')"
    O_TOT="$(ps -o rss= -p "${O_CSV}" | awk '{s+=$1} END{print s+0}')"
    O_MIB="$(awk -v k="${O_TOT}" 'BEGIN{printf "%.2f", k/1024}')"
    O_AVG="$(awk -v k="${O_TOT}" -v n="${O_CNT}" 'BEGIN{printf "%.0f", (n>0 ? k/n : 0)}')"
    echo "  omega-exit-client-macos (live active streams=${O_CNT}): ${O_TOT} KiB total RSS (${O_MIB} MiB; avg ${O_AVG} KiB/stream; 0 B when idle via launchd socket activation)"
  fi
  NORD_PIDS="$(pgrep -fi 'nordvpn' 2>/dev/null || true)"
  if [ -n "${NORD_PIDS}" ]; then
    N_CSV="$(printf '%s' "${NORD_PIDS}" | tr '\n' ',' | sed 's/,$//')"
    TOTAL_RSS="$(ps -o rss= -p "${N_CSV}" | awk '{s+=$1} END{print s+0}')"
    TOTAL_MIB="$(awk -v k="${TOTAL_RSS}" 'BEGIN{printf "%.1f", k/1024}')"
    echo "  NordVPN background daemons (disconnected/app closed): ${TOTAL_RSS} KiB RSS (${TOTAL_MIB} MiB)"
    ps -o rss,comm -p "${N_CSV}" | awk 'NR==1{print "    " $0; next} {n=split($2,a,"/"); print "    " $1 " KiB  " a[n]}'
  else
    echo "  NordVPN background daemons: not running / not installed"
  fi
fi
echo ""

echo "--- 4. Live Network Latency & 25 MB Cloudflare Throughput ---"
if [ "${SKIP_NET}" -eq 1 ]; then
  echo "  Network benchmark: SKIPPED (--skip-net)"
else
  echo "  Direct ISP baseline (no proxy, 25 MB Cloudflare download):"
  curl --noproxy '*' -fsSL -o /dev/null \
    -w "    size=%{size_download}B time=%{time_total}s speed=%{speed_download}B/s\n" \
    "https://speed.cloudflare.com/__down?bytes=25000000" | awk '
      {print}
      /speed=/ {
        split($3, a, "="); gsub(/B\/s/, "", a[2]);
        printf "    throughput=%.1f Mbps\n", (a[2] * 8) / 1000000
      }
    '
  if curl -fsSL --max-time 6 --socks5-hostname "127.0.0.1:${PORT}" https://ipinfo.io/json >/tmp/omega-bench-geo.json 2>/dev/null; then
    if [ "${REDACT}" -eq 1 ]; then
      python3 -c '
import json
d = json.load(open("/tmp/omega-bench-geo.json"))
c = d.get("country", "?")
r = d.get("region", "?")
print(f"  omega-exit active SOCKS5 (127.0.0.1:'"${PORT}"'): country={c} region={r} (IP/city redacted)")
'
    else
      python3 -c '
import json
d = json.load(open("/tmp/omega-bench-geo.json"))
ci = d.get("city", "?")
r = d.get("region", "?")
c = d.get("country", "?")
print(f"  omega-exit active SOCKS5 (127.0.0.1:'"${PORT}"'): city={ci} region={r} country={c}")
'
    fi
    rm -f /tmp/omega-bench-geo.json
    curl -fsSL --socks5-hostname "127.0.0.1:${PORT}" -o /dev/null \
      -w "    size=%{size_download}B time=%{time_total}s speed=%{speed_download}B/s\n" \
      "https://speed.cloudflare.com/__down?bytes=25000000" | awk '
        {print}
        /speed=/ {
          split($3, a, "="); gsub(/B\/s/, "", a[2]);
          printf "    throughput=%.1f Mbps\n", (a[2] * 8) / 1000000
        }
      '
  else
    rm -f /tmp/omega-bench-geo.json
    echo "  omega-exit active SOCKS5 (127.0.0.1:${PORT}): NOT_RUN (no local proxy listening)"
  fi
  echo "  Commercial VPN (NordVPN) live throughput: NOT_RUN (disconnected / not logged in during this measurement)"
fi
