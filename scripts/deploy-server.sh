#!/usr/bin/env bash
# Turnkey installer for omega-exit-server on any Linux VPS (x86_64 or ARM64) or Raspberry Pi 5.
# Run on the exit server as root (or via sudo):
#   sudo ./scripts/deploy-server.sh --allow-peer <64-hex-client-pubkey> [--bind <ip>] [--port 19430]
set -euo pipefail

BIND_IP=""
PORT="19430"
PEER_PUB=""
BIN_SRC=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --allow-peer) PEER_PUB="$2"; shift 2 ;;
    --bind)       BIND_IP="$2"; shift 2 ;;
    --port)       PORT="$2"; shift 2 ;;
    --bin)        BIN_SRC="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: sudo $0 --allow-peer <64-hex-client-pubkey> [--bind <interface_ip>] [--port 19430] [--bin /path/to/bin]"
      exit 0
      ;;
    *) echo "Unknown arg: $1" >&2; exit 2 ;;
  esac
done

if [ "$(id -u)" -ne 0 ]; then
  echo "Please run as root (e.g. sudo $0 ...)" >&2
  exit 1
fi

if [ -z "${PEER_PUB}" ] || [ "${#PEER_PUB}" -ne 64 ]; then
  echo "Error: --allow-peer requires your 64-hex client public key (from 'omega-exit init')." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
ARCH="$(uname -m)"

if [ -z "${BIN_SRC}" ]; then
  case "${ARCH}" in
    x86_64)        BIN_SRC="${REPO_ROOT}/bin/omega-exit-server-x86linux" ;;
    aarch64|arm64) BIN_SRC="${REPO_ROOT}/bin/omega-exit-server-a64linux" ;;
    *) echo "Unsupported Linux arch: ${ARCH}" >&2; exit 1 ;;
  esac
fi

if [ ! -x "${BIN_SRC}" ]; then
  echo "Server binary not found at ${BIN_SRC}." >&2
  exit 1
fi

if [ -z "${BIND_IP}" ]; then
  BIND_IP="$(ip -4 route get 1.1.1.1 2>/dev/null | awk '{for(i=1;i<=NF;i++) if($i=="src") {print $(i+1); exit}}')"
fi

if [ -z "${BIND_IP}" ] || [ "${BIND_IP}" = "0.0.0.0" ]; then
  echo "Error: could not detect explicit interface IPv4 address (pass --bind <ip>; 0.0.0.0 wildcard is refused by design)." >&2
  exit 1
fi

install -m 0755 "${BIN_SRC}" /usr/local/bin/omega-exit-server
/usr/local/bin/omega-exit-server selftest

mkdir -p /etc/omega-exit
chmod 700 /etc/omega-exit

if [ ! -f /etc/omega-exit/server.key ]; then
  umask 077
  /usr/local/bin/omega-exit-server keygen /etc/omega-exit/server
  chmod 600 /etc/omega-exit/server.key
  chmod 644 /etc/omega-exit/server.pub
fi

touch /etc/omega-exit/peers.pub
chmod 600 /etc/omega-exit/peers.pub
if ! grep -qx "${PEER_PUB}" /etc/omega-exit/peers.pub; then
  printf '%s\n' "${PEER_PUB}" >> /etc/omega-exit/peers.pub
fi

cat > /etc/systemd/system/omega-exit-server.service <<EOF
[Unit]
Description=Pure-Omega Encrypted Exit Server (OMTN01)
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
ExecStart=/usr/local/bin/omega-exit-server serve ${BIND_IP}:${PORT} --key /etc/omega-exit/server.key --allow-peer /etc/omega-exit/peers.pub
Restart=always
RestartSec=2
NoNewPrivileges=true
ProtectSystem=strict
ProtectHome=true
PrivateTmp=true
ReadOnlyPaths=/etc/omega-exit

[Install]
WantedBy=multi-user.target
EOF

systemctl daemon-reload
systemctl enable --now omega-exit-server.service
systemctl --no-pager --full status omega-exit-server.service | head -n 15

SRV_PUB="$(cat /etc/omega-exit/server.pub)"
echo ""
echo "=== omega-exit-server LIVE ==="
echo "Listening on: ${BIND_IP}:${PORT}"
echo "Server pubkey: ${SRV_PUB}"
echo ""
echo "1. Open TCP port ${PORT} in your cloud firewall / ufw:"
echo "   sudo ufw allow ${PORT}/tcp"
echo ""
echo "2. On your laptop, register this exit node (replace <PUBLIC_IP> with this server's public IPv4):"
echo "   ./scripts/omega-exit add-node mynode \"My Exit Node\" <PUBLIC_IP> ${SRV_PUB} ${PORT}"
echo "   ./scripts/omega-exit on mynode"
