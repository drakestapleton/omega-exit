#!/usr/bin/env bash
# Build all Pure Seeded Omega (OM-2) binaries for omega-exit:
#   - omega-exit-server-x86linux  (static x86_64 Linux ELF, zero libc)
#   - omega-exit-server-a64linux  (static AArch64 Linux ELF, zero libc)
#   - omega-exit-client-x86linux  (static x86_64 Linux ELF, zero libc — Linux & Windows WSL 2)
#   - omega-exit-client-a64linux  (static AArch64 Linux ELF, zero libc — Linux ARM64 & Raspberry Pi 5)
#   - omega-exit-client-macos     (native Apple Silicon ARM64 Mach-O, ad-hoc signed)
#   - omega-exit-pool-macos       (native Apple Silicon ARM64 Mach-O multi-VM pool router, ad-hoc signed)
#   - omega-exit-menubar-macos    (native Apple Silicon ARM64 Mach-O AppKit menu bar switcher, ad-hoc signed)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OMC="${OMC:-$HOME/.local/bin/omc}"
NG_BIN="${NG_BIN:-}"
OMEGA_MV_DIR="${OMEGA_MV_DIR:-$HOME/workspace/omega-mv}"
TARGET="${1:-all}"

if [ ! -x "$OMC" ]; then
  echo "error: omc compiler not found at $OMC (set OMC=/path/to/omc)" >&2
  exit 1
fi

mkdir -p "$ROOT/bin"

CRYPTO=(
  "$ROOT/src/crypto/sha256.om"
  "$ROOT/src/crypto/sha512.om"
  "$ROOT/src/crypto/ed25519.om"
  "$ROOT/src/crypto/ed_sign.om"
  "$ROOT/src/crypto/chacha.om"
  "$ROOT/src/crypto/x25519.om"
)

build_linux_pair() {
  local NAME="$1"
  shift
  for ARCH in x86linux a64linux; do
    local HDR="om2"
    if [ "$ARCH" = "x86linux" ]; then
      HDR="target x86linux\nom2"
    fi
    {
      printf "${HDR}\n"
      cat "$@"
    } | "$OMC" > "$ROOT/bin/${NAME}-${ARCH}.tmp"
    chmod 0755 "$ROOT/bin/${NAME}-${ARCH}.tmp"
    mv -f "$ROOT/bin/${NAME}-${ARCH}.tmp" "$ROOT/bin/${NAME}-${ARCH}"
  done
}

build_macos_bin() {
  local NAME="$1"
  shift
  local OUT="$ROOT/bin/${NAME}"
  local SRC_TMP
  SRC_TMP="$(mktemp -t "${NAME}.XXXXXX.om")"
  trap 'rm -f "$SRC_TMP" "${SRC_TMP}.ir" "${SRC_TMP}.opt.ir"' RETURN

  # Try direct `target a64macos` first; fall back to 3-stage Omega NG (`@ng a64 macho`) if needed.
  if {
    printf 'target a64macos\nom2\n'
    cat "$@"
  } | "$OMC" > "${OUT}.tmp" 2>/dev/null && [ -s "${OUT}.tmp" ]; then
    chmod 0755 "${OUT}.tmp"
    mv -f "${OUT}.tmp" "$OUT"
  else
    rm -f "${OUT}.tmp"
    if [ -z "$NG_BIN" ] || [ ! -x "$NG_BIN" ]; then
      if [ -f "$OMEGA_MV_DIR/seed/ng/ng.units" ]; then
        NG_BIN="/tmp/omega-exit-ng-macos"
        if [ ! -x "$NG_BIN" ]; then
          {
            printf 'target a64macos\n'
            while read -r _ p; do
              cat "$OMEGA_MV_DIR/$p"
            done < "$OMEGA_MV_DIR/seed/ng/ng.units"
          } | "$OMC" > "${NG_BIN}.tmp"
          chmod 0755 "${NG_BIN}.tmp"
          if command -v codesign >/dev/null 2>&1; then
            codesign --force --sign - "${NG_BIN}.tmp" >/dev/null 2>&1 || true
          fi
          mv -f "${NG_BIN}.tmp" "$NG_BIN"
        fi
      else
        echo "error: direct target a64macos failed and Omega NG not found (set NG_BIN or OMEGA_MV_DIR)" >&2
        exit 1
      fi
    fi
    {
      printf 'target macos\nom2\n'
      cat "$@"
    } > "$SRC_TMP"
    { printf '@ng front-ir\n'; cat "$SRC_TMP"; } | "$NG_BIN" > "${SRC_TMP}.ir"
    { printf '@ng opt\n'; cat "${SRC_TMP}.ir"; } | "$NG_BIN" > "${SRC_TMP}.opt.ir"
    { printf '@ng a64 macho\n'; cat "${SRC_TMP}.opt.ir"; } | "$NG_BIN" > "${OUT}.tmp"
    chmod 0755 "${OUT}.tmp"
    mv -f "${OUT}.tmp" "$OUT"
  fi

  if [ "$(uname -s)" = "Darwin" ] && command -v codesign >/dev/null 2>&1; then
    codesign --force --sign - "$OUT" >/dev/null
  fi
}

if [ "$TARGET" = "all" ] || [ "$TARGET" = "server" ]; then
  echo "Building omega-exit-server (x86linux + a64linux)..."
  build_linux_pair omega-exit-server "${CRYPTO[@]}" \
    "$ROOT/src/plat_linux.om" \
    "$ROOT/src/util.om" \
    "$ROOT/src/proto.om" \
    "$ROOT/src/dns_linux.om" \
    "$ROOT/src/exit_server.om"
fi

if [ "$TARGET" = "all" ] || [ "$TARGET" = "client-linux" ]; then
  echo "Building omega-exit-client (x86linux + a64linux)..."
  build_linux_pair omega-exit-client "${CRYPTO[@]}" \
    "$ROOT/src/plat_linux.om" \
    "$ROOT/src/util.om" \
    "$ROOT/src/proto_client.om" \
    "$ROOT/src/exit_client_linux.om"
fi

if [ "$TARGET" = "all" ] || [ "$TARGET" = "client-linux" ] || [ "$TARGET" = "pool-linux" ]; then
  echo "Building omega-exit-pool (x86linux + a64linux)..."
  build_linux_pair omega-exit-pool \
    "$ROOT/src/plat_linux.om" \
    "$ROOT/src/util.om" \
    "$ROOT/src/exit_pool_core.om" \
    "$ROOT/src/exit_pool_linux.om"
fi

if [ "$TARGET" = "all" ] || [ "$TARGET" = "client-macos" ]; then
  echo "Building omega-exit-client-macos (a64macos Mach-O)..."
  build_macos_bin omega-exit-client-macos "${CRYPTO[@]}" \
    "$ROOT/src/plat_macos_ng.om" \
    "$ROOT/src/util.om" \
    "$ROOT/src/proto_client.om" \
    "$ROOT/src/exit_client_macos.om"
fi

if [ "$TARGET" = "all" ] || [ "$TARGET" = "client-macos" ] || [ "$TARGET" = "pool-macos" ]; then
  echo "Building omega-exit-pool-macos (a64macos Mach-O)..."
  build_macos_bin omega-exit-pool-macos \
    "$ROOT/src/plat_macos_ng.om" \
    "$ROOT/src/util.om" \
    "$ROOT/src/exit_pool_macos.om"
fi

if [ "$TARGET" = "all" ] || [ "$TARGET" = "client-macos" ] || [ "$TARGET" = "menubar-macos" ]; then
  echo "Building omega-exit-menubar-macos (a64macos Mach-O AppKit menu bar)..."
  build_macos_bin omega-exit-menubar-macos \
    "$ROOT/src/exit_menubar_macos.om"
fi

(
  cd "$ROOT/bin"
  shasum -a 256 \
    omega-exit-server-x86linux \
    omega-exit-server-a64linux \
    omega-exit-client-x86linux \
    omega-exit-client-a64linux \
    omega-exit-pool-x86linux \
    omega-exit-pool-a64linux \
    omega-exit-client-macos \
    omega-exit-pool-macos \
    omega-exit-menubar-macos > SHA256SUMS.txt
)

ls -lh "$ROOT/bin/"
cat "$ROOT/bin/SHA256SUMS.txt"
