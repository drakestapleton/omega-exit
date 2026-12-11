#!/usr/bin/env bash
# Verification gate for omega-exit (legal pins, binary hashes, self-tests, and PII/secret scan).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Canonical LICENSE & NOTICE check ==="
LIC_SHA="$(shasum -a 256 LICENSE | awk '{print $1}')"
EXP_SHA="c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2"
if [ "$LIC_SHA" != "$EXP_SHA" ]; then
  echo "FAIL: LICENSE SHA-256 mismatch ($LIC_SHA != $EXP_SHA)" >&2
  exit 1
fi
[ ! -e LICENSE.md ] && [ ! -e LICENSE.txt ]
grep -q 'Apache-2.0 WITH LLVM-exception' NOTICE
echo "PASS: canonical Apache-2.0 WITH LLVM-exception LICENSE & NOTICE verified"

echo "=== 2. Binary SHA256SUMS check ==="
(cd bin && shasum -a 256 -c SHA256SUMS.txt)

echo "=== 3. Evidence SHA256SUMS check (if present) ==="
if [ -f docs/evidence/SHA256SUMS.txt ]; then
  shasum -a 256 -c docs/evidence/SHA256SUMS.txt
fi

echo "=== 4. Platform native self-check ==="
OS="$(uname -s)"
ARCH="$(uname -m)"
if [ "$OS" = "Darwin" ] && [ "$ARCH" = "arm64" ]; then
  OMEGA_EXIT_CHECK=1 ./bin/omega-exit-client-macos
  OUT="$(OMEGA_EXIT_KEYGEN=1 ./bin/omega-exit-client-macos)"
  SLEN="$(printf '%s\n' "$OUT" | awk -F= '/^SEED=/{print length($2)}')"
  PLEN="$(printf '%s\n' "$OUT" | awk -F= '/^PUB=/{print length($2)}')"
  if [ "$SLEN" -ne 64 ] || [ "$PLEN" -ne 64 ]; then
    echo "FAIL: macOS pure-OM keygen invalid lengths ($SLEN, $PLEN)" >&2
    exit 1
  fi
  OMEGA_EXIT_CHECK=1 ./bin/omega-exit-pool-macos
  OMEGA_EXIT_CHECK=1 ./bin/omega-exit-menubar-macos
  echo "PASS: macOS pure-OM client + pool + menubar check + keygen (64-hex seed & pubkey)"
elif [ "$OS" = "Linux" ]; then
  BIN_SUF="x86linux"
  [ "$ARCH" = "aarch64" ] || [ "$ARCH" = "arm64" ] && BIN_SUF="a64linux"
  ./bin/omega-exit-server-"$BIN_SUF" selftest
  ./bin/omega-exit-client-"$BIN_SUF" selftest
fi

echo "=== 5. Zero-PII & Zero-Secrets hygiene check ==="
# Ensure no personal IPs, personal emails, cloud project IDs, or private home paths appear anywhere in tracked/repo files.
FORBIDDEN='(74\.167\.|35\.215\.|dhgmonkey94|gen-lang-client-0956833976|/Users/drakestapleton|personal/secrets|d2df058678264e3e3655575db4decdcab0dd9f942fe476ac1ccf0fc3fe23d399|gobrightspeed|Springfield, Missouri)'
if grep -rnE --exclude-dir=.git --exclude='verify.sh' "$FORBIDDEN" .; then
  echo "FAIL: forbidden personal/secret pattern matched above!" >&2
  exit 1
fi
echo "PASS: zero personal IPs, emails, cloud IDs, or keys found"
echo "ALL_LOCAL_CHECKS_PASS"
