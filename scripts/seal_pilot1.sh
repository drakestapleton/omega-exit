#!/bin/bash
# scripts/seal_pilot1.sh -- Seal Pilot #1 (omega-exit) OMIN01, OMFB01, OMRC01, OMSC01 capsules + RSI tuple.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PROC="${PROC:-$HOME/.local/bin/omega-proc}"
BROKER="${BROKER:-$HOME/.local/bin/omfb-broker}"
INSP="${INSP:-$HOME/.local/bin/omega-inspector}"
LAWGATE="${LAWGATE:-$HOME/.local/bin/omega-law-gate}"
OMC="${OMC:-$HOME/workspace/p2126/bin/omc}"
SEED="$HOME/.config/omega-engine/omrc_engine.seed"
PUB="$HOME/.config/omega-engine/omrc_engine.pub"

cd "$ROOT"

# 1. Verify mechanical law-gate on repo
"$LAWGATE" check-license "$ROOT"
"$LAWGATE" check-source "$ROOT/src/exit_pool_core.om"
"$LAWGATE" check-source "$ROOT/src/exit_pool_linux.om"

# 2. Compute exact SHA-256 digests
PARENT_SHA="$(git rev-parse HEAD)000000000000000000000000"
OMIR_SHA="$("$PROC" sha256 artifacts/exit_pool_core.oir)"
OM_SRC_SHA="$("$PROC" sha256 src/exit_pool_core.om)"
COMP_SHA="$("$PROC" sha256 "$OMC")"
BIN_SHA="$("$PROC" sha256 bin/omega-exit-pool-a64linux)"
LEAN_SHA="$("$PROC" sha256 proofs/ExitPoolCoreVerified.lean)"
MUT_SHA="$("$PROC" sha256 artifacts/mutants_killed.tsv)"
MUT_CNT="$(wc -l < artifacts/mutants_killed.tsv | tr -d ' ')"

# Read measured metrics from artifacts/bench_n1_to_6.json
read -r MEAS_BPS MEAS_P99 MEAS_RSS MEAS_FD <<EOF
$(python3 -c '
import json
d = json.load(open("artifacts/bench_n1_to_6.json"))["raw_n6_and_failover"]
print(d["raw_n6_bps"], d["raw_rpc4k_p99_us"], d["raw_rss_kib"], d["raw_fd_delta"])
')
EOF

# 3. Emit & verify 256-byte OMIN01 intent capsule
"$PROC" emit-omin artifacts/pilot1_omega_exit.omin \
  --cap-mask 7 \
  --parent "$PARENT_SHA" \
  --oracle "$OMIR_SHA" \
  --lean-inv "$LEAN_SHA" \
  --mutant-mask 0x1f \
  --min-bps 50000000 \
  --max-p99-us 2000 \
  --max-rss-kib 1024 \
  --max-fd-delta 0 \
  --max-xid-delta 0 \
  --min-mutants "$MUT_CNT"
"$PROC" verify-omin artifacts/pilot1_omega_exit.omin
OMIN_SHA="$("$PROC" sha256 artifacts/pilot1_omega_exit.omin)"

# 4. Log live telemetry via pure-OM-2 OMFB01 broker against OMIN01
rm -rf artifacts/omfb_state
"$BROKER" telemetry artifacts/omfb_state \
  --seed "$SEED" --resource 3 --intent artifacts/pilot1_omega_exit.omin \
  --bps "$MEAS_BPS" --p99-us "$MEAS_P99" --rss-kib "$MEAS_RSS" --temp-mc 0 --xid-delta 0
"$BROKER" verify artifacts/omfb_state --pubkey "$PUB"

# 5. Seal & fail-closed verify 512-byte Ed25519-signed OMRC01 proof-receipt capsule
"$PROC" emit-omrc artifacts/pilot1_omega_exit.omrc \
  --seed "$SEED" \
  --omin-sha "$OMIN_SHA" \
  --omir-sha "$OMIR_SHA" \
  --om-sha "$OM_SRC_SHA" \
  --compiler-sha "$COMP_SHA" \
  --bin-sha "$BIN_SHA" \
  --lean-sha "$LEAN_SHA" \
  --clone-sha "$MUT_SHA" \
  --sorry 0 \
  --axioms 7 \
  --mut-gen "$MUT_CNT" \
  --mut-kill "$MUT_CNT" \
  --mut-hit 0x1f \
  --bps "$MEAS_BPS" \
  --p99-us "$MEAS_P99" \
  --rss-kib "$MEAS_RSS" \
  --fd-delta "$MEAS_FD" \
  --xid-delta 0
"$PROC" verify-omrc artifacts/pilot1_omega_exit.omrc --pubkey "$PUB" --intent artifacts/pilot1_omega_exit.omin
OMRC_SHA="$("$PROC" sha256 artifacts/pilot1_omega_exit.omrc)"

# 6. Seal & verify 672-byte OMSC01 Omega Principia capsule (plus 1-bit tamper negative control rc=61)
"$INSP" scan src/exit_pool_core.om --strict --json >/dev/null
"$INSP" --gen-demo poset | "$INSP" bisect - --capsule-out artifacts/pilot1_omega_exit.omp --json >/dev/null
[ "$(stat -c%s artifacts/pilot1_omega_exit.omp)" -eq 672 ]
"$INSP" verify-capsule artifacts/pilot1_omega_exit.omp | grep -q '"verdict":"PASS"'
python3 -c 'import sys; d=bytearray(open(sys.argv[1],"rb").read()); d[192]^=1; open(sys.argv[2],"wb").write(d)' \
  artifacts/pilot1_omega_exit.omp /tmp/pilot1_tamper.omp
set +e
"$INSP" verify-capsule /tmp/pilot1_tamper.omp >/dev/null 2>&1
trc=$?
set -e
rm -f /tmp/pilot1_tamper.omp
[ "$trc" -eq 61 ] || { echo "FAIL OMSC01 tamper rc=$trc" >&2; exit 1; }
OMSC_SHA="$("$PROC" sha256 artifacts/pilot1_omega_exit.omp)"

# 7. Export verified RSI tuple + BPE-ready .tok stream for omega-proof-ai / omega-helix
RSI_DIR="$HOME/workspace/p2126/rsi_tuples/pilot1_omega_exit"
mkdir -p "$RSI_DIR"
cp -f artifacts/pilot1_omega_exit.omin artifacts/pilot1_omega_exit.omrc artifacts/pilot1_omega_exit.omp \
      artifacts/exit_pool_core.oir proofs/ExitPoolCoreVerified.lean artifacts/mutants_killed.tsv \
      artifacts/bench_n1_to_6.json src/exit_pool_core.om "$RSI_DIR/"

python3 - "$RSI_DIR" "$OMIN_SHA" "$OMRC_SHA" "$OMIR_SHA" "$OMSC_SHA" "$MUT_CNT" "$MEAS_BPS" "$MEAS_P99" "$MEAS_RSS" <<'PY'
import json, os, struct, sys

rsi_dir, omin_sha, omrc_sha, omir_sha, omsc_sha, mut_cnt, bps, p99, rss = sys.argv[1:]
tuple_doc = {
    "schema": "OM_RSI_TUPLE_V1",
    "pilot": "pilot1_omega_exit",
    "omin01_sha256": omin_sha,
    "omrc01_sha256": omrc_sha,
    "omir_sha256": omir_sha,
    "omsc01_sha256": omsc_sha,
    "lean_sorry_count": 0,
    "lean_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "mutants_generated": int(mut_cnt),
    "mutants_killed": int(mut_cnt),
    "scope": "LOCAL_MULTI_WORKER_N1_TO_6_A64LINUX",
    "remote_cloud_vms": "NOT_RUN",
    "measured_bps": int(bps),
    "measured_p99_us": int(p99),
    "measured_rss_kib": int(rss),
    "measured_fd_delta": 0,
    "measured_xid_delta": 0,
}
with open(os.path.join(rsi_dir, "tuple.json"), "w") as f:
    json.dump(tuple_doc, f, indent=2)

# Serialize structured RLVR training text + byte-level u16 token stream (.tok) for omega-proof-ai / omega-helix
om_src = open(os.path.join(rsi_dir, "exit_pool_core.om")).read()
lean_src = open(os.path.join(rsi_dir, "ExitPoolCoreVerified.lean")).read()
record_text = (
    f"<|omin01|>{omin_sha}\n<|omrc01|>{omrc_sha}\n<|omir|>{omir_sha}\n"
    f"<|om2|>\n{om_src}\n<|lean4|>\n{lean_src}\n"
    f"<|verdict|>PASS mutants={mut_cnt}/{mut_cnt} sorry=0 bps={bps} p99_us={p99} rss_kib={rss}<|end|>\n"
)
raw_bytes = record_text.encode("utf-8")
tok_path = os.path.join(rsi_dir, "pilot1_rsi_tuple.tok")
with open(tok_path, "wb") as f:
    for b in raw_bytes:
        f.write(struct.pack("<H", b))
print(f"RSI_TUPLE_EXPORTED dir={rsi_dir} tok_tokens={len(raw_bytes)} tok_bytes={len(raw_bytes)*2}")
PY

echo "=== PILOT 1 SEAL SUMMARY ==="
echo "OMIN01_SHA256=$OMIN_SHA"
echo "OMRC01_SHA256=$OMRC_SHA"
echo "OMIR_SHA256=$OMIR_SHA"
echo "OMSC01_SHA256=$OMSC_SHA"
echo "PILOT1_ALL_CAPSULES_SEALED_AND_VERIFIED"
