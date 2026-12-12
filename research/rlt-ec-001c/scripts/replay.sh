#!/usr/bin/env bash
# RLT-EC-001C bounded replay. Run from the repository root on branch rlt-ec-001c.
#
# Required environment:
#   COMPARATOR              comparator binary (leanprover/comparator @ c0c5a52, Lean v4.33.0)
#   COMPARATOR_LANDRUN      landrun binary
#   COMPARATOR_LEAN4EXPORT  lean4export binary (pinned by the comparator manifest)
# Optional:
#   COMPARATOR_NANODA       nanoda_bin (ammkrn/nanoda_lib @ 7aa17cf); with RLT_ENABLE_NANODA=1
#   RLT_SYSTEMD_RUN=1       wrap each comparator run in systemd-run --user AF_UNIX restriction
#   RLT_SKIP_SUITE=1        skip the comparator suite (gates 6-7 report NOT RUN)
# Exit status: 0 when every gate passes; the number of failed gates otherwise.
set -u -o pipefail
ROOT=$(pwd)
R=research/rlt-ec-001c
L=$R/logs/replay
mkdir -p "$L"
FAIL=0
gate() { # gate <name> <status> <detail>
  printf '%-34s %-8s %s\n' "$1" "$2" "$3" | tee -a "$L/gates.txt"
  [ "$2" = "FAIL" ] && FAIL=$((FAIL + 1))
  return 0
}
: > "$L/gates.txt"
date -u +"replay start %FT%TZ" | tee -a "$L/gates.txt"

# Gate 1: pinned source identities and preserved upstream files.
ok=PASS
for c in 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa 8730b2ceed0f952d9b161791bf0acf9da54bbdf3 \
         ce51ae0ee5f1881fb0d071142c321ea8bf6d947d; do
  git merge-base --is-ancestor "$c" HEAD || ok=FAIL
done
git diff --quiet 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa HEAD -- . ':!research' || ok=FAIL
git diff --quiet HEAD -- . ':!research' || ok=FAIL
grep -q 'leanprover/lean4:v4.33.0' lean-toolchain || ok=FAIL
python3 -I - <<'EOF' || ok=FAIL
import hashlib, json, sys
m = json.load(open("research/rlt-ec-001a/MANIFEST.json"))["pinned_files_sha256"]
bad = [p for p, h in m.items() if not p.startswith("EnumerativeCombinatorics/ (")
       and hashlib.sha256(open(p, "rb").read()).hexdigest() != h]
print("pinned-file mismatches:", bad); sys.exit(1 if bad else 0)
EOF
gate "1 source identity" "$ok" "ancestors 21382f1/8730b2c/ce51ae0; upstream files unchanged; 001A file hashes"

# Gate 2: library and challenge environments (no-op when already built).
( lake build EnumerativeCombinatorics Challenge.Basic > "$L/library-build.log" 2>&1 ) \
  && gate "2 library + challenge build" PASS "$(tail -1 "$L/library-build.log")" \
  || gate "2 library + challenge build" FAIL "see $L/library-build.log"

# Gate 3: bridge module, registered inventory and axiom audit.
( cd $R/lean && lake build RLTEC001C.Bridges > "../logs/replay/bridges-build.log" 2>&1 \
  && lake env lean Audit.lean > "../logs/replay/bridge-audit.log" 2>&1 ) \
  && grep -q 'failures=0' "$L/bridge-audit.log" \
  && gate "3 bridges + axiom audit" PASS "$(grep -o 'RLT-REGISTERED-SUMMARY.*' "$L/bridge-audit.log")" \
  || gate "3 bridges + axiom audit" FAIL "see $L/bridge-audit.log"

# Gate 4: kernel evidence (refutations, positive-control equivalences).
( cd $R/lean && lake env lean KernelEvidence.lean > "../logs/replay/kernel-evidence.log" 2>&1 ) \
  && grep -q 'RLT-EVIDENCE-SUMMARY checked=9 failures=0' "$L/kernel-evidence.log" \
  && gate "4 kernel evidence" PASS "$(grep -o 'RLT-EVIDENCE-SUMMARY.*' "$L/kernel-evidence.log")" \
  || gate "4 kernel evidence" FAIL "see $L/kernel-evidence.log"

# Gate 5: forbidden constructs in new Lean sources (source-text screen; gate 3/4 are kernel-level).
hits=$(grep -rnE '\bsorry\b|native_decide|implemented_by|@\[extern|^\s*axiom |unsafe |admit\b' \
  $R/lean/RLTEC001C/Bridges.lean $R/lean/Audit.lean $R/lean/KernelEvidence.lean $R/lean/DefDeps.lean \
  $R/lean/RLTEC001C/Fixtures/T3S $R/lean/RLTEC001C/Fixtures/S0.lean | grep -v '^\S*:[0-9]*:\s*--' || true)
[ -z "$hits" ] && gate "5 forbidden-construct screen" PASS "bridges, evidence, T3 solutions, S0" \
  || { echo "$hits" > "$L/forbidden.txt"; gate "5 forbidden-construct screen" FAIL "see $L/forbidden.txt"; }

# Gate 6: deterministic fixture regeneration.
python3 -I $R/scripts/fixtures.py . > "$L/fixtures-manifest.json" \
  && cmp -s "$L/fixtures-manifest.json" $R/mutations/fixtures-manifest.json \
  && git diff --quiet -- $R/lean/RLTEC001C/Fixtures \
  && gate "6 fixture regeneration" PASS "byte-identical to registered fixtures" \
  || gate "6 fixture regeneration" FAIL "fixtures differ from registration"

# Gate 7: mutation suite and positive controls under the comparator.
if [ "${RLT_SKIP_SUITE:-0}" = "1" ]; then
  gate "7 comparator suite" "NOT RUN" "RLT_SKIP_SUITE=1"
else
  rm -rf $R/lean/.lake/build/lib/lean/RLTEC001C/Fixtures $R/lean/.lake/build/ir/RLTEC001C/Fixtures
  python3 -I $R/scripts/run_suite.py $R > "$L/suite.log" 2>&1 \
    && gate "7 comparator suite" PASS "$(grep -o 'RLT-SUITE.*' "$L/suite.log")" \
    || gate "7 comparator suite" FAIL "$(grep -o 'RLT-SUITE.*' "$L/suite.log" || echo 'see suite.log')"
fi

# Gate 8: deterministic correspondence records.
( lake env lean $R/lean/DefDeps.lean > "$L/defdeps.log" 2>&1 ) \
  && python3 -I $R/scripts/records.py . > "$L/records.log" 2>&1 \
  && git diff --quiet -- $R/DEFINITION-DEPENDENCIES.tsv $R/data \
  && gate "8 correspondence records" PASS "DEFINITION-DEPENDENCIES.tsv and data/ byte-identical" \
  || gate "8 correspondence records" FAIL "regenerated records differ (git diff -- $R/data)"

# Gate 9: evidence manifest.
python3 -I $R/scripts/sha256sums.py $R --check > "$L/sha256-check.log" 2>&1 \
  && gate "9 SHA256SUMS (deterministic set)" PASS "$(tail -1 "$L/sha256-check.log")" \
  || gate "9 SHA256SUMS (deterministic set)" FAIL "see $L/sha256-check.log"

date -u +"replay end %FT%TZ failed_gates=$FAIL" | tee -a "$L/gates.txt"
exit $FAIL
