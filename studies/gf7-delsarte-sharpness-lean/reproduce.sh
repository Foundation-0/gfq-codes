#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "[1/3] Building Pure-Init Lean 4.36.0 module GF7DelsarteSharpness..."
LEAN_NUM_THREADS=1 lake build

echo "[2/3] Checking 44/44 literal [] kernel axioms and running leanchecker --fresh..."
AXIOM_OUT="$(LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean)"
echo "$AXIOM_OUT"
NON_EMPTY="$(printf '%s\n' "$AXIOM_OUT" | grep -v 'does not depend on any axioms' || true)"
if [ -n "$NON_EMPTY" ]; then
  echo "FAIL: unexpected kernel axiom dependency:" >&2
  echo "$NON_EMPTY" >&2
  exit 1
fi
COUNT="$(printf '%s\n' "$AXIOM_OUT" | grep -c 'does not depend on any axioms')"
test "$COUNT" -eq 44
LEAN_NUM_THREADS=1 lake env leanchecker --fresh GF7DelsarteSharpness

echo "[3/3] Running zero-shared-code exact-Q Bland simplex & generating-product verifier (3x parity)..."
PY="${PYTHON:-python3}"
TMP1="$(mktemp)"
TMP2="$(mktemp)"
TMP3="$(mktemp)"
trap 'rm -f "$TMP1" "$TMP2" "$TMP3"' EXIT
"$PY" -I -B test_gf7_delsarte_independent.py > "$TMP1"
"$PY" -I -O -B test_gf7_delsarte_independent.py > "$TMP2"
"$PY" -I -B -W error test_gf7_delsarte_independent.py > "$TMP3"
cmp "$TMP1" "$TMP2"
cmp "$TMP1" "$TMP3"
cat "$TMP1"
echo "ALL_CHECKS_PASSED (44/44 [] axioms, leanchecker --fresh RC=0, 3x exact-Q primal-dual parity OK)"
