#!/usr/bin/env bash
# Re-run every machine check for packages/gf7-delsarte-sharpness-lean.
# Needs: elan (pinned by lean-toolchain to v4.36.0) and python3 (stdlib only).
# No network access beyond the toolchain download, no Mathlib, no external Lean packages.
#
#   scripts/check.sh                all checks
#   scripts/check.sh --quick        skip the from-scratch kernel replay
#   LAKE_SERIAL=1 scripts/check.sh  build Lean modules sequentially on memory-constrained hosts
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, all proof modules)"
if [ "${LAKE_SERIAL:-0}" = "1" ]; then
  for mod in \
    GF7Delsarte.Defs \
    GF7Delsarte.IntArith \
    GF7Delsarte.Krawtchouk \
    GF7Delsarte.Delsarte \
    GF7Delsarte.CodeBridge \
    GF7Delsarte.Certificates \
    GF7Delsarte \
    Challenge \
    Solution; do
    lake build "$mod"
  done
else
  lake build
fi

step "2/6  source hygiene"
proofs=(Solution.lean GF7Delsarte.lean GF7Delsarte/*.lean)
# Escape hatches must not occur in proof sources (mentions inside `backticks` are prose).
if grep -nE '(^|[^`A-Za-z_.])(sorry|admit|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe|set_option)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe / set_option declaration found"
fi
if grep -nE '^[[:space:]]*(public[[:space:]]+)?import ' Challenge.lean; then
  fail "Challenge.lean must not import anything (it is the self-contained specification)"
fi
# Every Lean source must begin with the `module` header (ordinary comments may precede it).
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "no sorry, admit, native_decide, axiom, opaque, unsafe or set_option in ${#proofs[@]} proof files; every Lean file is a module"

step "3/6  Challenge.lean: review surface, Defs.lean identity, and dynamic theorem parity"
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; review-surface target is <= 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; review-surface target is <= 32 KiB"
n=$(grep -n '^end GF7Delsarte$' GF7Delsarte/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in GF7Delsarte/Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" GF7Delsarte/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from GF7Delsarte/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
names() { grep -E '^theorem ' "$1" | sed -E 's/^theorem ([A-Za-z0-9_'"'"']+).*/\1/'; }
cfg=$(python3 -I -B -c 'import json; [print(n.split(".", 1)[1]) for n in json.load(open("comparator.json"))["theorem_names"]]')
expected_count=$(printf '%s\n' "$cfg" | wc -l | tr -d ' ')
[ "$(names Challenge.lean)" = "$cfg" ] || fail "Challenge.lean theorems and comparator.json theorem_names differ"
[ "$(grep -c ':= by sorry$' Challenge.lean)" = "$expected_count" ] \
  || fail "every Challenge theorem must end in ':= by sorry'"
meta() { grep -oE "^ *(- )?$1: \"GF7Delsarte\.[A-Za-z0-9_']+\"" formalization.yaml \
           | sed -E 's/.*GF7Delsarte\.([^"]+)"/\1/'; }
[ "$(meta declaration)" = "$cfg" ] || fail "formalization.yaml main_results and comparator.json differ"
[ "$(meta lean)" = "$cfg" ] || fail "formalization.yaml alignment.statements and comparator.json differ"
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean; $expected_count theorems aligned across Challenge.lean, comparator.json, and formalization.yaml"

step "4/6  kernel statement parity and literal zero-axiom ([]) audit across all local modules"
axiom_out=$(
  {
    echo "import Solution"
    for t in $cfg; do
      echo "#print axioms GF7Delsarte.$t"
    done
  } | lake env lean --stdin
)
printf '%s\n' "$axiom_out"
python3 -I -B - "$axiom_out" << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
expected_names = cfg["theorem_names"]
text = sys.argv[1]

records = []
for line in text.splitlines():
    if line.startswith("'"):
        records.append(line.strip())
    elif records and line.strip():
        records[-1] += " " + line.strip()
    elif line.strip():
        print(f"Unexpected #print axioms output: {line}", file=sys.stderr)
        sys.exit(1)

seen = []
for rec in records:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", rec)
    if m_none:
        seen.append(m_none.group(1))
        continue
    print(f"Non-zero axiom dependency detected: {rec}", file=sys.stderr)
    sys.exit(1)

if seen != expected_names:
    print(f"Expected {len(expected_names)} zero-axiom records matching comparator.json, saw {len(seen)}", file=sys.stderr)
    sys.exit(1)
print(f"Exported theorem axiom audit passed ({len(seen)}/{len(expected_names)} declarations use literally 0 axioms [])")
PY

lake env lean --stdin << 'LEAN'
import Lean
open Lean

def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  | none => false

partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut acc := acc
  for c in e.getUsedConstants do
    if acc.contains c || isCore env c then continue
    acc := acc.insert c
    match env.find? c with
    | some ci =>
      acc := reach env ci.type acc
      match ci with
      | .defnInfo d => acc := reach env d.value acc
      | .inductInfo i =>
        for ctor in i.ctors do
          if let some cc := env.find? ctor then
            acc := reach env cc.type (acc.insert ctor)
      | _ => pure ()
    | none => pure ()
  return acc

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def mismatch (a b : ConstantInfo) : Option String :=
  if kind a != kind b then some s!"kind ({kind a} vs {kind b})"
  else if a.levelParams != b.levelParams then some "universe parameters"
  else if a.type != b.type then some "type"
  else match a, b with
    | .defnInfo x, .defnInfo y => if x.value != y.value then some "value" else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors != y.ctors || x.numParams != y.numParams || x.numIndices != y.numIndices then
        some "inductive signature"
      else none
    | .axiomInfo _, .axiomInfo _ => some "is an axiom"
    | .opaqueInfo _, .opaqueInfo _ => some "is opaque"
    | _, _ => none

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv f := modify f

def axiomsOf (env : Environment) (n : Name) : List String :=
  ((collectAxioms n : StateM Environment (Array Name)).run' env).toList.map toString
    |>.mergeSort (· < ·)

def localModules : List Name :=
  [`GF7Delsarte.Defs, `GF7Delsarte.IntArith, `GF7Delsarte.Krawtchouk,
   `GF7Delsarte.Delsarte, `GF7Delsarte.CodeBridge, `GF7Delsarte.Certificates]

partial def usesAnyAxiom (env : Environment) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get)[n]? then return b
  modify (·.insert n false)
  let some ci := env.find? n | return false
  let mut deps := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
  if let .inductInfo i := ci then deps := deps ++ i.ctors.toArray
  let mut b := match ci with
    | .axiomInfo _ => true
    | _ => false
  for c in deps do
    if b then break
    if ← usesAnyAxiom env c then b := true
  modify (·.insert n b)
  return b

#eval show IO Unit from do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let permitted ← IO.ofExcept (cfg.getObjValAs? (Array String) "permitted_axioms")
  let chalMod ← IO.ofExcept (cfg.getObjValAs? String "challenge_module")
  let solMod ← IO.ofExcept (cfg.getObjValAs? String "solution_module")
  initSearchPath (← findSysroot)
  let load (m : String) : IO Environment :=
    importModules #[{ module := m.toName }] {} (trustLevel := 1024)
  let envC ← load chalMod
  let envS ← load solMod
  let mut seen : NameSet := {}
  for s in names do
    let n := s.toName
    let (some c, some d) := (envC.find? n, envS.find? n)
      | throw <| IO.userError s!"missing theorem {n} in {chalMod} or {solMod}"
    unless c matches .thmInfo _ && d matches .thmInfo _ do
      throw <| IO.userError s!"{n} is not a theorem in both {chalMod} and {solMod}"
    if c.type != d.type || c.levelParams != d.levelParams then
      throw <| IO.userError s!"elaborated statement mismatch on {n}"
    let depsC := reach envC c.type {}
    let depsS := reach envS d.type {}
    for x in depsC do
      unless depsS.contains x do
        throw <| IO.userError s!"{x} used only in {chalMod} for {n}"
    for x in depsS do
      unless depsC.contains x do
        throw <| IO.userError s!"{x} used only in {solMod} for {n}"
      seen := seen.insert x
      if let (some a, some b) := (envC.find? x, envS.find? x) then
        if let some what := mismatch a b then
          throw <| IO.userError s!"{x}: {what} differs between {chalMod} and {solMod}"
    let solAxs := axiomsOf envS n
    unless solAxs.isEmpty do
      throw <| IO.userError s!"non-empty axiom set {solAxs} on {n} in {solMod}"
    for a in axiomsOf envC n do
      unless permitted.contains a || a == "sorryAx" do
        throw <| IO.userError s!"forbidden axiom {a} on {n} in {chalMod}"
  let mut memoAny : Std.HashMap Name Bool := {}
  let mut perMod : Std.HashMap Name Nat := {}
  let mut zeroTotal := 0
  let mut offenders : Array Name := #[]
  for (n, _) in envS.constants.toList do
    let some idx := envS.getModuleIdxFor? n | continue
    let modName := envS.header.moduleNames[idx.toNat]!
    unless localModules.contains modName do continue
    perMod := perMod.insert modName (perMod.getD modName 0 + 1)
    let (bAny, memoAnyNext) := (usesAnyAxiom envS n).run memoAny
    memoAny := memoAnyNext
    if bAny then
      offenders := offenders.push n
    else
      zeroTotal := zeroTotal + 1
  for m in localModules do
    if perMod.getD m 0 == 0 then
      throw <| IO.userError s!"local module {m} had 0 declarations in {solMod}"
  if !offenders.isEmpty then
    throw <| IO.userError s!"local declarations depending on any axiom: {offenders.toList.take 10}"
  IO.println s!"Kernel parity passed: {names.size} elaborated statements and {seen.size} local dependencies identical in {chalMod} and {solMod}."
  IO.println s!"Zero-axiom audit passed: all {zeroTotal} local declarations across {localModules.length} implementation modules use literally 0 axioms []."
LEAN

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution and all its imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  echo "replayed"
fi

step "6/6  independent exact-rational Python verification (3-mode parity)"
python3 -I -B verification/test_gf7_delsarte_independent.py >/dev/null
python3 -I -O -B verification/test_gf7_delsarte_independent.py >/dev/null
python3 -I -B -W error verification/test_gf7_delsarte_independent.py

printf '\nAll checks passed.\n'
