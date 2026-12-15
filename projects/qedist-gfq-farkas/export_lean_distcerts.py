"""Emit the Lean `DistCert` definitions of section 7 from the certificate JSON (stdout)."""
import json, sys, importlib.util
from pathlib import Path
from fractions import Fraction
from math import lcm
HERE = Path(__file__).resolve().parent
src = HERE / "verify_qedist_gfq_farkas.py"; certp = HERE / "QEDIST_GFQ_FARKAS_CERT.json"
spec = importlib.util.spec_from_file_location("v", src); v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
cert = json.load(open(certp))
B = cert["theorem_B_certified_distances"]; T = cert["trees"]
def lst(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def mat(M): return "[" + ", ".join(lst(r) for r in M) + "]"
def spec_of(k):
    p = k.split(":")
    if p[0] == "s": return "Spec.s %s %s" % (p[1], p[2])
    if p[0] == "c": return "Spec.c []"
    return "Spec.%s %s" % (p[0], p[1])
def tree(t):
    if t[0] == "b": return "(Tree.br %d %s %s)" % (t[1], tree(t[2]), tree(t[3]))
    if t[0] != "f":
        raise ValueError("unsupported leaf %r" % t[0])
    y = {k: Fraction(x) for k, x in t[1].items()}
    M = 1
    for x in y.values(): M = lcm(M, x.denominator)
    ys = ", ".join("(%s, %d)" % (spec_of(k), int(x * M)) for k, x in sorted(y.items()))
    return "(Tree.leaf %d [%s])" % (M, ys)
out = []
names = []
for name, (HX, HZ), q in v.suite():
    rec = B[name]; n = len(HX[0])
    LX, LZ = v.css_logicals(HX, HZ, n, q)
    for tag, H, L in (("dZ", HX, LX), ("dX", HZ, LZ)):
        r = rec[tag]; c = "%s_%s" % (name, tag)
        if r["checker"]["alg"]:
            print("-- SKIP " + c, file=sys.stderr); continue
        out.append("/-- `%s`: `[[%d,%d,%d]]` over `F_%d`, %s distance `%d`. -/" % (name, n, rec["k"], rec["d"], q, tag[1], r["d"]))
        out.append("def %s : DistCert where\n  q := %d\n  n := %d\n  d := %d\n  H := %s\n  L := %s\n  trees := [%s]\n  witness := %s\n" % (
            c, q, n, r["d"], mat([[x % q for x in row] for row in H]), mat([[x % q for x in row] for row in L]),
            ", ".join(tree(t) for t in T[name][tag]), lst([x % q for x in r["witness_e"]])))
        out.append("theorem %s_distance :\n    %s.q = %d ∧ %s.n = %d ∧ %s.d = %d ∧ %s.Exact :=\n  ⟨rfl, rfl, rfl, DistCert.sound %s (by decide) noZeroDiv_%d⟩\n" % (
            c, c, q, c, n, c, r["d"], c, c, q))
        names.append(c + "_distance")
print("\n".join(out))
print("-- THEOREMS " + " ".join(names))
