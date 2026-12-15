"""Satisfied-check coupling over F_q: exact-Q Farkas / branch-and-bound distance certificates.

Pure stdlib: int, fractions.Fraction, math, itertools, hashlib, json.  Zero floats, zero bare asserts.

Problem (Z-distance of a CSS code over prime field F_q):
    d_Z = min wt(e)  s.t.  H_X e = 0,  e not in rowspan(H_Z)   <=>   some L_X row has L e != 0.
Support relaxation x_j = [e_j != 0] in {0,1}.  Root split by the FIRST logical row l with L_l e != 0:
subtree l: rows H_X and L_<l are satisfied, row L_l is unsatisfied.

Single-check theorem (field independent): #{a in (F_q^*)^s : sum a = 0} = ((q-1)^s + (q-1)(-1)^s)/q.
    s = 1 gives 0 for every q  =>  satisfied check never meets supp(e) in exactly one coordinate:
        x_d <= sum_{a in N(c), a != d} x_a          (all q)
    q = 2: zero iff s odd  => binary parity cuts; q >= 3: every s >= 2 realisable => binary cuts invalid.
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path

OUT_CERT = Path(__file__).resolve().parent / "QEDIST_GFQ_FARKAS_CERT.json"


class CertError(ValueError):
    """Raised on any failed exact check."""


CHECKS: list = []


def check(cond, label):
    CHECKS.append(label)
    if not cond:
        raise CertError(label)


# ===================================================================== linear algebra mod q
def rref(rows, q):
    """Return (rref rows, pivot columns) of an integer matrix mod prime q."""
    M = [[v % q for v in r] for r in rows]
    piv = []
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = None
        for i in range(r, len(M)):
            if M[i][c]:
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], q - 2, q)
        M[r] = [(v * inv) % q for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % q for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def rank(rows, q):
    if not rows:
        return 0
    return len(rref(rows, q)[1])


def nullspace(rows, n, q):
    if not rows:
        return [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    R, piv = rref(rows, q)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-R[i][f]) % q
        basis.append(v)
    return basis


def matmul_t(A, B, q):
    """A B^T mod q."""
    return [[sum(a * b for a, b in zip(ra, rb)) % q for rb in B] for ra in A]


def logical_basis(Hs, Ho, n, q):
    """Rows of ker(Ho) completing rowspan(Hs) (Euclidean, mod q)."""
    cur = [r[:] for r in Hs]
    rk = rank(cur, q)
    out = []
    for v in nullspace(Ho, n, q):
        if rank(cur + [v], q) > rk:
            cur.append(v)
            out.append(v)
            rk += 1
    return out


def solve_combo(R, target, cols, q):
    """Find lam with sum_r lam_r R_r[j] = target[j] (mod q) for j in cols, or None."""
    m = len(R)
    # system: for each j in cols: sum_r R[r][j] lam_r = target[j]
    aug = [[R[r][j] % q for r in range(m)] + [target[j] % q] for j in cols]
    if not aug:
        return [0] * m
    E, piv = rref(aug, q)
    if m in piv:
        return None
    lam = [0] * m
    for i, pc in enumerate(piv):
        lam[pc] = E[i][m]
    return lam


# ===================================================================== codes
def circ(l, exps, q, sign=1):
    return [[(sign if ((j - i) % l) in exps else 0) % q for j in range(l)] for i in range(l)]


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def transpose(A):
    return [list(c) for c in zip(*A)]


def hstack(A, B):
    return [ra + rb for ra, rb in zip(A, B)]


def neg(A, q):
    return [[(-v) % q for v in r] for r in A]


def toric(L, q):
    """Signed-boundary toric code on an L x L torus (edges h(i,j), v(i,j))."""
    n = 2 * L * L
    h = lambda i, j: (i % L) * L + (j % L)
    v = lambda i, j: L * L + (i % L) * L + (j % L)
    HX, HZ = [], []
    for i in range(L):
        for j in range(L):
            r = [0] * n
            r[h(i, j)] += 1
            r[v(i, j)] += 1
            r[h(i, j - 1)] -= 1
            r[v(i - 1, j)] -= 1
            HX.append([x % q for x in r])
            p = [0] * n
            p[h(i, j)] += 1
            p[v(i, j + 1)] += 1
            p[h(i + 1, j)] -= 1
            p[v(i, j)] -= 1
            HZ.append([x % q for x in p])
    return HX, HZ


def rep_check(n, q):
    """Signed repetition-code check rows (1, -1) on consecutive coordinates."""
    return [[(1 if c == i else (-1 if c == i + 1 else 0)) % q for c in range(n)] for i in range(n - 1)]


def hgp(H1, H2, q):
    m1, n1 = len(H1), len(H1[0])
    m2, n2 = len(H2), len(H2[0])
    HX = hstack(kron(H1, eye(n2)), kron(eye(m1), transpose(H2)))
    HZ = hstack(kron(eye(n1), H2), neg(kron(transpose(H1), eye(m2)), q))
    return [[v % q for v in r] for r in HX], [[v % q for v in r] for r in HZ]


def gb(l, a, b, q):
    A, B = circ(l, a, q), circ(l, b, q)
    HX = hstack(A, B)
    HZ = hstack(transpose(B), neg(transpose(A), q))
    return HX, HZ


def steane():
    H = [[1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1]]
    return H, [r[:] for r in H]


def shor9(q):
    HZ = []
    for blk in range(3):
        for t in range(2):
            r = [0] * 9
            r[3 * blk + t] = 1
            r[3 * blk + t + 1] = (-1) % q
            HZ.append(r)
    HX = []
    for blk in range(2):
        r = [0] * 9
        for t in range(3):
            r[3 * blk + t] = 1
            r[3 * blk + 3 + t] = (-1) % q
        HX.append(r)
    return HX, HZ


def rm15():
    pts = [v for v in range(1, 16)]
    bit = lambda v, i: (v >> i) & 1
    HX = [[bit(v, i) for v in pts] for i in range(4)]
    HZ = [[bit(v, i) for v in pts] for i in range(4)]
    for i, j in combinations(range(4), 2):
        HZ.append([bit(v, i) * bit(v, j) for v in pts])
    return HX, HZ


def supp(row):
    return [j for j, v in enumerate(row) if v]


def mask_of(idx):
    m = 0
    for j in idx:
        m |= 1 << j
    return m


# ===================================================================== exact distance (brute force + witness)
def brute_distance(HX, LX, q, n, wmax):
    """min |S| with a nontrivial logical supported in S.  Prefilter = integer form of the coupling theorem."""
    rmasks = [mask_of(supp(r)) for r in HX]
    tested = 0
    for w in range(1, wmax + 1):
        for S in combinations(range(n), w):
            m = mask_of(S)
            if any((rm & m).bit_count() == 1 for rm in rmasks):
                continue
            tested += 1
            sub = [[r[j] for j in S] for r in HX]
            for v in nullspace(sub, w, q):
                if any(sum(lr[j] * v[i] for i, j in enumerate(S)) % q for lr in LX):
                    e = [0] * n
                    for i, j in enumerate(S):
                        e[j] = v[i]
                    return w, e, tested
    return None, None, tested


# ===================================================================== exact LP (primal simplex on the dual, Bland)
def lp_dual(rows, nfree, thr):
    """Primal: min sum x  s.t.  sum_j a_rj x_j >= b_r, x >= 0  (x over nfree vars).
    Dual:   max b.y   s.t.  A^T y <= 1, y >= 0.  Slack basis is feasible (c = 1 > 0).
    thr: stop as soon as dual objective > thr (None = solve to optimality)."""
    R = len(rows)
    T = [dict() for _ in range(nfree)]
    rhs = [Fraction(1)] * nfree
    for r, (_, co, _) in enumerate(rows):
        for j, a in co.items():
            T[j][r] = Fraction(a)
    for i in range(nfree):
        T[i][R + i] = Fraction(1)
    basis = [R + i for i in range(nfree)]
    rc = {r: Fraction(b) for r, (_, _, b) in enumerate(rows) if b}
    obj = Fraction(0)
    pivots = 0
    while True:
        if thr is not None and obj > thr:
            status = "stop"
            break
        pos = [c for c, v in rc.items() if v > 0]
        if not pos:
            status = "opt"
            break
        e = min(pos)
        best = None
        for i in range(nfree):
            a = T[i].get(e)
            if a is not None and a > 0:
                key = (rhs[i] / a, basis[i])
                if best is None or key < best[0]:
                    best = (key, i)
        if best is None:
            if thr is None:
                return {"status": "unb", "pivots": pivots}
            t = (thr - obj) / rc[e] + 1
            y = {}
            for i in range(nfree):
                if basis[i] < R:
                    val = rhs[i] - T[i].get(e, 0) * t
                    if val:
                        y[basis[i]] = val
            y[e] = t
            return {"status": "ray", "obj": obj + rc[e] * t, "y": {rows[r][0]: v for r, v in y.items()},
                    "pivots": pivots}
        p = best[1]
        pv = T[p][e]
        T[p] = {c: v / pv for c, v in T[p].items()}
        rhs[p] = rhs[p] / pv
        Tp = T[p]
        for i in range(nfree):
            if i != p:
                f = T[i].get(e)
                if f:
                    Ti = T[i]
                    for c, v in Tp.items():
                        nv = Ti.get(c, 0) - f * v
                        if nv:
                            Ti[c] = nv
                        else:
                            Ti.pop(c, None)
                    rhs[i] = rhs[i] - f * rhs[p]
        f = rc.get(e)
        for c, v in Tp.items():
            nv = rc.get(c, 0) - f * v
            if nv:
                rc[c] = nv
            else:
                rc.pop(c, None)
        obj = obj + f * rhs[p]
        basis[p] = e
        pivots += 1
    y = {rows[basis[i]][0]: rhs[i] for i in range(nfree) if basis[i] < R and rhs[i]}
    out = {"status": status, "obj": obj, "y": y, "pivots": pivots}
    if status == "opt":
        out["x"] = [-rc.get(R + i, Fraction(0)) for i in range(nfree)]
    return out


# ===================================================================== LP row families
def sat_rows(r, row):
    """Satisfied check r: sum_{a != d} x_a - x_d >= 0 for all d in N(r)."""
    N = supp(row)
    out = []
    for dd in N:
        co = {a: 1 for a in N if a != dd}
        co[dd] = -1
        out.append(("s:%d:%d" % (r, dd), co, 0))
    return out


def bin_rows(r, row, satisfied):
    """F_2 parity-polytope cuts beyond the coupling rows: odd |S|>=3 (sat) / even |S|>=2 (unsat)."""
    N = supp(row)
    out = []
    for s in range(2, len(N) + 1):
        if (s % 2 == 1) != satisfied:
            continue
        for S in combinations(N, s):
            co = {a: (-1 if a in S else 1) for a in N}
            out.append(("b:%d:%s" % (r, "-".join(map(str, S))), co, 1 - s))
    return out


def root_rows(H, L, l, n, variant):
    """Root LP for subtree l (rows H and L_<l satisfied, L_l unsatisfied)."""
    rows = [("c:%d" % l, {j: 1 for j in supp(L[l])}, 1)]
    if variant in ("sat", "bin"):
        stack = H + L[:l]
        for r, row in enumerate(stack):
            rows += sat_rows(r, row)
    if variant == "bin":
        stack = H + L[:l]
        for r, row in enumerate(stack):
            rows += bin_rows(r, row, True)
        rows += bin_rows(len(H) + l, L[l], False)
    rows += [("u:%d" % j, {j: -1}, -1) for j in range(n)]
    return rows


def node_lp(rrows, n, F1, F0, thr_full):
    """Solve node LP (fixings substituted); return (pruned?, full Farkas y or None, info)."""
    fixed = set(F1) | set(F0)
    free = [j for j in range(n) if j not in fixed]
    idx = {j: i for i, j in enumerate(free)}
    F1s = set(F1)
    red = []
    for key, co, b in rrows:
        b2 = b - sum(a for j, a in co.items() if j in F1s)
        c2 = {idx[j]: a for j, a in co.items() if j in idx}
        if not c2:
            if b2 > 0:
                y = {key: Fraction(thr_full - len(F1) + 1) / b2 + 1}
                return True, complete_y(rrows, y, F1, F0, n), {"status": "const", "pivots": 0}
            continue
        red.append((key, c2, b2))
    thr = None if thr_full is None else thr_full - len(F1)
    res = lp_dual(red, len(free), thr)
    if res["status"] == "unb":
        return True, None, res
    val = res["obj"] + len(F1)
    res["full_obj"] = val
    pruned = thr_full is not None and val > thr_full
    y = complete_y(rrows, res["y"], F1, F0, n) if pruned or thr_full is None else None
    if res["status"] == "opt":
        x = [Fraction(0)] * n
        for j in F1:
            x[j] = Fraction(1)
        for j, i in idx.items():
            x[j] = res["x"][i]
        res["x_full"] = x
    return pruned, y, res


def complete_y(rrows, y, F1, F0, n):
    """Add fixing-row multipliers so that (A^T y)_j <= 1 on fixed columns (see derivation in FINDINGS)."""
    g = [Fraction(0)] * n
    for key, co, b in rrows:
        v = y.get(key)
        if v:
            for j, a in co.items():
                g[j] += a * v
    out = dict(y)
    for j in F1:
        if g[j] < 1:
            out["f1:%d" % j] = 1 - g[j]
        elif g[j] > 1:
            out["u:%d" % j] = out.get("u:%d" % j, Fraction(0)) + (g[j] - 1)
    for j in F0:
        if g[j] > 1:
            out["f0:%d" % j] = g[j] - 1
    return out


# ===================================================================== branch and bound
class Budget(Exception):
    pass


class Found(Exception):
    pass


def fs(v):
    v = Fraction(v)
    return str(v.numerator) if v.denominator == 1 else "%d/%d" % (v.numerator, v.denominator)


def bnb_subtree(H, L, l, n, q, d, variant, budget, stats):
    """Prove: no e with wt <= d-1, H e = 0, L_<l e = 0, L_l e != 0.  Returns certificate tree."""
    Ll = supp(L[l])
    order = Ll + [j for j in range(n) if j not in set(Ll)]
    rrows = root_rows(H, L, l, n, variant) if variant in ("sat", "bin") else None
    R = H + L[:l]
    Lset = set(Ll)

    def rec(depth, F1, F0):
        stats["nodes"] += 1
        if stats["nodes"] > budget:
            raise Budget()
        if len(F1) >= d:
            return ["n"]
        if variant == "unsat":
            if not (Lset & set(F1)) and Lset <= set(F0):
                return ["u"]
            lb = len(F1) + (0 if (Lset & set(F1)) else 1)
            if lb > d - 1:
                return ["u"]
        elif variant in ("sat", "bin"):
            pruned, y, info = node_lp(rrows, n, F1, F0, d - 1)
            stats["lps"] += 1
            stats["pivots"] += info["pivots"]
            if pruned:
                stats["farkas_leaves"] += 1
                return ["f", {k: fs(v) for k, v in sorted(y.items()) if v}]
        if len(F1) == d - 1 or depth == n:
            lam = solve_combo(R, L[l], F1, q)
            if lam is None:
                raise Found(sorted(F1))
            stats["alg_leaves"] += 1
            return ["a", lam]
        j = order[depth]
        c1 = rec(depth + 1, F1 + [j], F0)
        c0 = rec(depth + 1, F1, F0 + [j])
        return ["b", j, c1, c0]

    return rec(0, [], [])


def bnb(H, L, n, q, d, variant, budget):
    stats = {"nodes": 0, "lps": 0, "pivots": 0, "farkas_leaves": 0, "alg_leaves": 0}
    trees = []
    try:
        for l in range(len(L)):
            trees.append(bnb_subtree(H, L, l, n, q, d, variant, budget, stats))
    except Budget:
        stats["budget_exceeded"] = True
        return stats, None
    except Found as w:
        stats["found_support"] = w.args[0]
        return stats, None
    stats["budget_exceeded"] = False
    return stats, trees


# ===================================================================== independent certificate checker
def ind_rows(H, L, l, n, F1, F0):
    """Re-derive the node LP rows from the definitions (independent of root_rows/node_lp)."""
    rows = {}
    stack = H + L[:l]
    for r, row in enumerate(stack):
        N = [j for j in range(n) if row[j]]
        for dd in N:
            rows["s:%d:%d" % (r, dd)] = ({a: (-1 if a == dd else 1) for a in N}, 0)
    rows["c:%d" % l] = ({j: 1 for j in range(n) if L[l][j]}, 1)
    for j in range(n):
        rows["u:%d" % j] = ({j: -1}, -1)
    for j in F1:
        rows["f1:%d" % j] = ({j: 1}, 1)
    for j in F0:
        rows["f0:%d" % j] = ({j: -1}, 0)
    return rows


def verify_tree(H, L, n, q, d, trees):
    """Check a full exclusion tree: every leaf excludes all e with wt <= d-1 on its path.  No search."""
    cnt = {"farkas": 0, "alg": 0, "count": 0, "internal": 0, "dot_products": 0}
    if len(trees) != len(L):
        return False, cnt
    ok = True
    for l, tree in enumerate(trees):
        R = H + L[:l]
        stack = [(tree, [], [])]
        while stack:
            node, F1, F0 = stack.pop()
            tag = node[0]
            if tag == "b":
                j = node[1]
                if j in F1 or j in F0 or not (0 <= j < n):
                    ok = False
                cnt["internal"] += 1
                stack.append((node[2], F1 + [j], F0))
                stack.append((node[3], F1, F0 + [j]))
            elif tag == "n":
                cnt["count"] += 1
                ok = ok and len(F1) >= d
            elif tag == "a":
                cnt["alg"] += 1
                lam = node[1]
                ok = ok and (len(F1) == d - 1 or len(F1) + len(F0) == n) and len(lam) == len(R)
                for j in F1:
                    ok = ok and (sum(lam[r] * R[r][j] for r in range(len(R))) - L[l][j]) % q == 0
            elif tag == "f":
                cnt["farkas"] += 1
                rows = ind_rows(H, L, l, n, F1, F0)
                y = {k: Fraction(v) for k, v in node[1].items()}
                col = [Fraction(0)] * n
                obj = Fraction(0)
                for k, v in y.items():
                    if k not in rows or v < 0:
                        ok = False
                        continue
                    co, b = rows[k]
                    obj += v * b
                    for j, a in co.items():
                        col[j] += a * v
                        cnt["dot_products"] += 1
                ok = ok and all(c <= 1 for c in col) and obj > d - 1
            else:
                ok = False
    return ok, cnt


# ===================================================================== theorem (A): field-independent coupling
def count_zero_sum(h, q):
    """#{e in (F_q^*)^s : sum h_j e_j = 0} by enumeration."""
    return sum(1 for e in product(range(1, q), repeat=len(h)) if sum(a * b for a, b in zip(h, e)) % q == 0)


def theorem_A(qs, smax):
    out = {}
    for q in qs:
        rec = {}
        for s in range(1, smax + 1):
            for h in product(range(1, q), repeat=s):
                got = count_zero_sum(h, q)
                want = ((q - 1) ** s + (q - 1) * (-1) ** s) // q
                check(got == want, "A:count q=%d h=%s" % (q, h))
                # every e in F_q^s with h.e = 0 obeys x_d <= sum_{a != d} x_a
                for e in product(range(q), repeat=s):
                    if sum(a * b for a, b in zip(h, e)) % q:
                        continue
                    x = [1 if v else 0 for v in e]
                    for dd in range(s):
                        check(x[dd] <= sum(x) - x[dd], "A:coupling q=%d h=%s e=%s" % (q, h, e))
            rec[str(s)] = ((q - 1) ** s + (q - 1) * (-1) ** s) // q
        out[str(q)] = {"full_support_zero_sum_count_by_weight": rec, "singleton_count": rec["1"]}
        check(rec["1"] == 0, "A:singleton q=%d" % q)
    return out


# ===================================================================== theorem (C): odd-q binary parity obstruction
def theorem_C():
    out = {}
    # q = 2: the weight-3 all-ones check admits no full-support solution.
    full2 = [e for e in product(range(2), repeat=3) if sum(e) % 2 == 0 and all(e)]
    check(full2 == [], "C:q=2 no weight-3 solution")
    out["2"] = {"check": [1, 1, 1], "full_support_solutions": 0, "binary_cut_valid": True}
    for q, e in ((3, [1, 1, 1]), (5, [1, 1, 3]), (7, [1, 1, 5])):
        check(sum(e) % q == 0 and all(v % q for v in e), "C:witness q=%d" % q)
        x = [1 if v % q else 0 for v in e]
        check(sum(x) == 3 and sum(x) > 2, "C:violates x1+x2+x3<=2 q=%d" % q)
        # weight-4 check (1,1,1,1): e padded with 0 violates the odd-|S|=3 binary cut
        e4 = e + [0]
        check(sum(e4) % q == 0, "C:w4 witness q=%d" % q)
        x4 = [1 if v % q else 0 for v in e4]
        lhs = x4[0] + x4[1] + x4[2] - x4[3]
        check(lhs == 3 and lhs > 2, "C:w4 violates cut q=%d" % q)
        # the binary-cut rows of bin_rows reject the support while the coupling rows accept it
        row = [1, 1, 1]
        bad = [k for k, co, b in bin_rows(0, row, True) if sum(a * x[j] for j, a in co.items()) < b]
        good = all(sum(a * x[j] for j, a in co.items()) >= b for k, co, b in sat_rows(0, row))
        check(bad != [] and good, "C:bin_rows reject / sat_rows accept q=%d" % q)
        out[str(q)] = {"check": [1, 1, 1], "witness_e": e, "support_weight": 3,
                       "violated_binary_cuts": bad, "coupling_rows_satisfied": good, "binary_cut_valid": False}
    return out


# ===================================================================== theorem (B): certified distances
def css_logicals(HX, HZ, n, q):
    LX = logical_basis(HX, HZ, n, q)   # pairs with Z-type errors (detected by HX)
    LZ = logical_basis(HZ, HX, n, q)
    return LX, LZ


def certify(name, HX, HZ, q, wmax, budget):
    n = len(HX[0])
    for r in HX:
        for s in HZ:
            check(sum(a * b for a, b in zip(r, s)) % q == 0, "B:%s commute" % name)
    LX, LZ = css_logicals(HX, HZ, n, q)
    k = len(LX)
    check(k == len(LZ) and k == n - rank(HX, q) - rank(HZ, q) and k > 0, "B:%s k" % name)
    rec = {"n": n, "k": k, "q": q}
    trees_out = {}
    for tag, H, L in (("dZ", HX, LX), ("dX", HZ, LZ)):
        d, e, tested = brute_distance(H, L, q, n, wmax)
        check(d is not None, "B:%s %s witness" % (name, tag))
        check(all(sum(a * b for a, b in zip(r, e)) % q == 0 for r in H), "B:%s %s witness in ker" % (name, tag))
        check(any(sum(a * b for a, b in zip(r, e)) % q for r in L), "B:%s %s witness nontrivial" % (name, tag))
        stats, trees = bnb(H, L, n, q, d, "sat", budget)
        check(trees is not None, "B:%s %s bnb %s" % (name, tag, stats))
        ok, cnt = verify_tree(H, L, n, q, d, trees)
        check(ok, "B:%s %s verify_tree" % (name, tag))
        blob = json.dumps(trees, sort_keys=True, separators=(",", ":"))
        rec[tag] = {"d": d, "witness_e": e, "supports_tested": tested, "bnb": stats, "checker": cnt,
                    "tree_sha256": hashlib.sha256(blob.encode()).hexdigest(), "tree_bytes": len(blob)}
        trees_out[tag] = trees
    rec["d"] = min(rec["dZ"]["d"], rec["dX"]["d"])
    return rec, trees_out


def suite():
    codes = [("steane_q2", steane(), 2)]
    for q in (2, 3, 5):
        codes.append(("shor9_q%d" % q, shor9(q), q))
    for q in (2, 3, 5):
        codes.append(("toric2_q%d" % q, toric(2, q), q))
    for q in (2, 3, 5):
        codes.append(("toric3_q%d" % q, toric(3, q), q))
    for q in (3, 5):
        R = rep_check(3, q)
        codes.append(("hgp_rep3_q%d" % q, hgp(R, R, q), q))
    return codes


def main():
    t_codes = {}
    trees = {}
    for name, (HX, HZ), q in suite():
        rec, tr = certify(name, HX, HZ, q, 4, 200000)
        t_codes[name] = rec
        trees[name] = tr
    A = theorem_A((2, 3, 5, 7), 4)
    C = theorem_C()
    cert = {
        "schema": "qedist-gfq-farkas-v1",
        "theorem_A_field_independent_coupling": A,
        "theorem_B_certified_distances": t_codes,
        "theorem_C_odd_q_binary_cut_obstruction": C,
        "trees": trees,
        "n_checks": len(CHECKS),
        "checks_sha256": hashlib.sha256("\n".join(CHECKS).encode()).hexdigest(),
        "all_checks_passed": True,
    }
    with open(OUT_CERT, "w") as f:
        json.dump(cert, f, sort_keys=True, indent=1)
        f.write("\n")
    for name, rec in t_codes.items():
        print("%-14s [[%d,%d,%d]]_%d  dZ=%d dX=%d  nodes=%d/%d" % (
            name, rec["n"], rec["k"], rec["d"], rec["q"], rec["dZ"]["d"], rec["dX"]["d"],
            rec["dZ"]["bnb"]["nodes"], rec["dX"]["bnb"]["nodes"]))
    print("checks=%d all_checks_passed=True" % len(CHECKS))
    return 0


if __name__ == "__main__":
    sys.exit(main())
