#!/usr/bin/env python3
# QUDIT_MACWILLIAMS_CERT — exact Z/Q certification suite for arbitrary-local-dimension
# quantum MacWilliams duality (Shor-Laflamme / Rains) and Krawtchouk projector LP bounds.
# Pure Python stdlib. Exact integer / Fraction arithmetic only. No floats. No bare asserts.
# Deterministic under: python3 -I -B / -I -O -B / -I -B -W error

import json
import hashlib
from fractions import Fraction
from math import comb
from pathlib import Path

# ---------------------------------------------------------------- check harness
TOTAL = 0
FAILURES = 0
FAIL_LABELS = []


def check(cond, label):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        FAIL_LABELS.append(label)
    return cond


# ------------------------------------------------- bivariate polynomials Z[x,y]
# poly = {(i, j): coeff} meaning coeff * x^i * y^j
def p_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0:
            del r[k]
    return r


def p_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def p_monom(i, j, c=1):
    return {(i, j): c}


def p_compose_linear(p, a11, a12, a21, a22):
    # substitute x -> a11*x + a12*y, y -> a21*x + a22*y (integer coeffs)
    r = {}
    for (i, j), c in p.items():
        # (a11 x + a12 y)^i * (a21 x + a22 y)^j
        for u in range(i + 1):
            cx = comb(i, u) * (a11 ** (i - u)) * (a12**u)
            for v in range(j + 1):
                cy = comb(j, v) * (a21 ** (j - v)) * (a22**v)
                key = (i - u + j - v, u + v)
                r[key] = r.get(key, 0) + c * cx * cy
    return {k: v for k, v in r.items() if v != 0}


def T_D(p, D):
    # cleared-denominator quantum MacWilliams transform:
    # T_D(P)(x,y) = P(x + (D^2-1) y, x - y)
    return p_compose_linear(p, 1, D * D - 1, 1, -1)


def p_eq(p, q):
    return p_add(p, p_scale(q, -1)) == {}


# ---------------------------------------------------------------- Krawtchouk
def krawtchouk(k, j, n, D):
    # K_k^(D^2)(j; n) = sum_{r=0}^k (-1)^r (D^2-1)^(k-r) C(j,r) C(n-j, k-r)
    q1 = D * D - 1
    s = 0
    for r in range(k + 1):
        s += ((-1) ** r) * (q1 ** (k - r)) * comb(j, r) * comb(n - j, k - r)
    return s


# ================================================================ PILLAR 1
def pillar1():
    out = {}
    Ds = [2, 3, 4, 5, 7]
    ns = [1, 2, 3, 4, 5, 6, 7]
    for D in Ds:
        for n in ns:
            for j in range(n + 1):
                mono = p_monom(n - j, j)
                t1 = T_D(mono, D)
                t2 = T_D(t1, D)
                expect = p_scale(mono, D ** (2 * n))
                check(
                    p_eq(t2, expect),
                    "P1 involution T^2=D^(2n) D=%d n=%d j=%d" % (D, n, j),
                )
                # matrix identity: coeff of x^(n-k) y^k in T(x^(n-j) y^j) == K_k(j)
                for k in range(n + 1):
                    check(
                        t1.get((n - k, k), 0) == krawtchouk(k, j, n, D),
                        "P1 matrix-identity D=%d n=%d j=%d k=%d" % (D, n, j, k),
                    )
            # Krawtchouk involution K^2 = D^(2n) I : sum_k K_i(k) K_k(j) = D^(2n) delta_ij
            for i in range(n + 1):
                for j in range(n + 1):
                    s = sum(
                        krawtchouk(i, k, n, D) * krawtchouk(k, j, n, D)
                        for k in range(n + 1)
                    )
                    check(
                        s == (D ** (2 * n) if i == j else 0),
                        "P1 krawtchouk-involution D=%d n=%d i=%d j=%d" % (D, n, i, j),
                    )
            # Krawtchouk orthogonality
            q1 = D * D - 1
            for i in range(n + 1):
                for j in range(n + 1):
                    s = sum(
                        krawtchouk(i, k, n, D)
                        * krawtchouk(j, k, n, D)
                        * comb(n, k)
                        * (q1**k)
                        for k in range(n + 1)
                    )
                    rhs = (D ** (2 * n)) * comb(n, i) * (q1**i) if i == j else 0
                    check(
                        s == rhs,
                        "P1 krawtchouk-orthogonality D=%d n=%d i=%d j=%d"
                        % (D, n, i, j),
                    )
    out["Ds"] = Ds
    out["ns"] = ns
    return out


# ------------------------------------------------- finite field F_p linear alg
def f_add(u, v, p):
    return tuple((a + b) % p for a, b in zip(u, v))


def f_scale(c, u, p):
    return tuple((c * a) % p for a in u)


def f_dot(u, v, p):
    return sum(a * b for a, b in zip(u, v)) % p


def symplectic(u, v, p):
    # u = (a, b), v = (a', b'); <u,v> = a.b' - b.a' mod p
    n = len(u) // 2
    a, b = u[:n], u[n:]
    a2, b2 = v[:n], v[n:]
    return (f_dot(a, b2, p) - f_dot(b, a2, p)) % p


def f_rank(rows, p, ncols):
    rows = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c] % p, p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p != 0:
                f = rows[i][c] % p
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def f_nullspace(rows, p, ncols):
    # basis of {v : rows . v = 0}
    m = len(rows)
    M = [list(r) for r in rows]
    # RREF on rows
    r = 0
    pivots = []
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c] % p, p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pivots):
            v[pc] = (-M[i][fc]) % p
        basis.append(tuple(v))
    return basis


def subgroup(gens, p, dim):
    # all linear combinations of gens over F_p (gens assumed independent)
    els = [(0,) * dim]
    for g in gens:
        els = [f_add(v, f_scale(c, g, p), p) for c in range(p) for v in els]
    return els


def weight(v):
    n = len(v) // 2
    return sum(1 for i in range(n) if v[i] != 0 or v[n + i] != 0)


def weight_enumerator(els, n):
    w = [0] * (n + 1)
    for e in els:
        w[weight(e)] += 1
    return w


def code_data(gens, p, n):
    # returns (a, b, S, Sperp) with a/b normalized enumerators
    dim = 2 * n
    r = f_rank(gens, p, dim)
    constraints = [tuple(-x for x in g[n:]) + g[:n] for g in gens]
    basis = f_nullspace(constraints, p, dim)
    check(
        all(symplectic(g, h, p) == 0 for g in gens for h in basis),
        "symplectic orthogonality",
    )
    S = subgroup(gens, p, dim)
    Sperp = subgroup(basis, p, dim)
    a = weight_enumerator(S, n)
    b = weight_enumerator(Sperp, n)
    return a, b, S, Sperp, r, len(basis)


def macwilliams_holds(a, b, D, n, k):
    # normalized identity: b(x,y) = (1/|S|) T_D(a), |S| = D^(n-k)
    pa = {(n - j, j): a[j] for j in range(n + 1) if a[j] != 0}
    pb = {(n - j, j): b[j] for j in range(n + 1) if b[j] != 0}
    return p_eq(T_D(pa, D), p_scale(pb, D ** (n - k)))


# ------------------------------------------------------- code constructions
def cyclic_shifts(v, k):
    n = len(v)
    return tuple(v[(i - k) % n] for i in range(n))


def code_5_1_3(D):
    # [[5,1,3]]_D for D in {2,3,5}: cyclic shifts of (a|b), a=(1,0,0,1,0), b=(0,1,1,0,0)
    a = [1, 0, 0, 1, 0]
    b = [0, 1, 1, 0, 0]
    gens = []
    for k in range(4):
        gens.append(tuple(cyclic_shifts(a, k)) + tuple(cyclic_shifts(b, k)))
    return gens


def code_steane():
    # [[7,1,3]]_2 CSS from Hamming [7,4,3]
    cols = [(1, 0, 1), (0, 1, 1), (1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)]
    gens = []
    for r in range(3):
        xpart = tuple(1 if cols[c][r] else 0 for c in range(7))
        gens.append(xpart + (0,) * 7)
    for r in range(3):
        zpart = tuple(1 if cols[c][r] else 0 for c in range(7))
        gens.append((0,) * 7 + zpart)
    return gens


def code_shor():
    # [[9,1,3]]_2 Shor code
    gens = []
    for start in (0, 3, 6):
        for off in (0, 1):
            z = [0] * 9
            z[start + off] = 1
            z[start + off + 1] = 1
            gens.append(tuple([0] * 9) + tuple(z))
    x1 = [1] * 6 + [0] * 3
    x2 = [0] * 3 + [1] * 6
    gens.append(tuple(x1) + tuple([0] * 9))
    gens.append(tuple(x2) + tuple([0] * 9))
    return gens


def code_4_2_2(D):
    # [[4,2,2]]_D : g1 = X1 X2 X3 X4, g2 = Z1 Z2^{-1} Z3 Z4^{-1}
    a = (1, 1, 1, 1)
    b = (1, (-1) % D, 1, (-1) % D)
    return [a + (0,) * 4, (0,) * 4 + b]


# ================================================================ PILLAR 2
def pillar2():
    out = {}
    cases = [
        ("five_qubit_5_1_3_D2", 2, 5, 1, 3, code_5_1_3(2)),
        ("steane_7_1_3_D2", 2, 7, 1, 3, code_steane()),
        ("shor_9_1_3_D2", 2, 9, 1, 3, code_shor()),
        ("qutrit_3_1_2_D3", 3, 3, 1, 2, [(1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1)]),
    ]
    for D in (2, 3, 5):
        cases.append(("qmds_4_2_2_D%d" % D, D, 4, 2, 2, code_4_2_2(D)))
    for D in (3, 5):
        cases.append(("five_qudit_5_1_3_D%d" % D, D, 5, 1, 3, code_5_1_3(D)))

    for name, D, n, k, d, gens in cases:
        a, b, S, Sp, r, rb = code_data(gens, D, n)
        check(
            len(set(S)) == len(S) and len(set(Sp)) == len(Sp) and set(S) <= set(Sp),
            "P2 isotropic independent " + name,
        )
        if n == 5 and D == 2:
            check(a == [1, 0, 0, 0, 15, 0] and b == [1, 0, 0, 30, 15, 18], "five-qubit")
        if n == 9:
            check(a[2] == b[2] == 9 and a[1] == 0, "Shor degeneracy")
        check(
            r == n - k and rb == n + k,
            "P2 %s ranks |S|=D^(n-k), |Sperp|=D^(n+k)" % name,
        )
        check(
            sum(a) == D ** (n - k) and sum(b) == D ** (n + k),
            "P2 %s subgroup sizes" % name,
        )
        check(
            macwilliams_holds(a, b, D, n, k),
            "P2 %s exact MacWilliams b=(1/|S|)T_D(a)" % name,
        )
        K = D**k
        for j in range(n + 1):
            check(
                0 <= a[j] <= b[j],
                "P2 %s projector inequality 0<=a_j<=b_j j=%d" % (name, j),
            )
            check(
                0 <= a[j] * K * K <= K * b[j] * K,
                "P2 %s unnormalized 0<=A_j<=K*B_j j=%d" % (name, j),
            )
        check(a[:d] == b[:d] and a[d] < b[d] and a[0] == 1, "distance " + name)
        A = [K * K * x for x in a]
        B = [K * x for x in b]
        check(
            p_eq(
                T_D({(n - i, i): x for i, x in enumerate(A)}, D),
                {(n - i, i): D**n * x for i, x in enumerate(B)},
            ),
            "raw MW " + name,
        )
        out[name] = dict(D=D, n=n, k=k, d=d, a=a, b=b, A=A, B=B)
    return out


# --------------------------------------- polynomials in D over Q
def pd_add(p, q):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, Fraction(0)) + v
        if nv == 0:
            r.pop(k, None)
        else:
            r[k] = nv
    return r


def pd_neg(p):
    return {k: -v for k, v in p.items()}


def pd_sub(p, q):
    return pd_add(p, pd_neg(q))


def pd_mul(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items():
            r[i + j] = r.get(i + j, Fraction(0)) + a * b
    return {k: v for k, v in r.items() if v != 0}


def pd_pow(p, e):
    r = {0: Fraction(1)}
    for _ in range(e):
        r = pd_mul(r, p)
    return r


def pd_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def pd_str(p):
    if not p:
        return "0"
    parts = []
    for e in sorted(p, reverse=True):
        c = p[e]
        if e == 0:
            parts.append(str(c))
        elif e == 1:
            parts.append("%s*D" % c)
        else:
            parts.append("%s*D^%d" % (c, e))
    return " + ".join(parts).replace(" + -", " - ")


def pd_sum(terms):
    s = {}
    for term in terms:
        s = pd_add(s, term)
    return s


def value(p, D):
    return sum(c * D**e for e, c in p.items())


def nonnegative(p):
    # Expand at D = 2 + t. Nonnegative coefficients suffice for all t >= 0.
    return all(
        sum(c * comb(i, j) * 2 ** (i - j) for i, c in p.items() if i >= j) >= 0
        for j in range(max(p, default=-1) + 1)
    )


# Krawtchouk as polynomial in D: K_k^(D^2)(j; n)
def krawtchouk_poly(k, j, n):
    s = {}
    for r in range(k + 1):
        base = {2: Fraction(1), 0: Fraction(-1)}
        term = pd_scale(
            pd_pow(base, k - r), Fraction((-1) ** r) * comb(j, r) * comb(n - j, k - r)
        )
        s = pd_add(s, term)
    return s


# ================================================================ PILLAR 3
def family(n, cases):
    one, q = {0: 1}, {2: 1}
    u = pd_sub(q, one)
    if n == 5:
        # Rows 0,1,2 in the binomial moment basis give a3=0,
        # a4=5(q-1), a5=q^2-1-a4. Check uniqueness by determinant.
        M = [[krawtchouk_poly(i, j, 5) for j in (3, 4, 5)] for i in range(3)]
        det = pd_sum(
            pd_scale(pd_mul(M[0][i], pd_mul(M[1][(i + s) % 3], M[2][(i - s) % 3])), s)
            for i in range(3)
            for s in (1, -1)
        )
        check(det == {6: -1}, "P3 nonsingular pure system")
        a = [one, {}, {}, {}, pd_scale(u, 5), pd_mul(u, pd_sub(q, {0: 4}))]
    else:
        a = [one, {}, {}, u]
    b = []
    for j in range(n + 1):
        row = pd_sum(pd_mul(x, krawtchouk_poly(j, i, n)) for i, x in enumerate(a))
        check(
            all(e >= n - 1 and c.denominator == 1 for e, c in row.items()),
            "exact division",
        )
        y = {e - n + 1: int(c) for e, c in row.items()}
        b.append(y)
        check(nonnegative(a[j]) and nonnegative(pd_sub(y, a[j])), "universal projector")
    d = 3 if n == 5 else 2
    check(a[:d] == b[:d] and value(pd_sub(b[d], a[d]), 2) > 0, "family distance")
    for D in range(2, 13):
        av, bv = [[value(x, D) for x in v] for v in (a, b)]
        check(
            macwilliams_holds(av, bv, D, n, 1)
            and all(0 <= x <= y for x, y in zip(av, bv)),
            "P3 specialisation n=%d D=%d" % (n, D),
        )
        for c in cases.values():
            if (c["n"], c["D"]) == (n, D):
                check((av, bv) == (c["a"], c["b"]), "P3 oracle agreement")
    return dict(a=list(map(pd_str, a)), b=list(map(pd_str, b)))


def dual(n, k, w, D=None):
    # Rows K_j a - D^(n-k) a_j = 0 for j < d, allowing degeneracy.
    coeff = []
    for i in range(n + 1):
        c = pd_sum(pd_scale(krawtchouk_poly(j, i, n), v) for j, v in enumerate(w))
        if i < len(w):
            c = pd_sub(c, {n - k: w[i]})
        if D is not None:
            c = pd_scale({0: 1}, value(c, D))
        check(nonnegative(c) and (i != 0 or value(c, 2) > 0), "P3 dual column %d" % i)
        coeff.append(pd_str(c))
    return dict(n=n, k=k, d=len(w), D=D or "D >= 2", weights=w, coefficients=coeff)


def pillar3(cases):
    wall = dual(7, 1, [49, 13, 7, 3], 2)
    check(wall["n"] - wall["k"] >= 2 * (wall["d"] - 1), "P3 Singleton allowed")
    return dict(
        universal_5_1_3_D=family(5, cases),
        feasible_3_1_2_D=family(3, cases),
        witness_4_1_3_D=dual(4, 1, [6, 3, 1]),
        witness_5_2_3_D=dual(5, 2, [10, 4, 1]),
        witness_6_1_4_2=dual(6, 1, [48, 18, 8, 3], 2),
        non_singleton_wall=wall,
    )


# ================================================================ PILLAR 4
def pillar4(cases):
    gens = [(1, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 1)]
    a, b, S, Sp, _, _ = code_data(gens, 2, 3)
    check(symplectic(*gens[:2], 2) != 0 and not set(S) <= set(Sp), "non-isotropic")
    check(a[3] > b[3], "P4 projector fails")
    check(macwilliams_holds(a, b, 2, 3, 0), "P4 additive duality survives")
    for name, c in cases.items():
        D, n, k = c["D"], c["n"], c["k"]
        p = {(n - i, i): x for i, x in enumerate(c["a"])}
        target = {(n - i, i): D ** (n - k) * x for i, x in enumerate(c["b"])}
        check(
            not p_eq(p_compose_linear(p, 1, D - 1, 1, -1), target),
            "P4 classical " + name,
        )
    return dict(non_isotropic=dict(a=a, b=b), classical_failures=sorted(cases))


def main():
    p1 = pillar1()
    p2 = pillar2()
    p3 = pillar3(p2)
    p4 = pillar4(p2)
    cert = {
        "suite": "QUDIT_MACWILLIAMS_CERT",
        "scope": "Arbitrary-D quantum MacWilliams duality + Krawtchouk projector LP bounds",
        "arithmetic": "exact Z / Q (int, Fraction); zero floating point",
        "checks": {"total": TOTAL, "failures": FAILURES},
        "pillar1": p1,
        "pillar2": p2,
        "pillar3": p3,
        "pillar4": p4,
    }
    if FAILURES:
        cert["failed_labels"] = sorted(FAIL_LABELS)
    out_path = Path(__file__).resolve().parent / "QUDIT_MACWILLIAMS_CERT.json"
    text = json.dumps(cert, sort_keys=True, indent=1, separators=(",", ": "))
    out_path.write_text(text + "\n", encoding="utf-8")
    digest = hashlib.sha256((text + "\n").encode("utf-8")).hexdigest()
    print("TOTAL=%d FAILURES=%d" % (TOTAL, FAILURES))
    print("CERT_SHA256=%s" % digest)
    print("CERT_PATH=%s" % out_path)
    return 0 if FAILURES == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
