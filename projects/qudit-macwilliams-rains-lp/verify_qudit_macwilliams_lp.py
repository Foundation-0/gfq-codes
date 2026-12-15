"""Exact qudit [[n,k,d]]_q Shor-Laflamme / MacWilliams / Rains shadow LP certifier.

Exact int / fractions.Fraction arithmetic only (zero floats, zero bare asserts).

Normalisation (stabilizer / Shor-Laflamme, K = q^k, Pauli alphabet Q = q^2):
    A_0 = 1,  B_j = (K / q^n) * sum_i A_i K_j(i; n, Q),  B_0 = 1,
    B_j = A_j  (1 <= j <= d-1),  B_j >= A_j >= 0.
Homogenised LP row (Lean form):  T_j(A) = K * sum_i A_i K_j(i) - q^n A_j  = q^n (B_j - A_j).
Naive Rains shadow:  Sh_j(A) = sum_i (-1)^i A_i K_j(i)   (>= 0 claimed; valid for q = 2 only).
Pure states (K = 1): extra purity rows A_j = 0 for 1 <= j <= d-1.
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from itertools import product
from math import comb, gcd


class CertError(ValueError):
    """Raised on any failed exact check."""


CHECKS: list[dict] = []


def check(cond: bool, label: str) -> None:
    CHECKS.append({"label": label, "ok": bool(cond)})
    if not cond:
        raise CertError(label)


# ---------------------------------------------------------------- Krawtchouk
def kraw(Q: int, n: int, j: int, i: int) -> int:
    return sum((-1) ** r * (Q - 1) ** (j - r) * comb(i, r) * comb(n - i, j - r) for r in range(j + 1))


def sl_row(n: int, K: int, q: int, j: int) -> list[int]:
    Q = q * q
    return [K * kraw(Q, n, j, i) - (q ** n if i == j else 0) for i in range(n + 1)]


def shadow_row(n: int, q: int, j: int) -> list[int]:
    Q = q * q
    return [(-1) ** i * kraw(Q, n, j, i) for i in range(n + 1)]


def all_rows(n: int, K: int, q: int, d: int, shadow: bool, pure: bool):
    """Rows indexed exactly as in the Lean file: [SL 0..n | shadow 0..n | unit 0..n]."""
    rows, is_eq = [], []
    for j in range(n + 1):
        rows.append(sl_row(n, K, q, j))
        is_eq.append(j < d)
    for j in range(n + 1):
        rows.append(shadow_row(n, q, j) if shadow else [0] * (n + 1))
        is_eq.append(False)
    for j in range(n + 1):
        rows.append([1 if i == j else 0 for i in range(n + 1)])
        is_eq.append(pure and 1 <= j < d)
    return rows, is_eq


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def macwilliams_B(A: list[int], n: int, K: int, q: int) -> list[Fraction]:
    Q = q * q
    return [Fraction(K * sum(A[i] * kraw(Q, n, j, i) for i in range(n + 1)), q ** n) for j in range(n + 1)]


# ---------------------------------------------------------------- exact simplex (Phase I, Bland)
def simplex_feasible(Aeq: list[list[int]], b: list[int]):
    m, N = len(Aeq), len(Aeq[0])
    rows = []
    for r in range(m):
        row = [Fraction(v) for v in Aeq[r]]
        rhs = Fraction(b[r])
        if rhs < 0:
            row, rhs = [-v for v in row], -rhs
        rows.append(row + [Fraction(1 if s == r else 0) for s in range(m)] + [rhs])
    basis = [N + r for r in range(m)]
    tot = N + m
    obj = [Fraction(0)] * (tot + 1)
    for r in range(m):
        for c in list(range(N)) + [tot]:
            obj[c] -= rows[r][c]
    while True:
        e = next((c for c in range(tot) if obj[c] < 0), None)
        if e is None:
            break
        best = None
        for r in range(m):
            if rows[r][e] > 0:
                rat = rows[r][tot] / rows[r][e]
                if best is None or rat < best[0] or (rat == best[0] and basis[r] < basis[best[1]]):
                    best = (rat, r)
        r = best[1]
        pv = rows[r][e]
        rows[r] = [v / pv for v in rows[r]]
        for s in range(m):
            if s != r and rows[s][e] != 0:
                f = rows[s][e]
                rows[s] = [a - f * c for a, c in zip(rows[s], rows[r])]
        f = obj[e]
        obj = [a - f * c for a, c in zip(obj, rows[r])]
        basis[r] = e
    if obj[tot] != 0:
        return None
    x = [Fraction(0)] * N
    for r in range(m):
        if basis[r] < N:
            x[basis[r]] = rows[r][tot]
    return x


def primal_point(n, K, q, d, shadow, pure):
    rows, is_eq = all_rows(n, K, q, d, shadow, pure)
    nge = sum(1 for e in is_eq if not e)
    Aeq, b, s = [], [], 0
    for row, e in zip(rows, is_eq):
        r = row[1:] + [0] * nge
        if not e:
            r[n + s] = -1
            s += 1
        Aeq.append(r)
        b.append(-row[0])
    x = simplex_feasible(Aeq, b)
    return None if x is None else [Fraction(1)] + x[:n]


def farkas_certificate(n, K, q, d, shadow, pure):
    """Integer multipliers m (m_j >= 0 on inequality rows) with c_0 < 0, c_i <= 0 (i >= 1)."""
    rows, is_eq = all_rows(n, K, q, d, shadow, pure)
    cols = []
    for j, e in enumerate(is_eq):
        cols.append((j, 1))
        if e:
            cols.append((j, -1))
    Aeq, b = [], []
    for i in range(n + 1):
        Aeq.append([sg * rows[j][i] for (j, sg) in cols] + [1 if (i >= 1 and t == i - 1) else 0 for t in range(n)])
        b.append(-1 if i == 0 else 0)
    x = simplex_feasible(Aeq, b)
    if x is None:
        return None
    m = [Fraction(0)] * len(rows)
    for (j, sg), v in zip(cols, x):
        m[j] += sg * v
    den = 1
    for v in m:
        den = den * v.denominator // gcd(den, v.denominator)
    mi = [int(v * den) for v in m]
    # unit rows (A_i >= 0) carry m_j >= 0; dropping them only lowers c_j, so the certificate stays valid
    for j in range(2 * (n + 1), 3 * (n + 1)):
        if not is_eq[j]:
            mi[j] = 0
    g = 0
    for v in mi:
        g = gcd(g, abs(v))
    return [v // g for v in mi]


def verify_certificate(n, K, q, d, shadow, pure, m) -> list[int]:
    rows, is_eq = all_rows(n, K, q, d, shadow, pure)
    check(len(m) == len(rows), f"cert length [[{n},K={K},{d}]]_{q}")
    for j, e in enumerate(is_eq):
        if not e:
            check(m[j] >= 0, f"cert sign row {j} [[{n},K={K},{d}]]_{q}")
    c = [sum(m[j] * rows[j][i] for j in range(len(rows))) for i in range(n + 1)]
    check(c[0] < 0, f"cert c0<0 [[{n},K={K},{d}]]_{q}")
    for i in range(1, n + 1):
        check(c[i] <= 0, f"cert c{i}<=0 [[{n},K={K},{d}]]_{q}")
    return c


# ---------------------------------------------------------------- explicit stabilizer codes over F_p
def sym(u, v, n, p):
    return (sum(u[i] * v[n + i] - u[n + i] * v[i] for i in range(n))) % p


def rank_mod_p(M, p):
    M = [list(r) for r in M]
    rk, cols = 0, len(M[0]) if M else 0
    for c in range(cols):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % p:
                f = M[r][c]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk, M


def nullspace_mod_p(M, p, N):
    rk, R = rank_mod_p(M, p)
    pivots = []
    for r in range(rk):
        pivots.append(next(c for c in range(N) if R[r][c] % p))
    free = [c for c in range(N) if c not in pivots]
    basis = []
    for f in free:
        v = [0] * N
        v[f] = 1
        for r, pc in enumerate(pivots):
            v[pc] = (-R[r][f]) % p
        basis.append(v)
    return basis


def span_weights(basis, n, p):
    W = [0] * (n + 1)
    elems = []
    for co in product(range(p), repeat=len(basis)):
        v = tuple(sum(c * g[t] for c, g in zip(co, basis)) % p for t in range(2 * n))
        w = sum(1 for i in range(n) if v[i] or v[n + i])
        W[w] += 1
        elems.append((v, w))
    return W, elems


def pauli(word: str, p: int) -> list[int]:
    """Word over tokens like 'X', 'Z', 'z' (=Z^{-1}), 'x' (=X^{-1}), 'Y'(=XZ), 'W'(=Z^{-2}), 'I'."""
    n = len(word)
    a, b = [0] * n, [0] * n
    for i, ch in enumerate(word):
        a[i] = {"X": 1, "x": p - 1, "Y": 1}.get(ch, 0)
        b[i] = {"Z": 1, "z": p - 1, "Y": 1, "W": (p - 2) % p}.get(ch, 0)
    return a + b


def graph_gens(n, W, p):
    gens = []
    for v in range(n):
        a = [1 if u == v else 0 for u in range(n)]
        bb = [W.get((min(u, v), max(u, v)), 0) % p if u != v else 0 for u in range(n)]
        gens.append(a + bb)
    return gens


def five_qudit(p):
    base = "XZzxI"
    return [pauli(base[-s:] + base[:-s] if s else base, p) for s in range(4)]


CODES = []
for p in (2, 3, 5, 7):
    CODES.append((f"[[5,1,3]]_{p}", 5, 1, 3, p, five_qudit(p)))
for p in (2, 3, 5):
    CODES.append((f"[[4,2,2]]_{p}", 4, 2, 2, p, [pauli("XXXX", p), pauli("ZZzz", p)]))
for p in (3, 5, 7):
    CODES.append((f"[[3,1,2]]_{p}", 3, 1, 2, p, [pauli("XXX", p), pauli("ZZW", p)]))
CODES.append(("[[6,0,4]]_2", 6, 0, 4, 2, graph_gens(6, {(0, 3): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 4): 1,
                                                        (1, 5): 1, (2, 3): 1, (2, 5): 1, (3, 5): 1, (4, 5): 1}, 2)))
CODES.append(("[[4,0,3]]_3", 4, 0, 3, 3, graph_gens(4, {(0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): 2}, 3)))


def mds_weights(n, Q, d):
    """Weight distribution of an MDS code (length n, alphabet Q, distance d)."""
    W = [0] * (n + 1)
    W[0] = 1
    for w in range(d, n + 1):
        W[w] = comb(n, w) * sum((-1) ** j * comb(w, j) * (Q ** (w - d + 1 - j) - 1) for j in range(w - d + 1))
    return W


def main() -> int:
    out: dict = {"schema": "QUDIT_MACWILLIAMS_LP_CERT/v1", "normalisation": __doc__.strip().splitlines()[3:8]}
    # Krawtchouk sanity: orthogonality / involution  sum_j K_i(j) K_j(l) = Q^n delta_il
    for q in (2, 3, 4, 5, 7):
        Q, n = q * q, 5
        for i in range(n + 1):
            for l in range(n + 1):
                s = sum(kraw(Q, n, i, j) * kraw(Q, n, j, l) for j in range(n + 1))
                check(s == (Q ** n if i == l else 0), f"kraw involution Q={Q} i={i} l={l}")
    # explicit codes
    codes_out = {}
    shadow_witness = {}
    for name, n, k, d, p, gens in CODES:
        r = n - k
        check(len(gens) == r, f"{name} generator count")
        check(all(sym(g, h, n, p) == 0 for g in gens for h in gens), f"{name} isotropic")
        check(rank_mod_p(gens, p)[0] == r, f"{name} independent generators")
        A, Selems = span_weights(gens, n, p)
        Omega = [[g[n + i] for i in range(n)] + [(-g[i]) % p for i in range(n)] for g in gens]
        Nb = nullspace_mod_p(Omega, p, 2 * n)
        check(len(Nb) == n + k, f"{name} normalizer dim")
        Bdir, Nelems = span_weights(Nb, n, p)
        K = p ** k
        Bmw = macwilliams_B(A, n, K, p)
        check([Fraction(x) for x in Bdir] == Bmw, f"{name} quantum MacWilliams B == direct normalizer count")
        check(A[0] == 1 and Bdir[0] == 1, f"{name} A0=B0=1")
        Sset = {v for v, _ in Selems}
        if k > 0:
            dist = min(w for v, w in Nelems if v not in Sset)
        else:
            dist = min(w for v, w in Selems if any(v))
        check(dist == d, f"{name} true distance {dist}")
        check(all(Bdir[j] == A[j] for j in range(1, d)), f"{name} B_j=A_j j<d")
        check(all(Bdir[j] >= A[j] >= 0 for j in range(n + 1)), f"{name} B_j>=A_j>=0")
        rows, is_eq = all_rows(n, K, p, d, False, k == 0)
        vals = [dot(row, A) for row in rows]
        check(all(v >= 0 for v in vals) and all(v == 0 for v, e in zip(vals, is_eq) if e), f"{name} homogenised LP rows")
        sh = [dot(shadow_row(n, p, j), A) for j in range(n + 1)]
        neg = [j for j, v in enumerate(sh) if v < 0]
        if p == 2:
            check(not neg, f"{name} Rains shadow >= 0 (q=2)")
        else:
            shadow_witness[name] = {"j": neg[0], "q^n/K*S_j": sh[neg[0]]} if neg else None
        codes_out[name] = {"n": n, "k": k, "d": d, "q": p, "A": A, "B": Bdir, "naive_shadow_scaled": sh,
                           "naive_shadow_negative_at": neg}
    # MDS formula cross-check, and q=4 [[5,1,3]]_4 / [[4,2,2]]_4 enumerators from MDS theory
    mds_out = {}
    for q in (2, 3, 4, 5, 7):
        for (n, k, d) in ((5, 1, 3), (4, 2, 2)):
            Q = q * q
            A = mds_weights(n, Q, n - (n - k) // 2 + 1)
            B = mds_weights(n, Q, d)
            nm = f"[[{n},{k},{d}]]_{q}"
            if nm in codes_out:
                check(codes_out[nm]["A"] == A and codes_out[nm]["B"] == B, f"{nm} MDS formula == construction")
            K = q ** k
            check([Fraction(x) for x in B] == macwilliams_B(A, n, K, q), f"MDS [[{n},{k},{d}]]_{q} MacWilliams")
            rows, is_eq = all_rows(n, K, q, d, q == 2, False)
            vals = [dot(row, A) for row in rows]
            check(all(v >= 0 for v in vals) and all(v == 0 for v, e in zip(vals, is_eq) if e),
                  f"MDS [[{n},{k},{d}]]_{q} feasible")
            mds_out[f"[[{n},{k},{d}]]_{q}"] = {"A": A, "B": B}
    check(all(shadow_witness[c] is not None for c in shadow_witness if c.startswith("[[3,1,2]]")),
          "naive shadow fails on every odd-q [[3,1,2]]_q")
    # LP infeasibility certificates (Singleton satisfied)
    targets = [  # (n, k, d, q, shadow, pure)
        (3, 1, 2, 2, True, False), (4, 0, 3, 2, True, True), (7, 1, 4, 2, True, False), (7, 3, 3, 2, True, False),
        (11, 7, 3, 3, False, False), (12, 6, 4, 3, False, False), (13, 5, 5, 3, False, False),
        (18, 14, 3, 4, False, False), (27, 23, 3, 5, False, False), (51, 47, 3, 7, False, False),
    ]
    certs = {}
    for (n, k, d, q, shadow, pure) in targets:
        nm = f"[[{n},{k},{d}]]_{q}"
        check(n - k >= 2 * (d - 1), f"{nm} quantum Singleton satisfied")
        K = q ** k
        check(primal_point(n, K, q, d, shadow, pure) is None, f"{nm} LP infeasible (simplex)")
        m = farkas_certificate(n, K, q, d, shadow, pure)
        check(m is not None, f"{nm} Farkas certificate found")
        c = verify_certificate(n, K, q, d, shadow, pure, m)
        certs[nm] = {"n": n, "K": K, "d": d, "q": q, "shadow": shadow, "pure": pure,
                     "multipliers_nonzero": {str(j): v for j, v in enumerate(m) if v},
                     "combined_coeffs": c}
    # binary: is shadow needed?  and boundary achievability
    notes = {}
    for (n, k, d) in ((3, 1, 2), (4, 0, 3), (7, 1, 4)):
        notes[f"[[{n},{k},{d}]]_2 SL-only feasible"] = primal_point(n, 2 ** k, 2, d, False, k == 0) is not None
    for (n, k, d, q) in ((10, 6, 3, 3), (17, 13, 3, 4), (26, 22, 3, 5), (50, 46, 3, 7), (3, 1, 2, 3), (4, 0, 3, 3), (6, 0, 4, 2)):
        x = primal_point(n, q ** k, q, d, q == 2, k == 0)
        check(x is not None, f"[[{n},{k},{d}]]_{q} LP feasible (boundary)")
    # naive shadow imposed on odd-q codes kills real codes
    for q in (3, 5, 7):
        x = primal_point(5, q, q, 3, True, False)
        notes[f"[[5,1,3]]_{q} feasible WITH naive shadow"] = x is not None
        x = primal_point(3, q, q, 2, True, False)
        notes[f"[[3,1,2]]_{q} feasible WITH naive shadow"] = x is not None
    check(notes["[[3,1,2]]_3 feasible WITH naive shadow"] is False, "naive shadow LP wrongly excludes existing [[3,1,2]]_3")
    out["codes"] = codes_out
    out["mds_enumerators"] = mds_out
    out["naive_shadow_odd_q_witness"] = shadow_witness
    out["farkas_certificates"] = certs
    out["notes"] = notes
    out["num_checks"] = len(CHECKS)
    out["all_checks_passed"] = all(c["ok"] for c in CHECKS)
    blob = json.dumps(out, sort_keys=True, indent=1)
    with open(sys.argv[1] if len(sys.argv) > 1 else "QUDIT_MACWILLIAMS_LP_CERT.json", "w", encoding="utf-8") as fh:
        fh.write(blob + "\n")
    print(f"all_checks_passed={out['all_checks_passed']} checks={len(CHECKS)} sha256={hashlib.sha256(blob.encode()).hexdigest()}")
    return 0 if out["all_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
