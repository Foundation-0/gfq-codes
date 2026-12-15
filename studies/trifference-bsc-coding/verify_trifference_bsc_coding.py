#!/usr/bin/env python3
"""Exact-Z/Q verification suite: trifference F_2^2-subspace 4th-moment Fourier
bound + Pythagorean-rational BSC pair-energy / ML decoding bounds + cross-pillar
bridge for Foundation-0/gfq-codes.

Pure stdlib, exact fractions.Fraction arithmetic, no asserts, deterministic.
"""
import hashlib
import itertools
import json
from fractions import Fraction
from math import comb
from pathlib import Path

FAILURES = []
CHECKS = [0]


def check(cond, label):
    CHECKS[0] += 1
    if not cond:
        FAILURES.append(label)


# ---------------------------------------------------------------------------
# Pillar 1 helpers: ternary symbols embedded in F_2^2
# ---------------------------------------------------------------------------
EMB = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
F22 = [(0, 0), (1, 0), (0, 1), (1, 1)]


def xor2(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def dot2(a, b):
    return (a[0] & b[0]) ^ (a[1] & b[1])


def chi1(v, x):
    return -1 if dot2(v, x) else 1


def sym_xor(symbols):
    s = (0, 0)
    for a in symbols:
        s = xor2(s, EMB[a])
    return s


def phi_t(a, b, c, d, t):
    """sum_{v in F_2^2} t^{|v|} (-1)^{<v, a^b^c^d>}, |v|=1 iff v != (0,0)."""
    s = sym_xor((a, b, c, d))
    total = Fraction(0)
    for v in F22:
        w = 0 if v == (0, 0) else 1
        total += (t ** w) * chi1(v, s)
    return total


def is_pair_split(a, b, c, d):
    counts = {}
    for s in (a, b, c, d):
        counts[s] = counts.get(s, 0) + 1
    return all(m % 2 == 0 for m in counts.values())


def fourier_S(code, weights, v):
    total = 0
    for x, w in zip(code, weights):
        c = 1
        for vi, xi in zip(v, x):
            c *= chi1(vi, EMB[xi])
        total += w * c
    return total


def v_weight(v):
    return sum(1 for vi in v if vi != (0, 0))


def moment(code, weights, t):
    n = len(code[0])
    total = Fraction(0)
    for v in itertools.product(F22, repeat=n):
        s = fourier_S(code, weights, v)
        total += (t ** v_weight(v)) * Fraction(s * s) ** 2
    return total


def moment_via_kernel(code, t):
    n = len(code[0])
    total = Fraction(0)
    for quad in itertools.product(code, repeat=4):
        p = Fraction(1)
        for i in range(n):
            p *= phi_t(quad[0][i], quad[1][i], quad[2][i], quad[3][i], t)
        total += p
    return total


def is_trifferent(code):
    for triple in itertools.combinations(code, 3):
        ok = False
        for i in range(len(code[0])):
            if len({t[i] for t in triple}) == 3:
                ok = True
                break
        if not ok:
            return False
    return True


def find_trifferent_code(n, target):
    """Backtracking search for a trifferent code of size `target` in {0,1,2}^n."""
    space = list(itertools.product(range(3), repeat=n))

    def compatible(code, cand):
        for triple in itertools.combinations(code + [cand], 3):
            if not any(len({t[i] for t in triple}) == 3 for i in range(n)):
                return False
        return True

    code = []

    def bt(start):
        if len(code) == target:
            return True
        for i in range(start, len(space)):
            if compatible(code, space[i]):
                code.append(space[i])
                if bt(i + 1):
                    return True
                code.pop()
        return False

    if bt(0):
        return code
    return None


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


# ---------------------------------------------------------------------------
# Pillar 2 helpers: binary linear codes, Pythagorean BSC parameters
# ---------------------------------------------------------------------------
PYTH = [(1, 2), (1, 3), (1, 4), (2, 3), (1, 5)]


def bsc_params(u, v):
    p = Fraction(u * u, u * u + v * v)
    z = Fraction(2 * u * v, u * u + v * v)
    return p, z


def mat_mul_vec_rows(gen, k):
    """All codewords of a binary linear code given k x n generator matrix."""
    n = len(gen[0])
    code = []
    for bits in itertools.product((0, 1), repeat=k):
        cw = tuple(sum(bits[i] * gen[i][j] for i in range(k)) % 2 for j in range(n))
        code.append(cw)
    return code


def dual_code(gen):
    """Null space over F_2 of the row space of gen."""
    k = len(gen)
    n = len(gen[0])
    code = []
    for bits in itertools.product((0, 1), repeat=n):
        if all(sum(bits[j] * gen[i][j] for j in range(n)) % 2 == 0 for i in range(k)):
            code.append(bits)
    return code


def pe_ml(code, p):
    """Exact conservative ML block error: fraction of noise vectors e for which
    some nonzero codeword is at distance <= d(e, 0)."""
    n = len(code[0])
    total = Fraction(0)
    for e in itertools.product((0, 1), repeat=n):
        d0 = sum(e)
        err = False
        for c in code:
            if c == tuple([0] * n):
                continue
            if hamming(e, c) <= d0:
                err = True
                break
        if err:
            total += p ** d0 * (1 - p) ** (n - d0)
    return total


def dist_enumerator_pairs(code):
    """A_w = (1/|C|) * #ordered pairs (x,x'), x != x', at distance w."""
    n = len(code[0])
    counts = [0] * (n + 1)
    for x in code:
        for y in code:
            if x != y:
                counts[hamming(x, y)] += 1
    return [Fraction(c, len(code)) for c in counts]


def bhatta(code, z):
    A = dist_enumerator_pairs(code)
    return sum(A[w] * z ** w for w in range(1, len(A)))


def weight_enumerator(code, x, y):
    n = len(code[0])
    return sum(x ** (n - hamming(c, tuple([0] * n))) * y ** hamming(c, tuple([0] * n)) for c in code)


# ---------------------------------------------------------------------------
# Ternary tetracode [4,2,3]_3
# ---------------------------------------------------------------------------
def tetracode():
    return [(a, b, (a + b) % 3, (a + 2 * b) % 3) for a in range(3) for b in range(3)]


def ter_weight_enumerator(code, x, y):
    n = len(code[0])
    zero = tuple([0] * n)
    return sum(x ** (n - hamming(c, zero)) * y ** hamming(c, zero) for c in code)


# ---------------------------------------------------------------------------
# Pillar 3: Lagrange interpolation over Fraction
# ---------------------------------------------------------------------------
def lagrange_coeffs(xs, ys):
    """Return coefficients [c0..cn] of interpolating polynomial through (xs, ys)."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        # basis poly prod_{j != i} (t - xj) / (xi - xj)
        poly = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if j == i:
                continue
            denom *= xs[i] - xs[j]
            new = [Fraction(0)] * (len(poly) + 1)
            for d, c in enumerate(poly):
                new[d] += c * (-xs[j])
                new[d + 1] += c
            poly = new
        scale = ys[i] / denom
        for d in range(n):
            coeffs[d] += poly[d] * scale
    return coeffs


def poly_eval(coeffs, t):
    total = Fraction(0)
    for c in reversed(coeffs):
        total = total * t + c
    return total


# ===========================================================================
# PILLAR 1
# ===========================================================================
def pillar1():
    findings = {}
    T_GRID = [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(1)]

    # Kernel identity over all 81 quadruples
    n_pair = 0
    kernel_ok = True
    never_bad = True
    for quad in itertools.product(range(3), repeat=4):
        for t in T_GRID:
            val = phi_t(*quad, t)
            if is_pair_split(*quad):
                if val != 1 + 3 * t:
                    kernel_ok = False
                n_pair += 1
            else:
                if val != 1 - t:
                    kernel_ok = False
                distinct = len(set(quad))
                if distinct == 3 and val == 1 + 3 * t:
                    never_bad = False
    check(kernel_ok, "P1: Phi_t = 1+3t (pair) / 1-t (non-pair) for all 81 quadruples x grid")
    check(never_bad, "P1: Phi_t never 1+3t when 3 distinct symbols appear")
    check(n_pair == 5 * 21, "P1: pair-split quadruple count 21 per t (81/81 quadruples)")

    # (a) n=1, C={0,1,2}, uniform: polynomial 81+3t and identity
    code1 = [(0,), (1,), (2,)]
    w1 = [1, 1, 1]
    for t in T_GRID:
        m = moment(code1, w1, t)
        check(m == 81 + 3 * t, f"P1a: moment n=1 == 81+3t at t={t}")
        check(m == moment_via_kernel(code1, t), f"P1a: Fourier-kernel identity n=1 at t={t}")
    t13 = Fraction(1, 3)
    check(moment(code1, w1, t13) == 82, "P1a: moment(1/3) == 82")
    check(82 <= 216 and 9 * (2 + 2 * t13) * 9 == 216, "P1a: 82 <= 216 = 9*(2+2/3)*9")

    # (b) tetracode
    tetra = tetracode()
    check(len(tetra) == 9, "P1b: tetracode size 9")
    check(is_trifferent(tetra), "P1b: tetracode trifferent (all 84 triples)")
    # distance distribution from zero
    dist = {}
    for c in tetra:
        w = sum(1 for s in c if s != 0)
        dist[w] = dist.get(w, 0) + 1
    check(dist.get(0, 0) == 1 and dist.get(3, 0) == 8 and len(dist) == 2,
          "P1b: tetracode distance distribution A_0=1, A_3=8 (MDS [4,2,3]_3)")
    wu = [1] * 9
    m_t13 = moment(tetra, wu, t13)
    check(m_t13 == 8208, "P1b: tetracode weighted 4th moment at t=1/3 == 8208")
    bound_tetra = 9 * (2 + 2 * t13) ** 4 * 81
    check(bound_tetra == 36864 and m_t13 <= bound_tetra, "P1b: 8208 <= 36864 = 9*(2+2/3)^4*9^2")
    check(m_t13 / bound_tetra == Fraction(57, 256), "P1b: ratio == 57/256")
    for t in T_GRID:
        check(moment(tetra, wu, t) == moment_via_kernel(tetra, t),
              f"P1b: Fourier-kernel identity tetracode at t={t}")

    # bound across maximal trifferent codes n=1..4 with uniform + non-uniform weights
    codes_by_n = {1: code1, 4: tetra}
    for n, M in ((2, 4), (3, 6)):
        c = find_trifferent_code(n, M)
        check(c is not None and len(c) == M and is_trifferent(c),
              f"P1b: maximal trifferent code n={n}, M={M} found and trifferent")
        codes_by_n[n] = c
    for n in (1, 2, 3, 4):
        code = codes_by_n[n]
        M = len(code)
        w_uniform = [1] * M
        w_nonuniform = [1 + (i % 3) for i in range(M)]
        for w in (w_uniform, w_nonuniform):
            s2 = sum(x * x for x in w)
            for t in T_GRID:
                lhs = moment(code, w, t)
                rhs = 9 * (2 + 2 * t) ** n * s2 * s2
                check(lhs <= rhs, f"P1b: bound n={n} w={'uni' if w is w_uniform else 'non'} t={t}")

    # (c) non-trifferent falsifier: full {0,1,2}^4
    lhs_full = (81 + 3 * t13) ** 4
    rhs_full = 9 * (2 + 2 * t13) ** 4 * (81 ** 2)
    ratio_full = lhs_full / rhs_full
    check(ratio_full == Fraction(45212176, 2985984), "P1c: falsifier ratio == 45212176/2985984")
    check(ratio_full > 1, "P1c: falsifier ratio > 1 (trifference essential)")
    findings["falsifier_ratio"] = f"{ratio_full} (~{float(ratio_full):.4f})"

    # (d) 1-coordinate contraction inequality on (a0,a1,a2)
    margins = []
    for a in itertools.product(range(-3, 4), repeat=3):
        s2 = sum(x * x for x in a)
        if s2 == 0:
            continue
        for t in T_GRID:
            lhs = Fraction(0)
            for v in F22:
                wgt = 0 if v == (0, 0) else 1
                s = sum(ai * chi1(v, EMB[i]) for i, ai in enumerate(a))
                lhs += (t ** wgt) * Fraction(s * s) ** 2
            rhs = 9 * (2 + 2 * t) * s2 * s2
            check(lhs <= rhs, f"P1d: contraction a={a} t={t}")
            margins.append(rhs - lhs)
    findings["p1d_min_margin"] = str(min(margins))
    findings["p1d_checks_done"] = True
    return findings


# ===========================================================================
# PILLAR 2
# ===========================================================================
def pillar2():
    findings = {}
    # binary linear codes
    ham74_gen = [
        [1, 0, 0, 0, 1, 1, 0],
        [0, 1, 0, 0, 1, 0, 1],
        [0, 0, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    simplex73_gen = [
        [1, 0, 1, 1, 0, 1, 0],
        [0, 1, 1, 0, 1, 0, 1],
        [1, 1, 0, 1, 1, 0, 0],
    ]
    extham84_gen = [row + [sum(row) % 2] for row in ham74_gen]
    codes = {
        "R3": mat_mul_vec_rows([[1, 1, 1]], 1),
        "R5": mat_mul_vec_rows([[1, 1, 1, 1, 1]], 1),
        "R7": mat_mul_vec_rows([[1, 1, 1, 1, 1, 1, 1]], 1),
        "Hamming[7,4,3]": mat_mul_vec_rows(ham74_gen, 4),
        "Simplex[7,3,4]": mat_mul_vec_rows(simplex73_gen, 3),
        "ExtHamming[8,4,4]": mat_mul_vec_rows(extham84_gen, 4),
    }
    k_of = {"R3": 1, "R5": 1, "R7": 1, "Hamming[7,4,3]": 4, "Simplex[7,3,4]": 3, "ExtHamming[8,4,4]": 4}
    gens = {"R3": [[1, 1, 1]], "R5": [[1] * 5], "R7": [[1] * 7],
            "Hamming[7,4,3]": ham74_gen, "Simplex[7,3,4]": simplex73_gen, "ExtHamming[8,4,4]": extham84_gen}

    pe_table = {}
    for name, code in codes.items():
        A = dist_enumerator_pairs(code)
        for (u, v) in PYTH:
            p, z = bsc_params(u, v)
            pe = pe_ml(code, p)
            b = bhatta(code, z)
            check(pe <= b, f"P2: P_e^ML <= B for {name} at (u,v)=({u},{v})")
            pe_table[(name, u, v)] = (pe, b, p, z)
        # MacWilliams dual identity
        n = len(code[0])
        k = k_of[name]
        dual = dual_code(gens[name])
        check(len(dual) == 2 ** (n - k), f"P2: dual size {name}")
        for (x, y) in [(Fraction(1), Fraction(1)), (Fraction(2), Fraction(1)), (Fraction(1), Fraction(2)), (Fraction(3, 2), Fraction(1, 3))]:
            lhs = weight_enumerator(dual, x, y)
            rhs = weight_enumerator(code, x + y, x - y) / (2 ** k)
            check(lhs == rhs, f"P2: MacWilliams W_dual(x,y)=W(x+y,x-y)/2^k for {name} at ({x},{y})")
        for (u, v) in PYTH:
            p, z = bsc_params(u, v)
            b = bhatta(code, z)
            check(1 + b == weight_enumerator(code, Fraction(1), z),
                  f"P2: 1+B = W_C(1,Z) for {name} (u,v)=({u},{v})")
            check(weight_enumerator(code, Fraction(1), z) == weight_enumerator(dual, 1 + z, 1 - z) / (2 ** (n - k)),
                  f"P2: dual form 1+B = W_dual(1+Z,1-Z)/2^(n-k) for {name} (u,v)=({u},{v})")

    # odd repetition binomial tails vs Z^{2k+1} and Z^{2k+1}/sqrt(2k+1)
    tail_findings = []
    for name, k2 in (("R3", 1), ("R5", 2), ("R7", 3)):
        n = 2 * k2 + 1
        code = codes[name]
        for (u, v) in PYTH:
            p, z = bsc_params(u, v)
            tail = sum(Fraction(comb(n, j)) * p ** j * (1 - p) ** (n - j) for j in range(k2 + 1, n + 1))
            pe = pe_ml(code, p)
            check(pe == tail, f"P2: P_e^ML({name},p) == binomial tail at (u,v)=({u},{v})")
            check(pe <= z ** n, f"P2: P_e <= Z^{n} for {name} (u,v)=({u},{v})")
            # P_e <= Z^n / sqrt(n)  <=>  n * P_e^2 <= Z^{2n}
            check(n * pe * pe <= z ** (2 * n), f"P2: P_e <= Z^{n}/sqrt({n}) for {name} (u,v)=({u},{v})")
            tail_findings.append(f"{name} (u,v)=({u},{v}): P_e={pe}, Z^{n}={z**n}")
    findings["rep_tails"] = tail_findings[:5]

    # ternary tetracode self-dual MacWilliams
    tetra = tetracode()
    for (x, y) in [(Fraction(1), Fraction(1)), (Fraction(2), Fraction(1)), (Fraction(1), Fraction(3)), (Fraction(5, 2), Fraction(2, 7))]:
        lhs = ter_weight_enumerator(tetra, x, y)
        rhs = ter_weight_enumerator(tetra, x + 2 * y, x - y) / 9
        check(lhs == rhs, f"P2: ternary self-dual W(x,y)=W(x+2y,x-y)/9 at ({x},{y})")
        check(lhs == x ** 4 + 8 * x * y ** 3, f"P2: ternary W == x^4 + 8xy^3 at ({x},{y})")
    return findings


# ===========================================================================
# PILLAR 3
# ===========================================================================
def pillar3():
    findings = {}
    tetra = tetracode()
    wu = [1] * 9
    xs = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    ys = [moment(tetra, wu, t) for t in xs]
    coeffs = lagrange_coeffs(xs, ys)
    check(len(coeffs) == 5 and all(c.denominator == 1 for c in coeffs),
          "P3: F_tetra(t) has 5 integer coefficients")
    findings["F_tetra_coeffs"] = [str(c) for c in coeffs]
    t_check = [Fraction(1, 3), Fraction(1, 5), Fraction(2, 5), Fraction(1, 2), Fraction(3, 5),
               Fraction(2, 3), Fraction(3, 4), Fraction(4, 5), Fraction(9, 10), Fraction(1)]
    for t in t_check:
        check(poly_eval(coeffs, t) == moment(tetra, wu, t), f"P3: Lagrange poly == direct moment at t={t}")
    check(poly_eval(coeffs, Fraction(1, 3)) == 8208, "P3: F_tetra(1/3) == 8208")

    extham = mat_mul_vec_rows([row + [sum(row) % 2] for row in [
        [1, 0, 0, 0, 1, 1, 0],
        [0, 1, 0, 0, 1, 0, 1],
        [0, 0, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]], 4)
    for (u, v) in PYTH:
        p, z = bsc_params(u, v)
        b = bhatta(extham, z)
        check(1 + b == 1 + 14 * z ** 4 + z ** 8, f"P3: 1+B(ExtHam8) == 1+14Z^4+Z^8 at (u,v)=({u},{v})")
        lhs = (Fraction(1, 16)) * ((1 + z) ** 8 + 14 * (1 + z) ** 4 * (1 - z) ** 4 + (1 - z) ** 8)
        check(lhs == 1 + 14 * z ** 4 + z ** 8, f"P3: self-dual invariance at Z={z}")
    return findings


def main():
    f1 = pillar1()
    f2 = pillar2()
    f3 = pillar3()
    cert = {
        "suite": "TRIFF_BSC_CODING",
        "target": "Foundation-0/gfq-codes",
        "arithmetic": "exact fractions.Fraction / integer, pure stdlib",
        "total_checks": CHECKS[0],
        "failure_count": len(FAILURES),
        "failures": FAILURES,
        "all_checks_passed": len(FAILURES) == 0,
        "pillar1_findings": f1,
        "pillar2_findings": f2,
        "pillar3_findings": f3,
    }
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    out = Path(__file__).resolve().parent / "TRIFF_BSC_CODING_CERT.json"
    out.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(json.dumps({"checks": CHECKS[0], "failures": len(FAILURES),
                      "all_checks_passed": len(FAILURES) == 0,
                      "cert_sha256": digest}, sort_keys=True))
    if FAILURES:
        for f in FAILURES[:20]:
            print("FAIL:", f)


if __name__ == "__main__":
    main()
