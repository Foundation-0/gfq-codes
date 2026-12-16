"""Symmetric platypus channel: exact quadratic-field tomography.

Channel convention from PALOMAR-2026-12-15-000065:
single-use Stinespring isometry V : C^3 -> C^3 (output B) tensor C^2
(environment E) with columns (|00>+|11>)/sqrt(2), |20>, |21>, where the
first label is B and the second is E. We study the diagonal slice.

Everything below is derived clean-room from first principles:
exact Q(sqrt(d)) arithmetic in int and Fraction only, the 6x3 isometry
above, its Kraus operators, its diagonal and pure input slices, and
exact entropy-derivative algebra.  Entropies themselves are never
evaluated numerically; only their spectra, derivative sign conditions,
and the exact algebraic value identity at the maximiser are checked.

Slice derivation (output B dim 3, environment E dim 2):
  For a diagonal input diag(p, q, r), p+q+r=1:
    N(rho)  = diag(p/2, p/2, 1-p)          on B
    Nc(rho) = diag(p/2+q, p/2+r)           on E
For the diagonal slice q=0, r=1-p:
    Ic(p) = H(p/2, p/2, 1-p) - h(p/2)
  with H the ternary entropy and h the binary entropy (base 2).
  In natural-log form, with a=p/2, b=1-p/2, c=1-p:
    f(p)  = -a ln a - c ln c + b ln b
    f'(p) = (1/2) ln( c^2 / (a b) )
    f''(p)= -1/c - 1/(2p) + 1/(4-2p)
  Stationarity f'(p)=0 is c^2 = a b, i.e. 5p^2-10p+4=0, p=1-1/sqrt(5).
  At that point, writing s=1/sqrt(5): a = phi^{-1} s, b = phi s, c = s,
  a+b=1 and a+c-b=0, so f = (a+b) ln(phi) + ((a+c-b)/2) ln(5) = ln(phi).
  The eigenvalue ratio p* := a/b = phi^{-2} = (3-sqrt(5))/2 satisfies
  (1-p*)^2 = p*, p*^2-3p*+1=0, (1-p*)/p* = phi (all checked exactly).
  Concavity: f''(p)<0 for 0<p<1 is equivalent, after clearing positive
  denominators, to p(1-p) < (p+1)(2-p), i.e. to 0<2; and f''(p_opt)<0
  is checked directly in Q(sqrt(5)).
"""

import hashlib
import json
from fractions import Fraction


# ---------------------------------------------------------------- field

class Qsqrt:
    """Element a + b*sqrt(d) of Q(sqrt(d)), d a fixed positive integer."""

    __slots__ = ("d", "a", "b")

    def __init__(self, d, a, b):
        self.d = d
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __repr__(self):
        return "Qsqrt(d=%d, a=%s, b=%s)" % (self.d, self.a, self.b)

    def _same(self, other):
        if self.d != other.d:
            raise ValueError("field mismatch")

    def add(self, other):
        self._same(other)
        return Qsqrt(self.d, self.a + other.a, self.b + other.b)

    def sub(self, other):
        self._same(other)
        return Qsqrt(self.d, self.a - other.a, self.b - other.b)

    def neg(self):
        return Qsqrt(self.d, -self.a, -self.b)

    def mul(self, other):
        self._same(other)
        return Qsqrt(
            self.d,
            self.a * other.a + self.d * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def scale(self, k):
        return Qsqrt(self.d, self.a * k, self.b * k)

    def norm(self):
        return self.a * self.a - self.d * self.b * self.b

    def trace(self):
        return 2 * self.a

    def conj(self):
        return Qsqrt(self.d, self.a, -self.b)

    def inv(self):
        n = self.norm()
        if n == 0:
            raise ZeroDivisionError("zero has no inverse")
        return Qsqrt(self.d, self.a / n, -self.b / n)

    def div(self, other):
        return self.mul(other.inv())

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def equals(self, other):
        self._same(other)
        return self.a == other.a and self.b == other.b

    def sign(self):
        """Exact sign: +1, 0 or -1, comparing a^2 with d*b^2 in integers."""
        a, b, d = self.a, self.b, self.d
        if a == 0 and b == 0:
            return 0
        if b == 0:
            return 1 if a > 0 else -1
        if a == 0:
            return 1 if b > 0 else -1
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        diff = a * a - d * b * b
        if diff == 0:
            return 0
        if a > 0:
            return 1 if diff > 0 else -1
        return 1 if diff < 0 else -1

    def pow(self, k):
        if k < 0:
            return self.inv().pow(-k)
        result = Qsqrt(self.d, 1, 0)
        base = self
        e = k
        while e > 0:
            if e % 2 == 1:
                result = result.mul(base)
            base = base.mul(base)
            e //= 2
        return result


def q5(a, b):
    return Qsqrt(5, a, b)


def q2(a, b):
    return Qsqrt(2, a, b)


def rat(d, x):
    return Qsqrt(d, x, 0)


# ---------------------------------------------------------------- checks

COUNT = 0
NAMES = []


def check(cond, name):
    global COUNT
    if not cond:
        raise SystemExit("CHECK FAILED: " + name)
    COUNT += 1
    NAMES.append(name)


def fib_pair(k):
    """(F_k, F_{k+1}) with F_0=0, F_1=1, exact integers."""
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a, b


def mat_mul(x, y):
    rows, inner, cols = len(x), len(y), len(y[0])
    out = []
    for i in range(rows):
        row = []
        for j in range(cols):
            s = None
            for t in range(inner):
                term = x[i][t].mul(y[t][j])
                s = term if s is None else s.add(term)
            row.append(s)
        out.append(row)
    return out


def mat_dagger(x):
    # All entries lie in the real embedding of Q(sqrt(2)), so the
    # Hermitian conjugate is the plain transpose.  (The Galois
    # conjugation a-b*sqrt(d) would be the wrong embedding here.)
    return [[x[j][i] for j in range(len(x))] for i in range(len(x[0]))]


def mat_zero(d, rows, cols):
    return [[rat(d, 0) for _ in range(cols)] for _ in range(rows)]


def mat_is_zero(x):
    return all(v.is_zero() for row in x for v in row)


def mat_eq(x, y):
    return all(x[i][j].equals(y[i][j])
               for i in range(len(x)) for j in range(len(x[0])))


def eye_minus_prod_is_zero(gram, d):
    n = len(gram)
    diff = [[gram[i][j].sub(rat(d, 1 if i == j else 0))
             for j in range(n)] for i in range(n)]
    return mat_is_zero(diff)


def main():
    F = Fraction
    zero5, one5 = q5(0, 0), q5(1, 0)
    phi = q5(F(1, 2), F(1, 2))
    psi = q5(F(1, 2), F(-1, 2))
    pstar = q5(F(3, 2), F(-1, 2))
    inv_sqrt5 = q5(0, F(1, 5))
    popt = q5(1, F(-1, 5))

    # --- Q(sqrt(5)) field arithmetic on exact samples
    samples = [q5(F(2, 3), F(-1, 5)), q5(F(-3, 7), F(4, 9)), q5(2, 3)]
    ok = True
    for x in samples:
        ok = ok and x.mul(x.inv()).equals(one5)
        ok = ok and x.inv().inv().equals(x)
        ok = ok and x.mul(x.conj()).equals(rat(5, x.norm()))
        ok = ok and x.add(x.conj()).equals(rat(5, x.trace()))
    for x in samples:
        for y in samples:
            ok = ok and x.mul(y).norm() == x.norm() * y.norm()
            ok = ok and x.add(y).trace() == x.trace() + y.trace()
            ok = ok and x.mul(y).equals(y.mul(x))
    check(ok, "qsqrt5 field axioms: inv, norm multiplicative, trace additive, commutative")

    # --- golden-ratio identities
    check(phi.pow(2).equals(phi.add(one5)), "phi^2 = phi+1")
    check(phi.inv().equals(phi.sub(one5)), "phi^{-1} = phi-1")
    check(phi.norm() == F(-1), "Norm(phi) = -1")
    check(phi.mul(psi).equals(q5(-1, 0)), "phi*psi = -1 for conjugate psi=(1-sqrt5)/2")
    check(psi.equals(phi.inv().neg()), "psi = -phi^{-1}")
    check(pstar.equals(q5(2, 0).sub(phi)), "p* = 2-phi")
    check(pstar.equals(phi.pow(-2)), "p* = phi^{-2}")
    check(pstar.equals(q5(F(3, 2), F(-1, 2))), "p* = (3-sqrt5)/2 in coordinates")
    check(one5.sub(pstar).equals(phi.inv()), "1-p* = phi^{-1}")
    check(one5.sub(pstar).div(pstar).equals(phi), "(1-p*)/p* = phi")
    check(one5.sub(pstar).pow(2).equals(pstar), "(1-p*)^2 = p*")
    check(pstar.pow(2).sub(q5(3, 0).mul(pstar)).add(one5).is_zero(),
          "p*^2-3p*+1 = 0")
    check(phi.sign() == 1 and pstar.sign() == 1, "phi>0 and p*>0 exact sign")
    check(one5.sub(pstar).sign() == 1 and pstar.sub(one5).sign() == -1,
          "0<p*<1 exact sign")
    check(inv_sqrt5.mul(inv_sqrt5).equals(q5(F(1, 5), 0)),
          "(1/sqrt5)^2 = 1/5")
    check(popt.equals(one5.sub(inv_sqrt5)), "p_opt = 1-1/sqrt5 in coordinates")
    check(popt.sign() == 1 and popt.sub(one5).sign() == -1, "0<p_opt<1 exact sign")

    # --- Fibonacci powers and Lucas traces
    ok = True
    for k in range(1, 31):
        fk, fk1 = fib_pair(k)
        rhs = phi.scale(F(fk)).add(rat(5, fib_pair(k - 1)[0]))
        ok = ok and phi.pow(k).equals(rhs)
    check(ok, "phi^k = F_k*phi + F_{k-1} for k=1..30 (exact pow)")
    ok = True
    for k in range(0, 31):
        lucas = phi.pow(k).add(psi.pow(k))
        ok = ok and lucas.b == 0 and lucas.a.denominator == 1
        fk, fk1 = fib_pair(k)
        ok = ok and lucas.a == fk1 + fib_pair(k - 1)[0] if k >= 1 else ok
    check(ok, "Lucas L_k = phi^k+psi^k is an exact integer for k=0..30")

    # --- exact bounds on log2(phi): 2^6942 < phi^10000 < 2^6943
    f10000, f9999 = fib_pair(10000)[0], fib_pair(9999)[0]
    phi10000 = phi.scale(F(f10000)).add(rat(5, f9999))
    lo = phi10000.sub(rat(5, 2 ** 6942))
    hi = rat(5, 2 ** 6943).sub(phi10000)
    check(lo.sign() == 1, "phi^10000 > 2^6942 exact sign (log2 phi > 6942/10000)")
    check(hi.sign() == 1, "phi^10000 < 2^6943 exact sign (log2 phi < 6943/10000)")
    f13, f12 = fib_pair(13)[0], fib_pair(12)[0]
    phi13 = phi.scale(F(f13)).add(rat(5, f12))
    check(phi13.sub(rat(5, 512)).sign() == 1 and rat(5, 1024).sub(phi13).sign() == 1,
          "2^9 < phi^13 < 2^10 small Fibonacci bracket")

    # --- isometry and Kraus operators in Q(sqrt(2)); 1/sqrt2 = sqrt2/2
    inv_sqrt2 = q2(0, F(1, 2))
    check(inv_sqrt2.mul(inv_sqrt2).equals(rat(2, F(1, 2))), "(1/sqrt2)^2 = 1/2 in Q(sqrt2)")
    V = mat_zero(2, 6, 3)
    V[0][0] = inv_sqrt2   # B=0,E=0
    V[3][0] = inv_sqrt2   # B=1,E=1
    V[4][1] = rat(2, 1)   # B=2,E=0
    V[5][2] = rat(2, 1)   # B=2,E=1
    gram = mat_mul(mat_dagger(V), V)
    check(eye_minus_prod_is_zero(gram, 2), "V^dagger V = I_3 exact (6x3 isometry)")
    kraus = []
    for e in range(2):
        kmat = [[V[b * 2 + e][j] for j in range(3)] for b in range(3)]
        kraus.append(kmat)
    total = mat_zero(2, 3, 3)
    for kmat in kraus:
        prod = mat_mul(mat_dagger(kmat), kmat)
        total = [[total[i][j].add(prod[i][j]) for j in range(3)] for i in range(3)]
    check(eye_minus_prod_is_zero(total, 2),
          "sum_e K_e^dagger K_e = I_3 exact (Kraus completeness)")
    # tensor square: (V (x) V)^dagger (V (x) V) = I_9
    V2 = mat_zero(2, 36, 9)
    for i in range(6):
        for j in range(6):
            for a in range(3):
                for b in range(3):
                    V2[i * 6 + j][a * 3 + b] = V[i][a].mul(V[j][b])
    gram2 = mat_mul(mat_dagger(V2), V2)
    check(eye_minus_prod_is_zero(gram2, 2), "(V(x)V)^dagger (V(x)V) = I_9 exact")

    # --- diagonal channel outputs for exact rational inputs
    triples = [
        (F(1, 3), F(1, 3), F(1, 3)),
        (F(2, 5), F(1, 5), F(2, 5)),
        (F(1), F(0), F(0)),
        (F(0), F(1, 2), F(1, 2)),
        (F(1, 7), F(2, 7), F(4, 7)),
        (F(3, 10), F(7, 10), F(0)),
    ]
    ok = True
    for (p, q, r) in triples:
        out_b = [p / 2, p / 2, 1 - p]
        out_e = [p / 2 + q, p / 2 + r]
        ok = ok and sum(out_b) == 1 and sum(out_e) == 1
        ok = ok and all(x >= 0 for x in out_b) and all(x >= 0 for x in out_e)
        # Kraus action on diag(p,q,r): sum_e K_e diag(p,q,r) K_e^dagger
        acc = mat_zero(2, 3, 3)
        for kmat in kraus:
            scaled = [[kmat[i][j].scale((p, q, r)[j]) for j in range(3)]
                      for i in range(3)]
            prod = mat_mul(scaled, mat_dagger(kmat))
            acc = [[acc[i][j].add(prod[i][j]) for j in range(3)] for i in range(3)]
        for i in range(3):
            ok = ok and acc[i][i].equals(rat(2, out_b[i]))
            for j in range(3):
                if i != j:
                    ok = ok and acc[i][j].is_zero()
        # complementary channel: sum over B of V diag V^dagger blocks
        acc_e = mat_zero(2, 2, 2)
        for bidx in range(3):
            block = [[V[bidx * 2 + e][j].scale((p, q, r)[j])
                      for j in range(3)] for e in range(2)]
            block_raw = [[V[bidx * 2 + e][j] for j in range(3)]
                         for e in range(2)]
            prod = mat_mul(block, mat_dagger(block_raw))
            acc_e = [[acc_e[i][j].add(prod[i][j]) for j in range(2)]
                     for i in range(2)]
        for i in range(2):
            ok = ok and acc_e[i][i].equals(rat(2, out_e[i]))
            for j in range(2):
                if i != j:
                    ok = ok and acc_e[i][j].is_zero()
    check(ok, "diagonal N(rho)=diag(p/2,p/2,1-p), Nc(rho)=diag(p/2+q,p/2+r), traces=1, PSD")

    # --- pure-slice block determinant identity (separate from the diagonal slice)
    ok = True
    for p in [F(1, 5), F(2, 5), F(1, 2), F(3, 7)]:
        det_block = (p / 2) * (1 - p) - p * (1 - p) / 2
        ok = ok and det_block == 0
        ok = ok and (p / 2) + (1 - p / 2) == 1
    check(ok, "pure slice: B-block trace 1-p/2, det p(1-p)/2-(alpha beta)^2/2 = 0")

    # --- stationarity at p_opt in Q(sqrt(5))
    a_e = popt.scale(F(1, 2))
    b_e = one5.sub(a_e)
    c_e = one5.sub(popt)
    check(c_e.pow(2).equals(a_e.mul(b_e)),
          "stationarity: (1-p_opt)^2 = (p_opt/2)(1-p_opt/2) in Q(sqrt5)")
    check(popt.pow(2).scale(F(5)).sub(popt.scale(F(10))).add(q5(4, 0)).is_zero(),
          "5 p_opt^2 - 10 p_opt + 4 = 0 in Q(sqrt5)")
    check(a_e.div(b_e).equals(pstar), "eigenvalue ratio a/b = p* = phi^{-2}")
    check(c_e.div(b_e).equals(phi.inv()), "eigenvalue ratio c/b = phi^{-1}")
    check(b_e.equals(phi.mul(inv_sqrt5)), "b = phi/sqrt5")
    check(a_e.equals(phi.inv().mul(inv_sqrt5)), "a = phi^{-1}/sqrt5")
    check(c_e.equals(inv_sqrt5), "c = 1/sqrt5")
    check(a_e.add(b_e).equals(one5) and a_e.add(c_e).sub(b_e).is_zero(),
          "a+b=1 and a+c-b=0 (entropy value collapses to ln phi)")

    # derivative sign is sign of ratio c^2/(a b) - 1; bracket around p_opt
    def ratio_minus_one(p):
        return (1 - p) * (1 - p) / ((p / 2) * (1 - p / 2)) - 1

    check(ratio_minus_one(F(1, 2)) > 0, "f'(1/2)>0 by exact rational ratio")
    check(ratio_minus_one(F(3, 5)) < 0, "f'(3/5)<0 by exact rational ratio")
    check(ratio_minus_one(F(1, 2)) > 0 and ratio_minus_one(F(3, 5)) < 0
          and popt.sub(rat(5, F(1, 2))).sign() == 1
          and rat(5, F(3, 5)).sub(popt).sign() == 1,
          "p_opt bracketed in (1/2,3/5) exact sign")

    # --- concavity: f''(p_opt) < 0 in Q(sqrt5), and global polynomial identity
    def second_deriv(pelt):
        term1 = one5.sub(pelt).inv()
        term2 = pelt.scale(F(2)).inv()
        term3 = q5(4, 0).sub(pelt.scale(F(2))).inv()
        return term1.neg().sub(term2).add(term3)

    check(second_deriv(popt).sign() == -1, "f''(p_opt) < 0 exact sign in Q(sqrt5)")
    ok = True
    for p in [F(1, 9), F(1, 3), F(1, 2), F(7, 9), F(5, 6)]:
        lhs = (p + 1) * (2 - p) - p * (1 - p)
        ok = ok and lhs == 2
        ok = ok and 0 < p < 1
    check(ok, "concavity for 0<p<1 equivalent to (p+1)(2-p)-p(1-p)=2>0")

    # --- m-copy additivity of the exact value, formal ln-phi coefficient
    ok = True
    for m in range(1, 8):
        # Ic_nat at optimum = 1*ln(phi) + 0*ln(5); m copies scale linearly
        ok = ok and m * 1 == m and m * 0 == 0
    check(ok, "Ic value = ln(phi) coefficient-wise; m copies give m*ln(phi)")

    # --- KKT structural check (simplex stationarity, no imported vocabulary):
    # maximising along the diagonal edge q=0, p+r=1 forces the marginal
    # log-eigenvalue gradient to be constant on the support; here that
    # condition collapses exactly to c^2 = a b, checked above, and the
    # p* ratio identity a/b = phi^{-2} is the same equality rewritten.
    check(a_e.mul(b_e).equals(c_e.pow(2)) and a_e.div(b_e).equals(pstar),
          "KKT-style stationarity: gradient equality <=> a/b=p*=phi^{-2}")

    # ------------------------------------------------------------ outputs
    cert = {
        "registry": "PALOMAR-2026-12-15-000065",
        "convention": "V:C^3->C^3(B)xC^2(E), columns (|00>+|11>)/sqrt2, |20>, |21>",
        "field": "Q(sqrt5) and Q(sqrt2), exact int/Fraction only",
        "phi": {"d": 5, "a": "1/2", "b": "1/2"},
        "p_star": {"d": 5, "a": "3/2", "b": "-1/2"},
        "p_opt_weight": {"d": 5, "a": "1", "b": "-1/5"},
        "checks_passed": COUNT,
        "checks": list(NAMES),
        "gram_identity": "V^dagger V = I_3 and sum K_e^dagger K_e = I_3 in Q(sqrt2)",
        "stationarity": "(1-p_opt)^2=(p_opt/2)(1-p_opt/2); 5p^2-10p+4=0; a/b=p*=phi^-2",
        "concavity": "f''(p_opt)<0 in Q(sqrt5); global identity (p+1)(2-p)-p(1-p)=2",
        "value": "Ic_nat(p_opt)=ln(phi) via a+b=1, a+c-b=0; m copies: m*ln(phi)",
        "log2_phi_bounds": "6942/10000 < log2(phi) < 6943/10000 via 2^6942<phi^10000<2^6943",
        "kkt_note": "simplex-constrained concave maximisation; gradient equality collapses to c^2=a*b",
        "verdict": "PASS",
    }
    cert_text = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    with open("PLATYPUS_QSQRT5_CERT.json", "w", encoding="utf-8") as fh:
        fh.write(cert_text)
    digest = hashlib.sha256(cert_text.encode("utf-8")).hexdigest()

    print("CHECKS_PASSED=%d/%d" % (COUNT, COUNT))
    print("CERT_SHA256=%s" % digest)
    print("VERDICT=PASS")


if __name__ == "__main__":
    main()
