# Quantum MacWilliams duality and projector bounds

Ahraz Arifuddin

The projector linear programme rules out `[[7,1,4]]₂` even though it meets
quantum Singleton with equality. It also admits `[[3,1,2]]` at every local
dimension. A three-qutrit stabiliser realises the latter parameters.

## Normalisation

Write `q = D²` and order coefficients by increasing weight, so entry j
multiplies `x^(n−j) y^j`. For a stabiliser S, a and b count the weights in
S and its symplectic orthogonal. With code dimension `K = D^k`, the raw
enumerators are `A = K² a` and `B = K b`. The normalised constraints are

```text
D^(n−k) b(x,y) = a(x+(q−1)y, x−y)
a₀ = b₀ = 1       0 ≤ aⱼ ≤ bⱼ       aⱼ = bⱼ for j < d.
```

The equality below distance allows degeneracy. For example, the Shor code
has `a₂ = b₂ = 9`. The substitution applied twice scales both inputs by q
and hence every homogeneous form of degree n by `D^(2n)`.

## Two feasible families

For pure `[[5,1,3]]`, set `a₁ = a₂ = b₁ = b₂ = 0`. The first three
transform rows on columns 3 through 5 have determinant `−D⁶`. Substitution
therefore identifies the unique solution. With `u = q−1` and `v = q−4`,

```text
a = [1, 0, 0, 0,   5u,     uv]
b = [1, 0, 0, 10u, 5u+5uv, uv+u(uv+6)].
```

For `[[3,1,2]]`, the vectors `[1,0,0,u]` and `[1,0,3u,u(q−2)]` satisfy the
same constraints at length three. In dimension three, the all-X and
all-Z generators commute because their symplectic product is zero modulo
three. Their subgroup and orthogonal give `[1,0,0,8]` and `[1,0,24,56]`.
LP feasibility alone does not imply a code exists in every dimension.

## Infeasibility witnesses

Let row j be the coefficient of weight j in the transformed a minus
`D^(n−k) aⱼ`. Each row below d vanishes. Multiply these rows, starting
at zero, by the following vectors and sum them.

| Parameters | Multipliers | Result after collecting terms |
|---|---|---|
| `[[4,1,3]]` | 6, 3, 1 | D³(D−1)(6a₀+3a₁+a₂) |
| `[[5,2,3]]` | 10, 4, 1 | D³((D−1)(10a₀+4a₁+a₂)+D(2a₁+2a₂+a₃)) |
| `[[7,1,4]]₂` | 49, 13, 7, 3 | 1344a₀+1472a₁+512a₂+64a₃+64a₆ |

Each sum is strictly positive. The first two vectors come from the
second binomial moment, with entries `binom(n,2), n−1, 1`. In the last
row, `n−k = 6 = 2(d−1)`, so the contradiction goes beyond Singleton.
The integer proofs allow any positive a₀ after clearing denominators.
The displayed identities also give the same contradiction over the reals.

## What is checked

Lean 4.36.0 formalises the substitution, induction on homogeneous forms,
the two polynomial identities and inequalities, and the three contradictions
above. A verified sparse polynomial evaluator collects identical monomials.
The finite proofs recompute the signed Krawtchouk sums for all nine pairs
of normalised enumerators, including the failure of the classical substitution.

Python independently enumerates stabiliser subgroups and symplectic
orthogonals over the prime fields of orders 2, 3 and 5. It also checks
Krawtchouk orthogonality through degree seven, verifies an additional
`[[6,1,4]]₂` exclusion and tests a non-isotropic subgroup. That subgroup
retains additive duality but violates the projector inequality.

The formally verified claims concern the enumerators and the stated LP
constraints. The correspondence with physical projectors and the Python
subgroup enumeration are outside the Lean proof. The study awaits review.

## Reproduce

Run from this directory with Python 3 and the pinned Lean toolchain.
Each Python command regenerates the same JSON with 3,484 successful checks.

```sh
python3 -I -B verify_qudit_macwilliams.py
python3 -I -O -B verify_qudit_macwilliams.py
python3 -I -B -W error verify_qudit_macwilliams.py
sha256sum -c SHA256SUMS
cd lean
lake build
lake env leanchecker --fresh QuditQuantumMacWilliams
audit=$(mktemp --suffix=.lean)
echo 'import QuditQuantumMacWilliams' > "$audit"
awk '/^theorem / {print "#print axioms Qudit." $2}' QuditQuantumMacWilliams.lean >> "$audit"
lake env lean "$audit"
rm "$audit"
```

Each theorem should report that it does not depend on any axioms.
