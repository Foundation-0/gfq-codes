# Qudit MacWilliams–Rains linear programming bounds

**Ahraz Arifuddin**

The quantum Singleton bound $n-k \ge 2(d-1)$ admits $[[11,7,3]]_3$, $[[12,6,4]]_3$, $[[13,5,5]]_3$, $[[18,14,3]]_4$, $[[27,23,3]]_5$ and $[[51,47,3]]_7$, yet none of these qudit codes exists, because each one's Shor–Laflamme linear programme is infeasible and an exact integer Farkas certificate says so. The same programme is satisfied by the weight enumerators of real codes over $q = 2, 3, 4, 5, 7$, so the constraints are not vacuous. The binary Rains shadow inequality, though, cannot be carried over to odd $q$ with its sign $(-1)^i$ unchanged: for odd $q$ it fails on codes that exist, and imposed as an extra constraint it rules out $[[3,1,2]]_3$ and $[[5,1,3]]_3$, both of which exist.

Status: **claimed**. The Farkas certificates, the feasibility witnesses and the shadow counterexamples are checked by the Lean 4 kernel with no axioms; the analytic inputs listed under *Scope* are cited, not formalised.

## Setting

An $[[n,k,d]]_q$ code has dimension $K = q^k$ in $(\mathbb{C}^q)^{\otimes n}$, and its error basis is the $q^2$-letter Pauli alphabet, so the Krawtchouk polynomials are taken with $Q = q^2$:

$$K_j(i) = \sum_{r=0}^{j} (-1)^r (Q-1)^{j-r} \binom{i}{r}\binom{n-i}{j-r}.$$

With the Shor–Laflamme enumerators $A$ and $B$ normalised so that $A_0 = B_0 = 1$, the quantum MacWilliams identity is $q^n B_j = K \sum_i A_i K_j(i)$, and a code of minimum distance $d$ satisfies

$$A_0 = 1,\qquad B_j = A_j \ (j < d),\qquad B_j \ge A_j \ge 0 \ (j \le n).$$

The Lean file clears denominators and works with $T_j(A) = K\sum_i A_i K_j(i) - q^n A_j = q^n(B_j - A_j)$, so every constraint becomes an inequality between natural numbers once each Krawtchouk value is split into its even-$r$ and odd-$r$ parts. A pure code adds $A_j = 0$ for $1 \le j < d$. The naive shadow row is $S_j(A) = \sum_i (-1)^i A_i K_j(i) \ge 0$, which is Rains' shadow condition for $q = 2$.

## Results

**Impossibility.** For each of the following parameters (all with multipliers on the equality rows $B_j = A_j$ only), a non-negative integer combination of the admissible rows has strictly negative constant coefficient and non-positive coefficients everywhere else. Since $A_0 = 1$ and $A_i \ge 0$, no enumerator can satisfy the system, whether or not the code is degenerate.

| code | Singleton | sphere packing | multipliers on $T_0 \le 0,\ T_1 \le 0,\ \dots$ |
|---|---|---|---|
| $[[11,7,3]]_3$ | satisfied | $89 > 81$ | $37, 1, 1$ |
| $[[12,6,4]]_3$ | satisfied | satisfied | $148, 16, 4, 1$ |
| $[[13,5,5]]_3$ | satisfied | satisfied | $962, 170, 38, 11, 2$ |
| $[[18,14,3]]_4$ | satisfied | $271 > 256$ | $121, 1, 1$ |
| $[[27,23,3]]_5$ | satisfied | $649 > 625$ | $301, 1, 1$ |
| $[[51,47,3]]_7$ | satisfied | $2449 > 2401$ | $1177, 1, 1$ |

The $d = 3$ rows lie one step beyond sphere-packing equality: $[[q^2+1,\, q^2-3,\, 3]]_q$ (that is, $[[10,6,3]]_3$, $[[17,13,3]]_4$, $[[26,22,3]]_5$, $[[50,46,3]]_7$) is LP-feasible, and adding one qudit while keeping $n-k = 4$ is not. The certificate excludes degenerate codes as well, whereas the sphere-packing count assumes a non-degenerate code. The LP bound is strictly stronger than both Singleton and sphere packing at $[[12,6,4]]_3$ and $[[13,5,5]]_3$. The boundary feasibility is checked in Python only.

For comparison, with the shadow rows switched on for $q = 2$, the same checker rules out $[[7,3,3]]_2$, $[[7,1,4]]_2$, $[[3,1,2]]_2$ and a pure $[[4,0,3]]_2$, all of which the Singleton bound allows. These are classical facts; reproducing them tests the checker.

**Non-vacuity.** The exact enumerators of explicit stabiliser codes satisfy every row: $[[5,1,3]]_q$ for $q = 2,3,5,7$, $[[4,2,2]]_q$ for $q = 2,3,5$, $[[3,1,2]]_q$ for $q = 3,5,7$, the pure $[[6,0,4]]_2$ and $[[4,0,3]]_3$, and the MDS enumerators of $[[5,1,3]]_4$ and $[[4,2,2]]_4$. For the binary codes the shadow rows are included. The quantum MacWilliams identity holds exactly for all 22 certified $(A, B)$ pairs, and the Krawtchouk involution $\sum_j K_i(j)K_j(l) = Q^n\delta_{il}$ is checked for $q \in \{2,3,4,5,7\}$ at $n \le 5$.

**The shadow sign is binary.** For every certified binary enumerator the shadow vector is non-negative, as Rains' theorem requires. For odd $q$, real codes give a negative $(q^n/K)\,S_j$:

| code | $j$ | $(q^n/K)\,S_j$ |
|---|---|---|
| $[[3,1,2]]_3$ | 0 | $-7$ |
| $[[3,1,2]]_5$ | 0 | $-23$ |
| $[[3,1,2]]_7$ | 0 | $-47$ |
| $[[4,0,3]]_3$ | 1 | $-320$ |
| $[[5,1,3]]_3$ | 2 | $-800$ |
| $[[5,1,3]]_5$ | 0 | $-383$ |
| $[[5,1,3]]_7$ | 0 | $-1919$ |

Each of these enumerators satisfies the Shor–Laflamme system, so the failure lies in the transplanted sign, not in the enumerator. Imposing the naive shadow rows gives Farkas certificates against $[[3,1,2]]_3$ and $[[5,1,3]]_3$, which shows that the binary form is unsound as a constraint for odd $q$ rather than merely loose. I suspect the reason is that the binary shadow rests on a quadratic refinement of the symplectic form that is particular to characteristic two, so the sign $(-1)^i$ has nothing to stand on when $q$ is odd; the tables above establish only that the shortcut is wrong, not what should replace it.

## Scope

Lean proves, for every natural-number vector $A$:

- `farkas_sound`: a certificate accepted by `checkCert` makes the system infeasible. The six `no_qudit_*` theorems apply it, and each also recomputes the signed combined coefficients and checks that they match the JSON.
- `shor_laflamme_duality` and `sl_row_decomposition`: the natural-number rows are exactly $q^n B_j$ against $q^n A_j$.
- `qudit_codes_lp_feasible`, `mds_q4_lp_feasible`, `macwilliams_certified_enumerators`, `binary_shadow_lp_bounds` and `odd_q_naive_shadow_obstruction`: the finite statements above.

These are cited, not formalised: the Shor–Laflamme inequalities and the quantum MacWilliams identity for qudits ([Shor and Laflamme](https://arxiv.org/abs/quant-ph/9610040); [Rains](https://arxiv.org/abs/quant-ph/9703001); [Ketkar, Klappenecker, Kumar and Sarvepalli](https://arxiv.org/abs/quant-ph/0508070)), and the binary shadow inequality ([Rains](https://arxiv.org/abs/quant-ph/9611001)). The enumerators are taken as data; that they come from codes is checked in Python, not in Lean. Nothing here claims priority or proposes a change to a code table. An error in the cited normalisation, or in the step from a code to its enumerator, would leave the arithmetic correct while breaking the link to codes.

## Replay

Python 3.10+, standard library only, integer and `fractions.Fraction` arithmetic:

```sh
python3 -I -B verify_qudit_macwilliams_lp.py
python3 -I -O -B verify_qudit_macwilliams_lp.py
python3 -I -B -W error verify_qudit_macwilliams_lp.py
sha256sum QUDIT_MACWILLIAMS_LP_CERT.json
# 5c9402b8d2fa2ac65719a87b34a4ebd5d12172fb5165b7e477926ea3e3740782
```

Each run makes 996 exact checks and rewrites `QUDIT_MACWILLIAMS_LP_CERT.json` byte for byte.

Lean 4.36.0, core only (no Mathlib):

```sh
cd lean
lake build
lake env leanchecker --fresh QuditMacWilliamsLP
```

All 41 theorems report no axioms under `#print axioms`; the file contains no `sorry`, `native_decide` or added axioms. The certificate data in the Lean file is generated from the JSON.
