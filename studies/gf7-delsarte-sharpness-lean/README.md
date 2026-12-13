# Primal–Dual Delsarte Sharpness for `GF(7) [55, 10]` in Pure-`Init` Lean `4.36.0`

An exact degree-7 Krawtchouk polynomial excludes a linear `[55, 10, 40]` code over $\mathbb{F}_7$ (`results/gf7-upper-bounds`), lowering the upper bound on $d_7(55, 10)$ to $39$. Two mathematical questions immediately follow: could a higher-degree Delsarte polynomial ($\deg \le 55$) push $d_7(55, 10)$ below $39$, and can the entire association-scheme exclusion and sharpness proof be checked in Lean 4's kernel without external libraries or axioms?

Solving the full $55$-degree Delsarte linear program in exact rational arithmetic (Bland's simplex rule over $\mathbb{Q}$, zero floating-point steps) settles both questions with zero duality gap:

1. **Global optimality at $d = 40$:** An explicit $8$-point primal MacWilliams distribution $B^{(40)}$ supported on $\{0, 40, 44, 45, 48, 49, 52, 53\}$ satisfies all $56$ Krawtchouk inequalities ($j = 0, \dots, 55$) and achieves $\sum B_i^{(40)} / B_0^{(40)} = 317755831120 / 1357 < 7^{10}$, matching the degree-7 dual certificate identically (`65,563,081,773` cross-multiplied integer margin below $7^{10}$).
2. **Unbreakable Delsarte LP wall at $d = 39$:** An explicit $10$-point primal MacWilliams distribution $B^{(39)}$ supported on $\{0, 39, 43, 44, 47, 48, 51, 52, 54, 55\}$ satisfies all $56$ Krawtchouk inequalities ($j = 0, \dots, 55$) and matches a degree-9 dual polynomial at the exact rational optimum
   $$M_{\mathrm{LP}}(55, 7, 39) = \frac{889630678664}{277} \approx 3.211663 \times 10^9 > 7^{11} > 7^{10}.$$
   By LP weak duality, **no Delsarte Krawtchouk polynomial of any degree $\le 55$ can exclude `[55, 10, 39]` (or `[55, 11, 39]`) over $\mathbb{F}_7$**.
3. **Exact $7^2 = 49\times$ puncturing identity and projective multiplicity cap:** At length $n = 53$ (where Griesmer gives $g_7(10, 39) = 53$ with zero slack), exact rational simplex certifies $M_{\mathrm{LP}}(53, 7, 39) = 18155728136 / 277 < 7^{10}$ with zero duality gap, so $M_{\mathrm{LP}}(55, 7, 39) = 7^2 \cdot M_{\mathrm{LP}}(53, 7, 39)$ identically. Consequently, no hypothetical `[55, 10, 39]_7` code can have two zero coordinates or three proportional columns in $\mathrm{PG}(9, 7)$ with trivial support, any `[54, 10, 39]_7` code must have dual distance $d^\perp \ge 3$ (forming a simple $54$-point rank-$10$ projective cap matroid in $\mathrm{PG}(9, 7)$ meeting every hyperplane in at most $15$ points), and any weight-$39$ residual code has parameters `[16, 9, \ge 6]_7` inside $\mathbb{F}_7^{10} = \mathrm{AG}(10, 7)$.
4. **53-bit floating-point conditioning collapse:** Because $K_{55}^{(55, 7)}(0) = 6^{55}$ spans $43$ decimal orders of magnitude, rounding the row-normalised matrix $K_j(w) / K_j(0)$ to 53 binary mantissa bits turns $4$ of the $55$ Krawtchouk inequalities falsely negative on the true optimal vertex $B^{(39)}$, causing standard `float64` LP solvers (`HiGHS`) to return $2.2028 \times 10^9$ — an underestimate of more than $1.0088 \times 10^9$ (`31.4%`) on a $55 \times 17$ linear program.

## Pure-`Init` Lean `4.36.0` Verification (`GF7DelsarteSharpness.lean`)

All `44/44` public theorems in [`GF7DelsarteSharpness.lean`](GF7DelsarteSharpness.lean) (`8` association-scheme and `GF(7)` certificate theorems plus `36` constructive signed-integer order lemmas, together with `13` private helpers = `57/57` user theorems total) compile against core `Init` alone (`packages: []`) with **literal `[]` kernel axioms** and pass `leanchecker --fresh`. Krawtchouk rows are evaluated in $O(n^2)$ kernel steps via the Hamming character generating product $\sum_{j=0}^n K_j^{(n, q)}(x) T^j = (1 - T)^x (1 + (q - 1) T)^{n - x}$, avoiding exponential binomial recursion and `native_decide`:

- `delsarte_bilinear_fubini_all_n` — universal discrete Fubini identity $\sum_{j=0}^{\mathrm{deg}} a_j \sum_{i=0}^n B_i K_j(i) = \sum_{i=0}^n B_i \sum_{j=0}^{\mathrm{deg}} a_j K_j(i)$ (`[]` axioms).
- `delsarte_weak_duality_all_n` — universal Delsarte primal–dual inequality $a_0 \sum_{i=0}^n B_i \le B_0 f(0)$ for arbitrary `n, deg, d : Nat` (`[]` axioms).
- `delsarte_primal_size_exclusion` — universal strict cardinality exclusion $\sum_{i=0}^n B_i < B_0 M_{\mathrm{target}}$ whenever $f(0) < a_0 M_{\mathrm{target}}$ (`[]` axioms).
- `delsarte_lp_impossibility_wall_all_n` — universal impossibility theorem $\neg(f(0) \le a_0 M_{\mathrm{target}})$ whenever a primal feasible $B$ exceeds $B_0 M_{\mathrm{target}}$ (`[]` axioms).
- `gf7_55_10_40_primal_dual_exact_optimum` — zero-duality-gap optimality and exclusion certificate for `GF(7) [55, 10, 40]` (`[]` axioms).
- `gf7_55_39_delsarte_lp_sharpness_wall` — degree-55 primal–dual sharpness wall $889630678664 / 277 > 7^{11}$ at `d = 39` (`[]` axioms).
- `gf7_53_10_39_exclusion_and_49x_scaling` — exact exclusion of `[53, 10, 39]_7` and $49\times$ scaling identity (`[]` axioms).
- `gf7_companion_table_exclusions_verified` — kernel check of `[56, 10, 41]_7`, `[56, 11, 40]_7`, and `[57, 11, 41]_7` (`[]` axioms).

## Scope and Honest Attribution

- **Status:** Formally verified algebraic LP bounds and primal–dual sharpness certificates (`Lean 4.36.0` + zero-shared-code exact-$\mathbb{Q}$ Python replay). Proving that $M_{\mathrm{LP}}(55, 7, 39) > 7^{10}$ rules out degree-$\le 55$ two-point Bose–Mesner polynomials, **not** that a linear `[55, 10, 39]_7` code exists (`d_7(55, 10)` remains in `34..39`). Because appending $s$ unconstrained $\mathbb{F}_q$ coordinates scales Hamming-scheme feasible distributions by $q^s$ under Pascal Krawtchouk extension, any Griesmer base parameter with $M_{\mathrm{LP}}(n_0, q, d) > q^{k - s}$ escapes two-point Delsarte exclusion by length $n_0 + s$; crossing $d = 39$ at $n \in \{54, 55\}$ therefore requires three-point Schrijver Terwilliger constraints or projective Griesmer residual classification.
- **Prior art:** P. Delsarte, *Philips Res. Rep. Suppl.* No. 10 (1973); F. J. MacWilliams, *Bell Syst. Tech. J.* 42 (1963); S. Dodunekov and J. Simonis, *Electron. J. Combin.* 5 (1998) (residual code bound); M. Grassl, `codetables.de` (retrieved 25 Oct 2026 in `results/gf7-upper-bounds/sources.json`). This study is strictly add-only under `studies/gf7-delsarte-sharpness-lean/` and leaves `tools/SHA256SUMS` and `results/` untouched.

## Reproducing Everything

```bash
cd studies/gf7-delsarte-sharpness-lean

# 1. Pure-Init Lean 4.36.0 build, 44/44 literal [] axiom check, and cold kernel replay
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh GF7DelsarteSharpness

# 2. Zero-shared-code exact-Q Bland simplex & generating-product verifier (3x interpreter parity)
python3 -I -B test_gf7_delsarte_independent.py
python3 -I -O -B test_gf7_delsarte_independent.py
python3 -I -B -W error test_gf7_delsarte_independent.py
```
