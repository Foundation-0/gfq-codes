# `GF(7) [55, 10]` Delsarte LP Sharpness Wall and Exact Primal-Dual Optima

A pure-`Init` Lean `v4.36.0` formalisation (zero Mathlib, zero external packages, literal `[]` zero axioms across all 14 exported theorems and every local declaration) of Delsarte's linear programming bound for $q$-ary Hamming schemes and the exact cleared-integer primal-dual LP optima governing the `GF(7)` `[55, 10]` coding frontier.

## Mathematical summary

For $q = 7$, length $n = 55$, and minimum distance $d$, the classical Delsarte linear program over the Hamming association scheme $H(n, q)$ exhibits a sharp phase transition between $d = 40$ and $d = 39$:

| Parameters $(n, q, d)$ | Exact LP optimum $M_{\mathrm{LP}}(n, q, d)$ | Comparison to $7^{10}$ and $7^{11}$ | Formal consequence proved in Lean |
|---|---|---|---|
| $(55, 7, 40)$ | $\dfrac{317{,}755{,}831{,}120}{1{,}357} \approx 2.3416 \times 10^8$ | $< 7^{10} = 282{,}475{,}249$ (gap $65{,}563{,}081{,}773 / 1{,}357$) | No $7$-ary code (linear or nonlinear) of length $55$, distance $\ge 40$, and size $\ge 7^{10}$ exists. |
| $(55, 7, 39)$ | $\dfrac{889{,}630{,}678{,}664}{277} \approx 3.2117 \times 10^9$ | $> 7^{11} = 1{,}977{,}326{,}743 > 7^{10}$ (excess $341{,}911{,}170{,}853 / 277$) | No Delsarte dual polynomial of any degree $\le 55$ can prove $|C| \le 7^{11}$ or $|C| \le 7^{10}$. |
| $(53, 7, 39)$ | $\dfrac{18{,}155{,}728{,}136}{277} \approx 6.5544 \times 10^7$ | $< 7^{10}$ (gap $60{,}089{,}915{,}837 / 277$) | No $7$-ary code of length $53$, distance $\ge 39$, size $\ge 7^{10}$; by shortening, no $(54, \ge 7^{11}, \ge 39)_7$ code; exact $49\times$ scaling $M_{\mathrm{LP}}(55,7,39) = 7^2 M_{\mathrm{LP}}(53,7,39)$. |
| $(56, 7, 41)$ | dual bound $\le \dfrac{972{,}401{,}588{,}479{,}125}{6{,}136{,}245}$ | $< 7^{10}$ | Every $7$-ary code of length $56$ and distance $\ge 41$ has $|C| < 7^{10}$. |
| $(56, 7, 40)$ | dual bound $\le \dfrac{65{,}767{,}830{,}901{,}893{,}120}{40{,}123{,}776}$ | $< 7^{11}$ | Every $7$-ary code of length $56$ and distance $\ge 40$ has $|C| < 7^{11}$. |
| $(57, 7, 41)$ | dual bound $\le \dfrac{77{,}597{,}646{,}760{,}634{,}175}{69{,}953{,}193}$ | $< 7^{11}$ | Every $7$-ary code of length $57$ and distance $\ge 41$ has $|C| < 7^{11}$. |

The exact optima at $(55, 7, 40)$, $(55, 7, 39)$, and $(53, 7, 39)$ are sealed with zero duality gap by exhibiting both a primal-feasible distribution $B$ (checked across all $n + 1$ Krawtchouk moments) and a matching dual-feasible polynomial $a$. At $(55, 7, 39)$, the primal witness is an obstruction theorem: any progress on lowering the upper bound for `[55, 10]_7` below $d = 39$ must go beyond the classical Delsarte LP relaxation (for instance via linear-code divisibility, residual codes, or higher-order semidefinite bounds).

## Architecture and proof structure

Everything exported for external checking is specified in `Challenge.lean` (223 lines, 12 KiB, zero imports, core Lean `Int` and `Nat` only) and re-exported with complete proofs by `Solution.lean`.

1. **Definitions (`GF7Delsarte/Defs.lean`, byte-identical prefix of `Challenge.lean`):**
   Binomial coefficients `choose`, alternating signs `altSign`, Krawtchouk polynomials `krawtchouk q n j x`, finite sums `sumRange`, `krawtchoukMoment`, `delsartePoly`, `PrimalFeasible`, `DualFeasible`, `liftDual`, Hamming distance `hammingDist`, code distance counts `distCount`, and finite $q$-ary codes `IsCode q n d C`.
2. **Part I — Universal Krawtchouk identities and Delsarte LP theory (`GF7Delsarte/IntArith.lean`, `GF7Delsarte/Krawtchouk.lean`, `GF7Delsarte/Delsarte.lean`):**
   - `krawtchouk_zero_and_boundary` and `krawtchouk_shortening_identity`.
   - `delsarte_bilinear_fubini`, `delsarte_weak_duality`, `delsarte_lp_impossibility_wall`, and `delsarte_dual_shortening`.
3. **Part II — Integer sum-of-squares code-to-LP bridge (`GF7Delsarte/CodeBridge.lean`):**
   - `code_krawtchouk_moment_nonneg`: proves $0 \le \sum_{i=0}^{n} B_i(C)\, K_j^{(n,q)}(i)$ for every finite word list $C$ over $\{0, \dots, q-1\}^n$ ($q \ge 1$) by expanding $(q - 1)^{j - r}(-1)^r$ via a direct integer sum-of-squares factorisation over ordered $j$-tuples of coordinates and alphabet symbols, avoiding complex roots of unity, group characters, and `Real`/`Complex`.
   - `code_is_primal_feasible`, `code_delsarte_bound`, and `code_shortening_bound`: connects arbitrary finite $q$-ary codes (linear or nonlinear, including empty codes) unconditionally to the Delsarte LP bound and one-coordinate shortening.
4. **Part III — Exact `GF(7)` certificates and non-vacuity (`GF7Delsarte/Certificates.lean`):**
   - `gf7_55_40_exact_lp_optimum_and_exclusion`, `gf7_55_39_exact_lp_optimum_and_sharpness_wall`, `gf7_53_39_exact_optimum_shortening_and_49x_scaling`, and `gf7_companion_exclusions_and_nonvacuity` (including a concrete $7$-word repetition code witnessing non-vacuity of `IsCode 7 55 40` and `IsCode 7 55 39`).
   - All integer moment and tail checks are proved sound via the `Nat × Nat` generating-product engine `krawtchoukRowZ` (`krawtchoukRowZ_coeff_eq`), discharging by kernel reduction with zero `native_decide`, zero `set_option`, and zero axioms.

## Scope and boundaries

- **Prior art:** The Hamming-scheme Krawtchouk polynomials and Delsarte LP bound are classical (Delsarte, *Philips Res. Rep. Suppl.* No. 10, 1973; MacWilliams, *Bell Syst. Tech. J.* 42, 1963; parameter tables in Grassl's `codetables.de`). No claim of priority on the underlying LP theory is made; this package certifies the exact rational primal-dual optima and degree-55 sharpness wall around `GF(7) [55, 10]` in axiom-free Lean.
- **Outside Lean:** The exact-$\mathbb{Q}$ Bland simplex solver used to discover the primal-dual rational certificates lives as a standalone stdlib Python script in `verification/verify_gf7_delsarte_sharpness.py` (which also audits 53-bit binary rounding violations on the optimal $(55, 7, 39)$ primal vertex), verified by the zero-shared-code generating-product checker `verification/test_gf7_delsarte_independent.py`. Linear-code restrictions beyond general $q$-ary codes (such as Griesmer or residual-code arguments) are not formalised here.
- **Axiom note:** Every exported theorem and every local declaration uses literally `[]` zero axioms, verified strictly by `scripts/check.sh`. `comparator.json` lists `"permitted_axioms": ["propext"]` solely to accommodate an upstream primitive-export issue in `PalomarSubmission@e54accd4`'s `nanoda_bin` bridge.

## Verification

Run the complete self-contained check suite from this package directory (requires only `elan` with Lean `v4.36.0` and `python3`):

```bash
./scripts/check.sh
```

On memory-constrained hosts, build modules sequentially:

```bash
LAKE_SERIAL=1 ./scripts/check.sh
```

`scripts/check.sh` runs `lake build`, source hygiene checks, `Challenge.lean`/`Defs.lean`/`comparator.json`/`formalization.yaml` parity, kernel-level elaborated `Expr` and transitive local dependency equality plus a full local-module literal `[]` axiom traversal, from-scratch kernel replay (`lake env leanchecker --fresh Solution`), and 3-mode exact-rational Python verification (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Licence

Released under the Apache 2.0 licence (`LICENSE` at repository root).
