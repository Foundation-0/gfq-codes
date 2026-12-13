# The $q^s$-Slack Escape Law, Residual-Punctured Wall-Break on $\mathrm{GF}(7)\,[54, 10, 39]$ and $[55, 11, 39]$, Genus-2 $[16, 9, 6]_7$ Tightness, and Three-Point Terwilliger Hierarchy

Excluding a linear $[55, 10, 40]$ code over $\mathbb{F}_7$ (`results/gf7-upper-bounds`) leaves $d_7(55, 10) \le 39$, where unconstrained two-point Delsarte linear programming hits a sharp ceiling at $M_{\mathrm{LP}}(55, 7, 39) = 889630678664 / 277 \approx 3.21166 \times 10^9 > 7^{11} > 7^{10}$. This study resolves the four structural questions behind that barrier — what law governs the $q^s$ jump of $M_{\mathrm{LP}}(n_0 + s, q, d)$ above the Griesmer base length $n_0 = g_q(k, d)$, where linear residual exclusions puncture the two-point Krawtchouk cone and break the wall, why every one-dimensional residual of $[55, 10, 39]_7$ survives, and how $\mathrm{GL}_2(\mathbb{F}_7)$ subspace and three-point Shell–Gram Terwilliger cuts separate linear feasibility levels — formalising all `94` public theorems (`194` total user theorems) in Lean `4.36.0`'s bare `Init` kernel (`packages: []`, **literal `[]` axioms**).

## 1. Exact Necessary and Sufficient $q^s$-Slack Escape Law

Differentiating the Krawtchouk generating function $(1 - T)^w (1 + (q - 1)T)^{n + 1 - w}$ yields the symbolic three-term shortening identity proved for all $q \in \mathbb{Z}$ and $w, m, r \in \mathbb{N}$ (`krawtchouk_three_term_shortening_identity`):

$$q(n + 1 - w)\,K_r^{(n, q)}(w) = (n + 1 - r)\,K_r^{(n+1, q)}(w) + (r + 1)\,K_{r+1}^{(n+1, q)}(w), \qquad n = w + m.$$

Multiplying any feasible degree-$n$ dual polynomial $f_n(w) = \sum_{r=0}^n a_r K_r^{(n, q)}(w)$ by $q(n + 1 - w)$ produces a valid degree-$(n + 1)$ dual polynomial with $\tilde{a}_j = (n + 1 - j) a_j + j a_{j-1} \ge 0$ and ratio $f_{n+1}(0) / \tilde{a}_0 = q \cdot f_n(0) / a_0$, establishing the **Universal Delsarte Shortening Upper Bound** (`universal_delsarte_dual_shortening_lift`):

$$M_{\mathrm{LP}}(n_0 + s, q, d) \le q^s \, M_{\mathrm{LP}}(n_0, q, d) \quad \text{for all } (n_0, s, q, d).$$

Equality $M_{\mathrm{LP}}(n + 1, q, d) = q \, M_{\mathrm{LP}}(n, q, d)$ holds **if and only if** an optimal primal witness $A^{(n)}$ lifts under inverse shortening,

$$A_w^{(n+1)} := \frac{n + 1}{n + 1 - w} A_w^{(n)} \quad (0 \le w \le n), \qquad A_{n+1}^{(n+1)} := q \sum_{w=0}^n A_w^{(n)} - \sum_{w=0}^n \frac{n + 1}{n + 1 - w} A_w^{(n)},$$

with **top-weight non-negativity** $A_{n+1}^{(n+1)} \ge 0$ and non-negative $(n + 1)$-Krawtchouk moments (`constructive_inverse_shortening_lift_sum`, `qs_slack_escape_and_step3_breakdown_certificate`). Above the zero-slack Griesmer base $n_0 = 53 = g_7(10, 39)$ ($M_{\mathrm{LP}}(53, 7, 39) = 18155728136 / 277 < 7^{10}$), the lift succeeds twice — $A_{54}^{(54)} = 17283968 / 21329 > 0$ at $s = 1$ ($M_{\mathrm{LP}}(54, 7, 39) = 7 \, M_{\mathrm{LP}}(53, 7, 39) = 127090096952 / 277 > 7^{10}$) and $A_{55}^{(55)} = 96820872837 / 15512 > 0$ at $s = 2$ ($M_{\mathrm{LP}}(55, 7, 39) = 49 \, M_{\mathrm{LP}}(53, 7, 39) = 889630678664 / 277 > 7^{11}$) — and **breaks sharply at $s = 3$ ($n = 56$)** because $A_{56}^{(56)} = -20422967058 / 277 < 0$, forcing $M_{\mathrm{LP}}(56, 7, 39) = 6688465500717 / 505 < 7 \, M_{\mathrm{LP}}(55, 7, 39)$ (growth factor $\approx 4.12387 < 7$, falsifying any unconditional $\ge q^s$ law).

## 2. Residual-Punctured Root-Split Wall-Break: Excluding $[54, 10, 39]_7$, $[55, 11, 39]_7$, and $[56, 12, 39]_7$

Averaging $\mathrm{wt}(x - \alpha c) \ge d$ over $\alpha \in \mathbb{F}_7$ proves $7 \, \mathrm{wt}(x|_{[n]\setminus\mathrm{supp}(c)}) + 6 w \ge 7 d$ for every $x \notin \langle c \rangle_{\mathbb{F}_7}$ (`f7_linear_1d_coset_residual_law`). On a hypothetical linear $[54, 10, 39]_7$ code $C$, any codeword of weight $w = 43$ induces a linear $[11, 9, \ge 3]_7$ residual code $R$ of size $7^9 = 40353607$, which is impossible both by one-error-correcting sphere packing ($67 \cdot 7^9 = 2703691669 > 1977326743 = 7^{11}$) and by Delsarte LP ($M_{\mathrm{LP}}(11, 7, 3) = \frac{3}{5} \cdot 7^9$). Consequently, **$A_{43}(C) = 0$ in every linear $[54, 10, \ge 39]_7$ code**.

Once $A_{43}(C) = 0$ removes the sign constraint on $f(43)$ (`residual_punctured_delsarte_weak_duality`), splitting the consecutive root pair $(43 - x)(44 - x) \to (42 - x)(44 - x)$ yields the degree-7 Krawtchouk certificate (`residual_punctured_54_10_39_wall_break_certificate`):

$$[a_0, \dots, a_7] = [7733124, \; 4829909, \; 946414, \; 194019, \; 30604, \; 4340, \; 420, \; 30],$$

$$f(x) = \frac{117649}{24}(39 - x)(42 - x)(44 - x)(47 - x)(48 - x)(51 - x)(52 - x),$$

which takes $f(43) = +28235760 > 0$, satisfies $f(w) \le 0$ on every allowed weight $w \in \{39, \dots, 54\} \setminus \{43\}$, and achieves

$$\frac{f(0)}{a_0} = \frac{2795982132944}{10229} < 282475249 = 7^{10}$$

(`93,457,189,077` cross-multiplied integer margin). No linear **$[54, 10, 39]_7$** code exists ($d_7(54, 10) \le 38$), and hyperplane shortening immediately excludes linear **$[55, 11, 39]_7$** ($d_7(55, 11) \le 38$) and **$[56, 12, 39]_7$** ($d_7(56, 12) \le 38$) — breaking both the $(54, 7, 39)$ and $(55, 11, 39)$ two-point Delsarte walls.

## 3. Exact Tightness of the $[55, 10, 39]_7$ Residual Wall: Explicit Genus-2 $[16, 9, 6]_7$ Curve Code

At $n = 55$, every non-trivial one-dimensional residual $[55 - w, 9, \ge 39 - w + \lceil w/7 \rceil]_7$ ($w = 39, \dots, 45$) becomes **explicitly realisable over $\mathbb{F}_7$** ($w = 43$ shifts from impossible $[11, 9, 3]_7$ to shortened $\mathrm{PG}(2, 7)$ Hamming $[12, 9, 3]_7$). At the tightest boundary $w = 39 \implies [16, 9, \ge 6]_7$ — where rational and elliptic Goppa codes fall short because an elliptic curve over $\mathbb{F}_7$ has at most $7 + 1 + \lfloor 2\sqrt{7}\rfloor = 13$ rational points — evaluating $\{1, x, x^2, x^3, x^4, x^5, y, x y, x^2 y\}$ across all `16` $\mathbb{F}_7$-rational points (`14` affine points $(0, \pm 1)$ and $(x, \pm 3)$ for $x \in \mathbb{F}_7^*$, plus `2` points at infinity $\infty_\pm$) of the smooth genus-2 hyperelliptic curve

$$X : y^2 = x^6 + 1 \quad \text{over } \mathbb{F}_7$$

constructs an explicit linear **$[16, 9, 6]_7$** code ($A_6 = 432$) whose dual is **$[16, 7, 8]_7$** ($B_8^\perp = 612$). In `GF7DelsarteWallBreak.lean`, we prove both matrix orthogonality $H G^\top \equiv 0 \pmod 7$ with rank $7$ (`genus2_f7_code_orthogonality_and_rank_certificate`) and an **all-codeword algebraic minimum-distance theorem** (`genus2_f7_curve_minimum_distance_six`) via Bézout root-multiplicity summation (`bezout_f7_root_multiplicity_sum_bound`) and $\mathbb{F}_7[X] / (X^2 + 1) \cong \mathbb{F}_{49}$ derivative descent (`genus2Norm_nonzero_of_B_nonzero`) on the norm polynomial $N(X) = A(X)^2 - B(X)^2 (X^6 + 1)$ — zero $7^9$ brute-force search and literal `[]` axioms.

## 4. Three-Point $\mathrm{GL}_2(\mathbb{F}_7)$ Subspace and Shell–Gram Terwilliger Hierarchy vs $[55, 10, 39]_7$

Summing over all `48` non-zero pairs $(\alpha, \beta) \in \mathbb{F}_7^2 \setminus \{(0, 0)\}$ proves $42 \, \mathrm{wt}(\langle x, y \rangle) \ge 48 d$, forcing two-dimensional subspace support $d_2(C) \ge \lceil 8 d / 7 \rceil$ (`f7_linear_2d_subspace_ghw_law`: $d_2 \ge 45$ at $d = 39$, $d_2 \ge 8$ at $d = 7$). Combining $\mathrm{GL}_2(\mathbb{F}_7)$ eight-line subspace decompositions with three-point Shell–Gram Fourier blocks $G_{w, w'}^{(t)} = \sum K_t^{(n, 7)}(a + b + f) X_{a, b, e, f} \succeq 0$ exhibits a strict two-level hierarchy over two-point Delsarte LP:

- **Level-1 $\mathrm{GL}_2(\mathbb{F}_7)$ Subspace Wall-Break on $[9, 3, 7]_7$ (`gl2_f7_nine_three_seven_wall_break_certificate`):** Two-point Delsarte LP stops at $M_{\mathrm{LP}}(9, 7, 7) = 343 = 7^3$, whereas all `5` valid eight-line partitions satisfy $3 \, \mathrm{cnt}_8 \ge \mathrm{cnt}_9 \implies 3 A_8 \ge A_9$, lowering the bound to $|C| \le 217 < 7^3$.
- **Level-2 Shell–Gram Terwilliger Wall-Break on $[10, 4, 7]_7$ (`gl2_f7_shell_gram_ten_four_seven_wall_break_certificate`):** Both two-point Delsarte LP and Level-1 $\mathrm{GL}_2(\mathbb{F}_7)$ subspace double-counting admit feasible size-$2401$ solutions (`N_0 = 285, N_8 = 1995, N_12 = 570`), whereas three Shell–Gram diagonal inequalities ($G_{7,7}^{(2)}, G_{9,9}^{(1)}, G_{9,9}^{(2)} \ge 0$) lower the bound across all `17` eight-line types to $|C| \le 94268116537 / 49222447 \approx 1915.145 < 7^4$.
- **Exact Obstruction at $[55, 10, 39]_7$:** Because the $49\times$ two-step slack above $n_0 = 53$ leaves an $11.37\times$ cushion over $7^{10}$, all `48,569` $\mathrm{GL}_2(\mathbb{F}_7)$ two-dimensional subspace types ($d_2 \ge 45$) and all `4,555` $S_3$-canonical three-point Shell–Gram and unit-sphere intersection constraints remain feasible at $M = 7^{10}$. Narrowing $d_7(55, 10) \in \{34, \dots, 39\}$ below $39$ therefore requires higher-codimension ($\dim \ge 3$) projective Griesmer/Ward classification in $\mathrm{PG}(9, 7)$ or an explicit code construction.

## Reproducing Everything

```bash
cd studies/gf7-delsarte-wall-break-lean
./reproduce.sh
```
