/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# GF(7) [55, 10] Delsarte LP Sharpness Wall and Exact Primal-Dual Optimum

Public, proof-free definitions shared identically between `Challenge.lean` and
`GF7Delsarte/Defs.lean` (pure Lean 4 `Init`, zero external dependencies).
-/

namespace GF7Delsarte

/-- Finite sum `∑_{i = 0}^{m - 1} f i` over `Int`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

/-- Exact binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Alternating sign `(-1)^r` over `Int`. -/
def altSign : Nat → Int
  | 0 => 1
  | r + 1 => -altSign r

/-- Standard `q`-ary Krawtchouk polynomial
    `K_j^{(n, q)}(x) = ∑_{r = 0}^j (-1)^r (q - 1)^{j - r} C(x, r) C(n - x, j - r)`. -/
def krawtchouk (q n j x : Nat) : Int :=
  sumRange (j + 1) (fun r =>
    altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r)))

/-- Delsarte test polynomial `f(i) = ∑_{j = 0}^{deg} a_j K_j(i)`. -/
def delsartePoly (deg : Nat) (K : Nat → Nat → Int) (a : Nat → Int) (i : Nat) : Int :=
  sumRange (deg + 1) (fun j => a j * K j i)

/-- Krawtchouk moment `∑_{i = 0}^n B_i K_j(i)`. -/
def krawtchoukMoment (n : Nat) (K : Nat → Nat → Int) (B : Nat → Int) (j : Nat) : Int :=
  sumRange (n + 1) (fun i => B i * K j i)

/-- One-step Krawtchouk dual shortening lift from length `n` (degree `deg`) to length `n + 1`
    (degree `deg + 1`): `(liftDual n deg a)_k = (n + 1 - k) a_k + k a_{k - 1}` truncated at `deg`. -/
def liftDual (n deg : Nat) (a : Nat → Int) : Nat → Int
  | 0 => Int.ofNat (n + 1) * a 0
  | j + 1 =>
      (if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) +
      (if j ≤ deg then Int.ofNat (j + 1) * a j else 0)

/-- Primal feasibility in the degree-`deg` `q`-ary Delsarte linear program for length `n` and
    minimum distance `d`: `B_0 > 0`, `B_i ≥ 0` on `[0, n]`, `B_i = 0` on `[1, d - 1]`, and
    non-negative Krawtchouk moments for `1 ≤ j ≤ deg`. -/
def PrimalFeasible (q n deg d : Nat) (B : Nat → Int) : Prop :=
  0 < B 0 ∧
  (∀ i, i ≤ n → 0 ≤ B i) ∧
  (∀ i, 1 ≤ i → i < d → B i = 0) ∧
  (∀ j, 1 ≤ j → j ≤ deg → 0 ≤ krawtchoukMoment n (krawtchouk q n) B j)

/-- Dual feasibility in the degree-`deg` `q`-ary Delsarte linear program for length `n` and
    minimum distance `d`: `a_0 > 0`, `a_j ≥ 0` for `1 ≤ j ≤ deg`, and `f(i) ≤ 0` on `[d, n]`. -/
def DualFeasible (q n deg d : Nat) (a : Nat → Int) : Prop :=
  0 < a 0 ∧
  (∀ j, 1 ≤ j → j ≤ deg → 0 ≤ a j) ∧
  (∀ i, d ≤ i → i ≤ n → delsartePoly deg (krawtchouk q n) a i ≤ 0)

/-- Hamming distance on the first `n` coordinates of two words `x, y : Nat → Nat`. -/
def hammingDist : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, x, y => hammingDist n x y + if x n = y n then 0 else 1

/-- Count of words `y ∈ ys` at Hamming distance `i` from `x` on the first `n` coordinates. -/
def countPairs (n i : Nat) (x : Nat → Nat) : List (Nat → Nat) → Nat
  | [] => 0
  | y :: ys => (if hammingDist n x y = i then 1 else 0) + countPairs n i x ys

/-- Sum of `countPairs n i x C` over `x ∈ xs`. -/
def distCountNat (n i : Nat) (C : List (Nat → Nat)) : List (Nat → Nat) → Nat
  | [] => 0
  | x :: xs => countPairs n i x C + distCountNat n i C xs

/-- Unnormalised distance distribution `B_i(C) = |{(x, y) ∈ C × C : d_H(x, y) = i}|`. -/
def distCount (n : Nat) (C : List (Nat → Nat)) (i : Nat) : Int :=
  Int.ofNat (distCountNat n i C C)

/-- Every pair of distinct list entries in `C` has Hamming distance at least `d`. -/
def PairwiseDist (n d : Nat) : List (Nat → Nat) → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → d ≤ hammingDist n x y) ∧ PairwiseDist n d xs

/-- A finite `q`-ary code `C ⊆ {0, ..., q - 1}^n` of minimum Hamming distance at least `d`
    (no linearity assumed). -/
def IsCode (q n d : Nat) (C : List (Nat → Nat)) : Prop :=
  (∀ x, x ∈ C → ∀ t, t < n → x t < q) ∧
  PairwiseDist n d C

/-! ## Part I — Universal Krawtchouk Identities and Delsarte LP Theory -/

/-- Exact Krawtchouk boundary values and Pascal recurrences for all `q, n, j, x : Nat`. -/
theorem krawtchouk_zero_and_boundary (q n j x : Nat) :
    krawtchouk q n 0 x = 1 ∧
    krawtchouk q n j 0 = Int.ofNat ((q - 1) ^ j * choose n j) ∧
    krawtchouk q 0 (j + 1) 0 = 0 ∧
    (x ≤ n →
      krawtchouk q (n + 1) (j + 1) x =
        krawtchouk q n (j + 1) x + Int.ofNat (q - 1) * krawtchouk q n j x ∧
      krawtchouk q (n + 1) (j + 1) (x + 1) =
        krawtchouk q n (j + 1) x - krawtchouk q n j x) := by sorry

/-- Exact Krawtchouk shortening identity for all `1 ≤ q`, `x ≤ n + 1`, and `j : Nat`. -/
theorem krawtchouk_shortening_identity (q n j x : Nat) (hq : 1 ≤ q) (hx : x ≤ n + 1) :
    Int.ofNat (j + 1) * krawtchouk q (n + 1) (j + 1) x +
    Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x =
    Int.ofNat (q * (n + 1 - x)) * krawtchouk q n j x := by sorry

/-- Universal discrete Fubini identity for arbitrary kernel `K : Nat → Nat → Int`. -/
theorem delsarte_bilinear_fubini (n deg : Nat) (K : Nat → Nat → Int) (B a : Nat → Int) :
    sumRange (deg + 1) (fun j => a j * krawtchoukMoment n K B j) =
    sumRange (n + 1) (fun i => B i * delsartePoly deg K a i) := by sorry

/-- Universal Delsarte association-scheme weak duality over `Int`. -/
theorem delsarte_weak_duality (q n deg d : Nat) (B a : Nat → Int)
    (hB : PrimalFeasible q n deg d B) (ha : DualFeasible q n deg d a) :
    a 0 * sumRange (n + 1) B ≤ B 0 * delsartePoly deg (krawtchouk q n) a 0 := by sorry

/-- Universal Delsarte LP impossibility wall: any primal feasible `B` exceeding `B_0 * target`
    rules out every degree-`deg` dual polynomial proving `f(0) ≤ a_0 * target`. -/
theorem delsarte_lp_impossibility_wall (q n deg d : Nat) (B a : Nat → Int) (target : Int)
    (hB : PrimalFeasible q n deg d B) (hB_exceeds : B 0 * target < sumRange (n + 1) B)
    (ha : DualFeasible q n deg d a) :
    ¬ (delsartePoly deg (krawtchouk q n) a 0 ≤ a 0 * target) := by sorry

/-- Universal one-step Krawtchouk dual shortening lift multiplying the LP bound by `q`. -/
theorem delsarte_dual_shortening (q n deg d : Nat) (a : Nat → Int)
    (hq : 1 ≤ q) (ha : DualFeasible q n deg d a) :
    DualFeasible q (n + 1) (deg + 1) d (liftDual n deg a) ∧
    liftDual n deg a 0 = Int.ofNat (n + 1) * a 0 ∧
    delsartePoly (deg + 1) (krawtchouk q (n + 1)) (liftDual n deg a) 0 =
      Int.ofNat (q * (n + 1)) * delsartePoly deg (krawtchouk q n) a 0 := by sorry

/-! ## Part II — Integer Sum-of-Squares Code-to-LP Bridge (Any Finite `q`-ary Code) -/

/-- Unconditional Krawtchouk moment non-negativity for every finite word list over `{0, ..., q - 1}^n`
    (`q ≥ 1`), proved via an integer sum-of-squares factorisation without complex characters. -/
theorem code_krawtchouk_moment_nonneg (q n j : Nat) (hq : 1 ≤ q) (C : List (Nat → Nat))
    (hC : ∀ x, x ∈ C → ∀ t, t < n → x t < q) :
    0 ≤ krawtchoukMoment n (krawtchouk q n) (distCount n C) j := by sorry

/-- Every nonempty finite `q`-ary code (`q ≥ 1`, `d ≥ 1`) produces a primal-feasible Delsarte
    distance distribution with `B_0(C) = |C|` and `∑ B_i(C) = |C|^2`. -/
theorem code_is_primal_feasible (q n deg d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (C : List (Nat → Nat)) (hC : IsCode q n d C) (hne : 0 < C.length) :
    PrimalFeasible q n deg d (distCount n C) ∧
    distCount n C 0 = Int.ofNat C.length ∧
    sumRange (n + 1) (distCount n C) = Int.ofNat (C.length * C.length) := by sorry

/-- Unconditional Delsarte cardinality bound for every finite `q`-ary code `C` (linear or
    nonlinear, including empty codes) and every dual-feasible polynomial `a`. -/
theorem code_delsarte_bound (q n deg d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (C : List (Nat → Nat)) (a : Nat → Int)
    (hC : IsCode q n d C) (ha : DualFeasible q n deg d a) :
    a 0 * Int.ofNat C.length ≤ delsartePoly deg (krawtchouk q n) a 0 := by sorry

/-- Elementary one-coordinate shortening bound `D * |C| ≤ q * N` across finite `q`-ary codes. -/
theorem code_shortening_bound (q n d : Nat) (D N : Int)
    (hprev : ∀ C', IsCode q n d C' → D * Int.ofNat C'.length ≤ N) :
    ∀ C, IsCode q (n + 1) d C → D * Int.ofNat C.length ≤ Int.ofNat q * N := by sorry

/-! ## Part III — Exact `GF(7) [55, 10]` Primal-Dual Optima, Degree-55 Wall, and Exclusions -/

/-- Exact primal-dual LP optimum `M_LP(55, 7, 40) = 317755831120 / 1357 < 7^10` and
    unconditional nonexistence of any `7`-ary code of length `55`, distance `≥ 40`, and size `≥ 7^10`. -/
theorem gf7_55_40_exact_lp_optimum_and_exclusion :
    (∃ B, PrimalFeasible 7 55 55 40 B ∧ 1357 * sumRange 56 B = 317755831120 * B 0) ∧
    (∃ a, DualFeasible 7 55 7 40 a ∧ 1357 * delsartePoly 7 (krawtchouk 7 55) a 0 = 317755831120 * a 0) ∧
    (∀ deg, 7 ≤ deg → ∀ B, PrimalFeasible 7 55 deg 40 B → 1357 * sumRange 56 B ≤ 317755831120 * B 0) ∧
    (∀ deg, deg ≤ 55 → ∀ a, DualFeasible 7 55 deg 40 a →
      317755831120 * a 0 ≤ 1357 * delsartePoly deg (krawtchouk 7 55) a 0) ∧
    (∀ C, IsCode 7 55 40 C → 1357 * Int.ofNat C.length ≤ 317755831120 ∧ C.length < 7 ^ 10) ∧
    317755831120 + 65563081773 = 1357 * 7 ^ 10 := by sorry

/-- Exact primal-dual LP optimum `M_LP(55, 7, 39) = 889630678664 / 277 > 7^11 > 7^10` and
    unbreakable degree-`≤ 55` Delsarte LP impossibility wall at `(55, 7, 39)`. -/
theorem gf7_55_39_exact_lp_optimum_and_sharpness_wall :
    (∃ B, PrimalFeasible 7 55 55 39 B ∧ 277 * sumRange 56 B = 889630678664 * B 0) ∧
    (∃ a, DualFeasible 7 55 9 39 a ∧ 277 * delsartePoly 9 (krawtchouk 7 55) a 0 = 889630678664 * a 0) ∧
    (∀ deg, 9 ≤ deg → ∀ B, PrimalFeasible 7 55 deg 39 B → 277 * sumRange 56 B ≤ 889630678664 * B 0) ∧
    (∀ deg, deg ≤ 55 → ∀ a, DualFeasible 7 55 deg 39 a →
      889630678664 * a 0 ≤ 277 * delsartePoly deg (krawtchouk 7 55) a 0 ∧
      ¬ (delsartePoly deg (krawtchouk 7 55) a 0 ≤ a 0 * Int.ofNat (7 ^ 11)) ∧
      ¬ (delsartePoly deg (krawtchouk 7 55) a 0 ≤ a 0 * Int.ofNat (7 ^ 10))) ∧
    (∀ C, IsCode 7 55 39 C → 277 * Int.ofNat C.length ≤ 889630678664) ∧
    277 * 7 ^ 11 + 341911170853 = 889630678664 := by sorry

/-- Exact primal-dual LP optimum `M_LP(53, 7, 39) = 18155728136 / 277 < 7^10`, unconditional
    exclusions at `(53, 7, 39)` (`< 7^10`) and `(54, 7, 39)` (`< 7^11`), and `7^2 = 49×` scaling. -/
theorem gf7_53_39_exact_optimum_shortening_and_49x_scaling :
    (∃ B, PrimalFeasible 7 53 53 39 B ∧ 277 * sumRange 54 B = 18155728136 * B 0) ∧
    (∃ a, DualFeasible 7 53 7 39 a ∧ 277 * delsartePoly 7 (krawtchouk 7 53) a 0 = 18155728136 * a 0) ∧
    (∀ deg, 7 ≤ deg → ∀ B, PrimalFeasible 7 53 deg 39 B → 277 * sumRange 54 B ≤ 18155728136 * B 0) ∧
    (∀ deg, deg ≤ 53 → ∀ a, DualFeasible 7 53 deg 39 a →
      18155728136 * a 0 ≤ 277 * delsartePoly deg (krawtchouk 7 53) a 0) ∧
    (∀ C, IsCode 7 53 39 C → 277 * Int.ofNat C.length ≤ 18155728136 ∧ C.length < 7 ^ 10) ∧
    (∀ C, IsCode 7 54 39 C → 277 * Int.ofNat C.length ≤ 127090096952 ∧ C.length < 7 ^ 11) ∧
    18155728136 + 60089915837 = 277 * 7 ^ 10 ∧
    7 * 18155728136 = 127090096952 ∧
    49 * 18155728136 = 889630678664 := by sorry

/-- Unconditional code exclusions for the three companion `GF(7)` parameters
    (`(56, ≥ 41)` `< 7^10`, `(56, ≥ 40)` `< 7^11`, `(57, ≥ 41)` `< 7^11`) plus a concrete
    `7`-word repetition code witnessing non-vacuity of `IsCode 7 55 40` and `IsCode 7 55 39`. -/
theorem gf7_companion_exclusions_and_nonvacuity :
    (∀ C, IsCode 7 56 41 C → C.length < 7 ^ 10) ∧
    (∀ C, IsCode 7 56 40 C → C.length < 7 ^ 11) ∧
    (∀ C, IsCode 7 57 41 C → C.length < 7 ^ 11) ∧
    (∃ C, IsCode 7 55 40 C ∧ IsCode 7 55 39 C ∧ C.length = 7) := by sorry

end GF7Delsarte
