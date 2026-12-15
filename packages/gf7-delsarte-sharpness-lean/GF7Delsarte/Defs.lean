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

end GF7Delsarte
