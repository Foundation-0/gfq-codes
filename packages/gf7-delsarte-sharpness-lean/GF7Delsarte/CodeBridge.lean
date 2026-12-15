/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs
public import GF7Delsarte.IntArith
public import GF7Delsarte.Krawtchouk
public import GF7Delsarte.Delsarte

@[expose] public section

/-!
# Integer Sum-of-Squares Code-to-LP Bridge for Finite `q`-ary Codes

Proves unconditionally (for every finite `q`-ary code `C ⊆ {0, ..., q - 1}^n`, linear or
nonlinear, with zero complex numbers and zero external libraries):
1. `code_krawtchouk_moment_nonneg`: MacWilliams / Krawtchouk moment non-negativity via an
   explicit integer sum-of-squares factorisation `sosKrawtchouk q n j W = q^j * ∑_{x,y} w_x w_y K_j(d_H(x,y))`.
2. `code_is_primal_feasible`: Every nonempty finite `q`-ary code of distance `≥ d ≥ 1` induces a
   primal-feasible Delsarte distance distribution with `B_0 = |C|` and `∑ B_i = |C|^2`.
3. `code_delsarte_bound`: Every dual-feasible polynomial `a` yields `a_0 * |C| ≤ f(0)` for all `C`.
4. `code_shortening_bound`: Elementary one-coordinate pigeonhole shortening `D * |C| ≤ q * N`.

Zero external dependencies; literal `[]` axioms across every declaration.
-/

namespace GF7Delsarte

open IntArith

private theorem ite_of_true {p : Prop} [d : Decidable p] {α : Sort _} (a b : α) (hp : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

private theorem ite_of_false {p : Prop} [d : Decidable p] {α : Sort _} (a b : α) (hn : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact False.elim (hn hp)
  | isFalse _ => rfl

/-! ### Simplex Embedding and Dot-Product Identity -/

def phi (q a u : Nat) : Int :=
  if a = u then Int.ofNat q - 1 else -1

def krawStep (q a b : Nat) : Int :=
  if a = b then Int.ofNat (q - 1) else -1

private theorem phi_eq_delta_sub_one (q a u : Nat) :
    phi q a u = (if a = u then Int.ofNat q else 0) - 1 := by
  unfold phi
  cases Nat.decEq a u with
  | isTrue h => rw [ite_of_true _ _ h, ite_of_true _ _ h]
  | isFalse h =>
    rw [ite_of_false _ _ h, ite_of_false _ _ h, int_zero_sub]

private theorem sumRange_const_one (q : Nat) :
    sumRange q (fun _ => (1 : Int)) = Int.ofNat q := by
  induction q with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih]
    rfl

private theorem sumRange_const (q : Nat) (c : Int) :
    sumRange q (fun _ => c) = Int.ofNat q * c := by
  have h1 : sumRange q (fun _ => c) = sumRange q (fun _ => c * 1) :=
    sumRange_congr fun _ _ => (int_mul_one c).symm
  rw [h1, sumRange_mul_left, sumRange_const_one, int_mul_comm]

private theorem sumRange_delta (q a : Nat) (ha : a < q) (c : Int) :
    sumRange q (fun u => if a = u then c else 0) = c := by
  have h := sumRange_single (m := q) (k := a) (f := fun u => if a = u then c else 0) ha (by
    intro u _ hne
    exact ite_of_false _ _ (fun heq => hne heq.symm))
  rw [h, ite_of_true _ _ rfl]

private theorem phi_dot_identity (q a b : Nat) (hq : 1 ≤ q) (ha : a < q) (hb : b < q) :
    sumRange q (fun u => phi q a u * phi q b u) = Int.ofNat q * krawStep q a b := by
  have hexp :
      sumRange q (fun u => phi q a u * phi q b u) =
      sumRange q (fun u =>
        (if a = u then Int.ofNat q else 0) * (if b = u then Int.ofNat q else 0) +
        (-(if a = u then Int.ofNat q else 0) +
         (-(if b = u then Int.ofNat q else 0) + 1))) := by
    apply sumRange_congr
    intro u _
    rw [phi_eq_delta_sub_one, phi_eq_delta_sub_one]
    let da : Int := if a = u then Int.ofNat q else 0
    let db : Int := if b = u then Int.ofNat q else 0
    change (da - 1) * (db - 1) = da * db + (-da + (-db + 1))
    rw [int_sub_mul, int_mul_sub, int_mul_sub, int_one_mul, int_mul_one, int_mul_one]
    change da * db + -da + -(db + -1) = da * db + (-da + (-db + 1))
    rw [int_neg_add, int_neg_neg, int_add_assoc]
  rw [hexp, sumRange_add, sumRange_add, sumRange_add, sumRange_neg, sumRange_neg,
      sumRange_delta q a ha (Int.ofNat q), sumRange_delta q b hb (Int.ofNat q), sumRange_const_one]
  have hcancel : -(Int.ofNat q) + (-(Int.ofNat q) + Int.ofNat q) = -Int.ofNat q := by
    rw [int_add_comm (-(Int.ofNat q)) (Int.ofNat q), int_add_neg_self, int_add_zero]
  rw [hcancel]
  unfold krawStep
  cases Nat.decEq a b with
  | isTrue hab =>
    rw [ite_of_true _ _ hab, hab]
    have hsq :
        sumRange q (fun u => (if b = u then Int.ofNat q else 0) * (if b = u then Int.ofNat q else 0)) =
        Int.ofNat q * Int.ofNat q := by
      have hEq :
          sumRange q (fun u => (if b = u then Int.ofNat q else 0) * (if b = u then Int.ofNat q else 0)) =
          sumRange q (fun u => if b = u then Int.ofNat q * Int.ofNat q else 0) := by
        apply sumRange_congr
        intro u _
        cases Nat.decEq b u with
        | isTrue h => rw [ite_of_true _ _ h, ite_of_true _ _ h]
        | isFalse h => rw [ite_of_false _ _ h, ite_of_false _ _ h, int_zero_mul]
      rw [hEq, sumRange_delta q b hb]
    rw [hsq, int_ofNat_sub_of_le hq, int_mul_sub]
    change Int.ofNat q * Int.ofNat q + -Int.ofNat q = Int.ofNat q * Int.ofNat q - Int.ofNat q * 1
    rw [int_mul_one]
    rfl
  | isFalse hab =>
    rw [ite_of_false _ _ hab]
    have hzero :
        sumRange q (fun u => (if a = u then Int.ofNat q else 0) * (if b = u then Int.ofNat q else 0)) = 0 := by
      have hEq :
          sumRange q (fun u => (if a = u then Int.ofNat q else 0) * (if b = u then Int.ofNat q else 0)) =
          sumRange q (fun _ => (0 : Int)) := by
        apply sumRange_congr
        intro u _
        cases Nat.decEq a u with
        | isTrue hau =>
          have hbu : b ≠ u := fun hbu => hab (hau.trans hbu.symm)
          rw [ite_of_true _ _ hau, ite_of_false _ _ hbu, int_mul_zero]
        | isFalse hau =>
          rw [ite_of_false _ _ hau, int_zero_mul]
      rw [hEq, sumRange_zero_fn]
    rw [hzero, int_zero_add, int_mul_neg, int_mul_one]

/-! ### Hamming Distance Properties -/

theorem hammingDist_self (n : Nat) (x : Nat → Nat) : hammingDist n x x = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change hammingDist k x x + (if x k = x k then 0 else 1) = 0
    rw [ih, ite_of_true _ _ rfl]

theorem hammingDist_symm (n : Nat) (x y : Nat → Nat) :
    hammingDist n x y = hammingDist n y x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change hammingDist k x y + (if x k = y k then 0 else 1) =
      hammingDist k y x + (if y k = x k then 0 else 1)
    rw [ih]
    cases Nat.decEq (x k) (y k) with
    | isTrue h => rw [ite_of_true _ _ h, ite_of_true _ _ h.symm]
    | isFalse h => rw [ite_of_false _ _ h, ite_of_false _ _ (fun hy => h hy.symm)]

theorem hammingDist_le (n : Nat) (x y : Nat → Nat) : hammingDist n x y ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change hammingDist k x y + (if x k = y k then 0 else 1) ≤ k + 1
    cases Nat.decEq (x k) (y k) with
    | isTrue h =>
      rw [ite_of_true _ _ h, Nat.add_zero]
      exact Nat.le_succ_of_le ih
    | isFalse h =>
      rw [ite_of_false _ _ h]
      exact Nat.succ_le_succ ih

private theorem krawtchouk_hammingDist_step (q n j : Nat) (x y : Nat → Nat) :
    krawtchouk q (n + 1) (j + 1) (hammingDist (n + 1) x y) =
      krawtchouk q n (j + 1) (hammingDist n x y) +
      krawStep q (x n) (y n) * krawtchouk q n j (hammingDist n x y) := by
  have hle : hammingDist n x y ≤ n := hammingDist_le n x y
  change krawtchouk q (n + 1) (j + 1) (hammingDist n x y + if x n = y n then 0 else 1) =
    krawtchouk q n (j + 1) (hammingDist n x y) +
    (if x n = y n then Int.ofNat (q - 1) else -1) * krawtchouk q n j (hammingDist n x y)
  cases Nat.decEq (x n) (y n) with
  | isTrue h =>
    rw [ite_of_true _ _ h, ite_of_true _ _ h, Nat.add_zero]
    exact krawtchouk_pascal_same q n j (hammingDist n x y) hle
  | isFalse h =>
    rw [ite_of_false _ _ h, ite_of_false _ _ h, int_neg_mul, int_one_mul]
    exact krawtchouk_pascal_shift q n j (hammingDist n x y) hle

/-! ### Recursive Integer Sum-of-Squares Krawtchouk Form -/

def sumWeights : List (Int × (Nat → Nat)) → Int
  | [] => 0
  | (w, _) :: ws => w + sumWeights ws

def innerSumKraw (q n j : Nat) (w : Int) (x : Nat → Nat) : List (Int × (Nat → Nat)) → Int
  | [] => 0
  | (v, y) :: ys => w * v * krawtchouk q n j (hammingDist n x y) + innerSumKraw q n j w x ys

def doubleSumKraw (q n j : Nat) (W : List (Int × (Nat → Nat))) : List (Int × (Nat → Nat)) → Int
  | [] => 0
  | (w, x) :: xs => innerSumKraw q n j w x W + doubleSumKraw q n j W xs

def sosKrawtchouk (q : Nat) : Nat → Nat → List (Int × (Nat → Nat)) → Int
  | _, 0, W => sumWeights W * sumWeights W
  | 0, _ + 1, _ => 0
  | n + 1, j + 1, W =>
      sosKrawtchouk q n (j + 1) W +
      sumRange q (fun u =>
        sosKrawtchouk q n j (W.map (fun p => (p.1 * phi q (p.2 n) u, p.2))))

private theorem sosKrawtchouk_nonneg (q : Nat) :
    ∀ (n j : Nat) (W : List (Int × (Nat → Nat))), 0 ≤ sosKrawtchouk q n j W := by
  intro n
  induction n with
  | zero =>
    intro j W
    cases j with
    | zero => exact int_sq_nonneg (sumWeights W)
    | succ j' => exact int_le_refl 0
  | succ n' ih =>
    intro j W
    cases j with
    | zero => exact int_sq_nonneg (sumWeights W)
    | succ j' =>
      unfold sosKrawtchouk
      have h1 := ih (j' + 1) W
      have h2 : 0 ≤ sumRange q (fun u =>
          sosKrawtchouk q n' j' (W.map (fun p => (p.1 * phi q (p.2 n') u, p.2)))) :=
        sumRange_nonneg fun u _ => ih j' _
      have hsum := int_add_le_add h1 h2
      rw [int_add_zero] at hsum
      exact hsum

private theorem innerSumKraw_zero (q n : Nat) (w : Int) (x : Nat → Nat)
    (ys : List (Int × (Nat → Nat))) :
    innerSumKraw q n 0 w x ys = w * sumWeights ys := by
  induction ys with
  | nil => exact (int_mul_zero w).symm
  | cons p ps ih =>
    unfold innerSumKraw sumWeights
    rw [krawtchouk_zero_right, int_mul_one, ih, int_mul_add]

private theorem doubleSumKraw_zero (q n : Nat) (W xs : List (Int × (Nat → Nat))) :
    doubleSumKraw q n 0 W xs = sumWeights xs * sumWeights W := by
  induction xs with
  | nil => exact (int_zero_mul (sumWeights W)).symm
  | cons p ps ih =>
    change innerSumKraw q n 0 p.1 p.2 W + doubleSumKraw q n 0 W ps = (p.1 + sumWeights ps) * sumWeights W
    rw [innerSumKraw_zero, ih, int_add_mul]

private theorem innerSumKraw_n0_succ (q j : Nat) (w : Int) (x : Nat → Nat)
    (ys : List (Int × (Nat → Nat))) :
    innerSumKraw q 0 (j + 1) w x ys = 0 := by
  induction ys with
  | nil => rfl
  | cons p ps ih =>
    unfold innerSumKraw
    change w * p.1 * krawtchouk q 0 (j + 1) 0 + innerSumKraw q 0 (j + 1) w x ps = 0
    rw [krawtchouk_n_zero_succ, int_mul_zero, ih, int_add_zero]

private theorem doubleSumKraw_n0_succ (q j : Nat) (W xs : List (Int × (Nat → Nat))) :
    doubleSumKraw q 0 (j + 1) W xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold doubleSumKraw
    rw [innerSumKraw_n0_succ, ih, int_add_zero]

private theorem innerSumKraw_step (q n j : Nat) (hq : 1 ≤ q) (w : Int) (x : Nat → Nat)
    (hx : x n < q) (ys : List (Int × (Nat → Nat)))
    (hys : ∀ p, p ∈ ys → p.2 n < q) :
    Int.ofNat q * innerSumKraw q (n + 1) (j + 1) w x ys =
      Int.ofNat q * innerSumKraw q n (j + 1) w x ys +
      sumRange q (fun u =>
        innerSumKraw q n j (w * phi q (x n) u) x (ys.map (fun p => (p.1 * phi q (p.2 n) u, p.2)))) := by
  induction ys with
  | nil =>
    change Int.ofNat q * 0 = Int.ofNat q * 0 + sumRange q (fun _ => (0 : Int))
    rw [int_mul_zero, sumRange_zero_fn, int_add_zero]
  | cons p ps ih =>
    have hp : p.2 n < q := hys p (List.Mem.head ps)
    have hps : ∀ r, r ∈ ps → r.2 n < q := fun r hr => hys r (List.Mem.tail p hr)
    change Int.ofNat q * (w * p.1 * krawtchouk q (n + 1) (j + 1) (hammingDist (n + 1) x p.2) +
        innerSumKraw q (n + 1) (j + 1) w x ps) =
      Int.ofNat q * (w * p.1 * krawtchouk q n (j + 1) (hammingDist n x p.2) +
        innerSumKraw q n (j + 1) w x ps) +
      sumRange q (fun u =>
        (w * phi q (x n) u) * (p.1 * phi q (p.2 n) u) * krawtchouk q n j (hammingDist n x p.2) +
        innerSumKraw q n j (w * phi q (x n) u) x (ps.map (fun p => (p.1 * phi q (p.2 n) u, p.2))))
    rw [int_mul_add, int_mul_add, sumRange_add, ih hps, int_add4_swap]
    apply congrArg (fun t => t + _)
    rw [krawtchouk_hammingDist_step, int_mul_add, int_mul_add]
    apply congrArg (fun t => Int.ofNat q * (w * p.1 * krawtchouk q n (j + 1) (hammingDist n x p.2)) + t)
    have hterm :
        sumRange q (fun u => (w * phi q (x n) u) * (p.1 * phi q (p.2 n) u) * krawtchouk q n j (hammingDist n x p.2)) =
        (w * p.1 * krawtchouk q n j (hammingDist n x p.2)) * sumRange q (fun u => phi q (x n) u * phi q (p.2 n) u) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro u _
      have hre : (w * phi q (x n) u) * (p.1 * phi q (p.2 n) u) = (w * p.1) * (phi q (x n) u * phi q (p.2 n) u) := by
        rw [int_mul_assoc w, int_mul_left_comm (phi q (x n) u) p.1, ← int_mul_assoc w p.1]
      rw [hre, int_mul_assoc (w * p.1), int_mul_comm (phi q (x n) u * phi q (p.2 n) u) (krawtchouk q n j (hammingDist n x p.2)),
          ← int_mul_assoc (w * p.1)]
    rw [hterm, phi_dot_identity q (x n) (p.2 n) hq hx hp]
    rw [int_mul_comm (w * p.1 * krawtchouk q n j (hammingDist n x p.2)),
        ← int_mul_assoc (Int.ofNat q), int_mul_assoc (Int.ofNat q) (krawStep q (x n) (p.2 n)),
        int_mul_left_comm (krawStep q (x n) (p.2 n)) (w * p.1), int_mul_assoc (Int.ofNat q) (w * p.1)]

private theorem doubleSumKraw_step (q n j : Nat) (hq : 1 ≤ q)
    (W xs : List (Int × (Nat → Nat)))
    (hW : ∀ p, p ∈ W → p.2 n < q) (hxs : ∀ p, p ∈ xs → p.2 n < q) :
    Int.ofNat q * doubleSumKraw q (n + 1) (j + 1) W xs =
      Int.ofNat q * doubleSumKraw q n (j + 1) W xs +
      sumRange q (fun u =>
        doubleSumKraw q n j
          (W.map (fun p => (p.1 * phi q (p.2 n) u, p.2)))
          (xs.map (fun p => (p.1 * phi q (p.2 n) u, p.2)))) := by
  induction xs with
  | nil =>
    change Int.ofNat q * 0 = Int.ofNat q * 0 + sumRange q (fun _ => (0 : Int))
    rw [int_mul_zero, sumRange_zero_fn, int_add_zero]
  | cons p ps ih =>
    have hp : p.2 n < q := hxs p (List.Mem.head ps)
    have hps : ∀ r, r ∈ ps → r.2 n < q := fun r hr => hxs r (List.Mem.tail p hr)
    change Int.ofNat q * (innerSumKraw q (n + 1) (j + 1) p.1 p.2 W + doubleSumKraw q (n + 1) (j + 1) W ps) =
      Int.ofNat q * (innerSumKraw q n (j + 1) p.1 p.2 W + doubleSumKraw q n (j + 1) W ps) +
      sumRange q (fun u =>
        innerSumKraw q n j (p.1 * phi q (p.2 n) u) p.2 (W.map (fun p => (p.1 * phi q (p.2 n) u, p.2))) +
        doubleSumKraw q n j (W.map (fun p => (p.1 * phi q (p.2 n) u, p.2))) (ps.map (fun p => (p.1 * phi q (p.2 n) u, p.2))))
    rw [int_mul_add, int_mul_add, sumRange_add, innerSumKraw_step q n j hq p.1 p.2 hp W hW,
        ih hps, int_add4_swap]

private theorem mem_map_second {α β : Type} {f : α → β} {p : β} {xs : List α}
    (h : p ∈ xs.map f) : ∃ a, a ∈ xs ∧ f a = p := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    cases h with
    | head => exact ⟨a, List.Mem.head as, rfl⟩
    | tail _ h' =>
      obtain ⟨b, hb, hfb⟩ := ih h'
      exact ⟨b, List.Mem.tail a hb, hfb⟩

private theorem sosKrawtchouk_eq (q : Nat) (hq : 1 ≤ q) :
    ∀ (n j : Nat) (W : List (Int × (Nat → Nat))),
      (∀ p, p ∈ W → ∀ t, t < n → p.2 t < q) →
      sosKrawtchouk q n j W = Int.ofNat (q ^ j) * doubleSumKraw q n j W W := by
  intro n
  induction n with
  | zero =>
    intro j W _
    cases j with
    | zero =>
      unfold sosKrawtchouk
      rw [doubleSumKraw_zero]
      change sumWeights W * sumWeights W = 1 * (sumWeights W * sumWeights W)
      rw [int_one_mul]
    | succ j' =>
      unfold sosKrawtchouk
      rw [doubleSumKraw_n0_succ, int_mul_zero]
  | succ n' ih =>
    intro j W hW
    cases j with
    | zero =>
      unfold sosKrawtchouk
      rw [doubleSumKraw_zero]
      change sumWeights W * sumWeights W = 1 * (sumWeights W * sumWeights W)
      rw [int_one_mul]
    | succ j' =>
      have hWn : ∀ p, p ∈ W → ∀ t, t < n' → p.2 t < q :=
        fun p hp t ht => hW p hp t (Nat.lt_succ_of_lt ht)
      have hWtop : ∀ p, p ∈ W → p.2 n' < q :=
        fun p hp => hW p hp n' (Nat.lt_succ_self n')
      unfold sosKrawtchouk
      rw [ih (j' + 1) W hWn]
      have htail :
          sumRange q (fun u => sosKrawtchouk q n' j' (W.map (fun p => (p.1 * phi q (p.2 n') u, p.2)))) =
          Int.ofNat (q ^ j') * sumRange q (fun u =>
            doubleSumKraw q n' j'
              (W.map (fun p => (p.1 * phi q (p.2 n') u, p.2)))
              (W.map (fun p => (p.1 * phi q (p.2 n') u, p.2)))) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro u _
        apply ih j'
        intro p hp t ht
        obtain ⟨a, ha, rfl⟩ := mem_map_second hp
        exact hWn a ha t ht
      rw [htail]
      change Int.ofNat (q ^ j' * q) * doubleSumKraw q n' (j' + 1) W W + _ =
        Int.ofNat (q ^ j' * q) * doubleSumKraw q (n' + 1) (j' + 1) W W
      rw [int_ofNat_mul, int_mul_assoc, int_mul_assoc, ← int_mul_add,
          ← doubleSumKraw_step q n' j' hq W W hWtop hWtop]

/-! ### Equivalence of Double Sum and `krawtchoukMoment` -/

private theorem innerSumKraw_ones_eq (q n j : Nat) (x : Nat → Nat) (C : List (Nat → Nat)) :
    innerSumKraw q n j 1 x (C.map (fun y => ((1 : Int), y))) =
      sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x C) * krawtchouk q n j i) := by
  induction C with
  | nil =>
    unfold List.map innerSumKraw
    have h0 :
        sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x []) * krawtchouk q n j i) =
        sumRange (n + 1) (fun _ => (0 : Int)) := by
      apply sumRange_congr
      intro i _
      change (0 : Int) * krawtchouk q n j i = 0
      exact int_zero_mul _
    rw [h0, sumRange_zero_fn]
  | cons y ys ih =>
    change 1 * 1 * krawtchouk q n j (hammingDist n x y) +
      innerSumKraw q n j 1 x (ys.map (fun y => ((1 : Int), y))) = _
    rw [int_one_mul, int_one_mul, ih]
    have hsingle :
        krawtchouk q n j (hammingDist n x y) =
        sumRange (n + 1) (fun i => Int.ofNat (if hammingDist n x y = i then 1 else 0) * krawtchouk q n j i) := by
      have h := sumRange_single (m := n + 1) (k := hammingDist n x y)
        (f := fun i => Int.ofNat (if hammingDist n x y = i then 1 else 0) * krawtchouk q n j i)
        (Nat.lt_succ_of_le (hammingDist_le n x y)) (by
          intro i _ hne
          rw [ite_of_false _ _ (fun heq => hne heq.symm)]
          change (0 : Int) * _ = 0
          exact int_zero_mul _)
      rw [h, ite_of_true _ _ rfl]
      change krawtchouk q n j (hammingDist n x y) = 1 * krawtchouk q n j (hammingDist n x y)
      exact (int_one_mul _).symm
    rw [hsingle, ← sumRange_add]
    apply sumRange_congr
    intro i _
    change Int.ofNat (if hammingDist n x y = i then 1 else 0) * krawtchouk q n j i +
        Int.ofNat (countPairs n i x ys) * krawtchouk q n j i =
      Int.ofNat ((if hammingDist n x y = i then 1 else 0) + countPairs n i x ys) * krawtchouk q n j i
    rw [int_ofNat_add, int_add_mul]

private theorem doubleSumKraw_ones_eq (q n j : Nat) (C xs : List (Nat → Nat)) :
    doubleSumKraw q n j (C.map (fun y => ((1 : Int), y))) (xs.map (fun x => ((1 : Int), x))) =
      sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C xs) * krawtchouk q n j i) := by
  induction xs with
  | nil =>
    change (0 : Int) = _
    have h0 :
        sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C []) * krawtchouk q n j i) =
        sumRange (n + 1) (fun _ => (0 : Int)) := by
      apply sumRange_congr
      intro i _
      change (0 : Int) * krawtchouk q n j i = 0
      exact int_zero_mul _
    rw [h0, sumRange_zero_fn]
  | cons x xs' ih =>
    change innerSumKraw q n j 1 x (C.map (fun y => ((1 : Int), y))) +
        doubleSumKraw q n j (C.map (fun y => ((1 : Int), y))) (xs'.map (fun x => ((1 : Int), x))) = _
    rw [innerSumKraw_ones_eq, ih, ← sumRange_add]
    apply sumRange_congr
    intro i _
    change Int.ofNat (countPairs n i x C) * krawtchouk q n j i +
        Int.ofNat (distCountNat n i C xs') * krawtchouk q n j i =
      Int.ofNat (countPairs n i x C + distCountNat n i C xs') * krawtchouk q n j i
    rw [int_ofNat_add, int_add_mul]

theorem code_krawtchouk_moment_nonneg (q n j : Nat) (hq : 1 ≤ q) (C : List (Nat → Nat))
    (hC : ∀ x, x ∈ C → ∀ t, t < n → x t < q) :
    0 ≤ krawtchoukMoment n (krawtchouk q n) (distCount n C) j := by
  let W := C.map (fun x => ((1 : Int), x))
  have hW : ∀ p, p ∈ W → ∀ t, t < n → p.2 t < q := by
    intro p hp t ht
    obtain ⟨x, hx, rfl⟩ := mem_map_second hp
    exact hC x hx t ht
  have hsos_nn : 0 ≤ sosKrawtchouk q n j W := sosKrawtchouk_nonneg q n j W
  rw [sosKrawtchouk_eq q hq n j W hW] at hsos_nn
  have hmom : doubleSumKraw q n j W W = krawtchoukMoment n (krawtchouk q n) (distCount n C) j :=
    doubleSumKraw_ones_eq q n j C C
  rw [hmom] at hsos_nn
  have hqpos : 0 < Int.ofNat (q ^ j) := int_ofNat_lt (nat_pow_pos hq j)
  have h0 : Int.ofNat (q ^ j) * 0 ≤ Int.ofNat (q ^ j) * krawtchoukMoment n (krawtchouk q n) (distCount n C) j := by
    rw [int_mul_zero]
    exact hsos_nn
  exact int_le_of_mul_pos_left hqpos h0

/-! ### Code Distance Distribution Identities and Bounds -/

private theorem countPairs_zero_of_all_ne (n i : Nat) (x : Nat → Nat) (ys : List (Nat → Nat))
    (hne : ∀ y, y ∈ ys → hammingDist n x y ≠ i) :
    countPairs n i x ys = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    change (if hammingDist n x y = i then 1 else 0) + countPairs n i x ys' = 0
    rw [ite_of_false _ _ (hne y (List.Mem.head ys')), Nat.zero_add,
        ih (fun z hz => hne z (List.Mem.tail y hz))]

private theorem distCountNat_cons_right (n i : Nat) (x : Nat → Nat) (ys xs : List (Nat → Nat))
    (hne : ∀ z, z ∈ xs → hammingDist n z x ≠ i) :
    distCountNat n i (x :: ys) xs = distCountNat n i ys xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    change ((if hammingDist n z x = i then 1 else 0) + countPairs n i z ys) + distCountNat n i (x :: ys) zs =
      countPairs n i z ys + distCountNat n i ys zs
    rw [ite_of_false _ _ (hne z (List.Mem.head zs)), Nat.zero_add,
        ih (fun w hw => hne w (List.Mem.tail z hw))]

private theorem distCountNat_zero_eq_length (n d : Nat) (hd : 1 ≤ d) :
    ∀ C : List (Nat → Nat), PairwiseDist n d C → distCountNat n 0 C C = C.length := by
  intro C
  induction C with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hP
    obtain ⟨hhead, htail⟩ := hP
    change ((if hammingDist n x x = 0 then 1 else 0) + countPairs n 0 x xs) + distCountNat n 0 (x :: xs) xs =
      xs.length + 1
    rw [hammingDist_self, ite_of_true _ _ rfl]
    have h1 : countPairs n 0 x xs = 0 :=
      countPairs_zero_of_all_ne n 0 x xs (fun y hy heq => by
        have hle := hhead y hy
        rw [heq] at hle
        exact Nat.not_lt.mpr hle hd)
    have h2 : distCountNat n 0 (x :: xs) xs = distCountNat n 0 xs xs :=
      distCountNat_cons_right n 0 x xs xs (fun z hz heq => by
        have hle := hhead z hz
        rw [hammingDist_symm n x z, heq] at hle
        exact Nat.not_lt.mpr hle hd)
    rw [h1, Nat.add_zero, h2, ih htail, Nat.add_comm]

private theorem distCountNat_gap_zero (n d i : Nat) (hi1 : 1 ≤ i) (hid : i < d) :
    ∀ C : List (Nat → Nat), PairwiseDist n d C → distCountNat n i C C = 0 := by
  intro C
  induction C with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hP
    obtain ⟨hhead, htail⟩ := hP
    change ((if hammingDist n x x = i then 1 else 0) + countPairs n i x xs) + distCountNat n i (x :: xs) xs = 0
    have hxx : hammingDist n x x ≠ i := by
      rw [hammingDist_self]
      intro h0
      rw [← h0] at hi1
      exact Nat.not_lt.mpr (Nat.zero_le 0) hi1
    rw [ite_of_false _ _ hxx, Nat.zero_add]
    have h1 : countPairs n i x xs = 0 :=
      countPairs_zero_of_all_ne n i x xs (fun y hy heq => by
        have hle := hhead y hy
        rw [heq] at hle
        exact Nat.not_lt.mpr hle hid)
    have h2 : distCountNat n i (x :: xs) xs = distCountNat n i xs xs :=
      distCountNat_cons_right n i x xs xs (fun z hz heq => by
        have hle := hhead z hz
        rw [hammingDist_symm n x z, heq] at hle
        exact Nat.not_lt.mpr hle hid)
    rw [h1, Nat.zero_add, h2, ih htail]

private theorem sumRange_countPairs (n : Nat) (x : Nat → Nat) (ys : List (Nat → Nat)) :
    sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x ys)) = Int.ofNat ys.length := by
  induction ys with
  | nil =>
    have h0 : sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x [])) = sumRange (n + 1) (fun _ => (0 : Int)) :=
      sumRange_congr fun _ _ => rfl
    rw [h0, sumRange_zero_fn]
    rfl
  | cons y ys' ih =>
    have hsplit :
        sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x (y :: ys'))) =
        sumRange (n + 1) (fun i => Int.ofNat (if hammingDist n x y = i then 1 else 0)) +
        sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x ys')) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      change Int.ofNat ((if hammingDist n x y = i then 1 else 0) + countPairs n i x ys') = _
      rw [int_ofNat_add]
    have hsingle :
        sumRange (n + 1) (fun i => Int.ofNat (if hammingDist n x y = i then 1 else 0)) = 1 := by
      have h := sumRange_single (m := n + 1) (k := hammingDist n x y)
        (f := fun i => Int.ofNat (if hammingDist n x y = i then 1 else 0))
        (Nat.lt_succ_of_le (hammingDist_le n x y)) (by
          intro i _ hne
          rw [ite_of_false _ _ (fun heq => hne heq.symm)]
          rfl)
      rw [h, ite_of_true _ _ rfl]
      rfl
    rw [hsplit, hsingle, ih, int_add_comm]
    rfl

private theorem sumRange_distCountNat (n : Nat) (C xs : List (Nat → Nat)) :
    sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C xs)) = Int.ofNat (xs.length * C.length) := by
  induction xs with
  | nil =>
    have h0 : sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C [])) = sumRange (n + 1) (fun _ => (0 : Int)) :=
      sumRange_congr fun _ _ => rfl
    rw [h0, sumRange_zero_fn]
    change (0 : Int) = Int.ofNat (0 * C.length)
    rw [Nat.zero_mul]
    rfl
  | cons x xs' ih =>
    have hsplit :
        sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C (x :: xs'))) =
        sumRange (n + 1) (fun i => Int.ofNat (countPairs n i x C)) +
        sumRange (n + 1) (fun i => Int.ofNat (distCountNat n i C xs')) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      change Int.ofNat (countPairs n i x C + distCountNat n i C xs') = _
      rw [int_ofNat_add]
    rw [hsplit, sumRange_countPairs, ih, ← int_ofNat_add]
    apply congrArg Int.ofNat
    change C.length + xs'.length * C.length = (xs'.length + 1) * C.length
    rw [nat_add_mul, Nat.one_mul, Nat.add_comm]

theorem code_is_primal_feasible (q n deg d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (C : List (Nat → Nat)) (hC : IsCode q n d C) (hne : 0 < C.length) :
    PrimalFeasible q n deg d (distCount n C) ∧
    distCount n C 0 = Int.ofNat C.length ∧
    sumRange (n + 1) (distCount n C) = Int.ofNat (C.length * C.length) := by
  obtain ⟨hAlpha, hPair⟩ := hC
  have hB0 : distCount n C 0 = Int.ofNat C.length := by
    unfold distCount
    rw [distCountNat_zero_eq_length n d hd C hPair]
  have hSum : sumRange (n + 1) (distCount n C) = Int.ofNat (C.length * C.length) :=
    sumRange_distCountNat n C C
  have hPF : PrimalFeasible q n deg d (distCount n C) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hB0]
      exact int_ofNat_lt hne
    · intro i _
      exact int_ofNat_nonneg _
    · intro i hi1 hid
      unfold distCount
      rw [distCountNat_gap_zero n d i hi1 hid C hPair]
      rfl
    · intro j _ _
      exact code_krawtchouk_moment_nonneg q n j hq C hAlpha
  exact ⟨hPF, hB0, hSum⟩

private theorem delsartePoly_zero_nonneg (q n deg d : Nat) (a : Nat → Int)
    (ha : DualFeasible q n deg d a) :
    0 ≤ delsartePoly deg (krawtchouk q n) a 0 := by
  unfold delsartePoly
  rw [sumRange_succ_head deg, krawtchouk_zero_right, int_mul_one]
  have h1 : 0 ≤ a 0 := int_le_of_lt ha.1
  have h2 : 0 ≤ sumRange deg (fun j => a (j + 1) * krawtchouk q n (j + 1) 0) := by
    apply sumRange_nonneg
    intro j hj
    rw [krawtchouk_x_zero]
    exact int_mul_nonneg (ha.2.1 (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj) (int_ofNat_nonneg _)
  have hsum := int_add_le_add h1 h2
  rw [int_add_zero] at hsum
  exact hsum

theorem code_delsarte_bound (q n deg d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (C : List (Nat → Nat)) (a : Nat → Int)
    (hC : IsCode q n d C) (ha : DualFeasible q n deg d a) :
    a 0 * Int.ofNat C.length ≤ delsartePoly deg (krawtchouk q n) a 0 := by
  cases C with
  | nil =>
    change a 0 * 0 ≤ delsartePoly deg (krawtchouk q n) a 0
    rw [int_mul_zero]
    exact delsartePoly_zero_nonneg q n deg d a ha
  | cons x xs =>
    have hne : 0 < (x :: xs).length := Nat.zero_lt_succ xs.length
    obtain ⟨hPF, hB0, hSum⟩ := code_is_primal_feasible q n deg d hq hd (x :: xs) hC hne
    have hweak := delsarte_weak_duality q n deg d (distCount n (x :: xs)) a hPF ha
    rw [hB0, hSum, int_ofNat_mul, int_mul_left_comm] at hweak
    exact int_le_of_mul_pos_left (int_ofNat_lt hne) hweak

/-! ### Elementary One-Coordinate Pigeonhole Shortening Bound -/

def sliceAt (n s : Nat) : List (Nat → Nat) → List (Nat → Nat)
  | [] => []
  | x :: xs => if x n = s then x :: sliceAt n s xs else sliceAt n s xs

private theorem mem_sliceAt {n s : Nat} {x : Nat → Nat} {C : List (Nat → Nat)}
    (h : x ∈ sliceAt n s C) : x ∈ C ∧ x n = s := by
  induction C with
  | nil => cases h
  | cons y ys ih =>
    change x ∈ (if y n = s then y :: sliceAt n s ys else sliceAt n s ys) at h
    cases Nat.decEq (y n) s with
    | isTrue hy =>
      rw [ite_of_true _ _ hy] at h
      cases h with
      | head => exact ⟨List.Mem.head ys, hy⟩
      | tail _ h' =>
        obtain ⟨hm, heq⟩ := ih h'
        exact ⟨List.Mem.tail y hm, heq⟩
    | isFalse hy =>
      rw [ite_of_false _ _ hy] at h
      obtain ⟨hm, heq⟩ := ih h
      exact ⟨List.Mem.tail y hm, heq⟩

private theorem pairwiseDist_sliceAt (n d s : Nat) :
    ∀ C : List (Nat → Nat), PairwiseDist (n + 1) d C → PairwiseDist n d (sliceAt n s C) := by
  intro C
  induction C with
  | nil => intro _; exact True.intro
  | cons x xs ih =>
    intro hP
    obtain ⟨hhead, htail⟩ := hP
    change PairwiseDist n d (if x n = s then x :: sliceAt n s xs else sliceAt n s xs)
    cases Nat.decEq (x n) s with
    | isTrue hx =>
      rw [ite_of_true _ _ hx]
      refine ⟨?_, ih htail⟩
      intro y hy
      obtain ⟨hy_in, hy_eq⟩ := mem_sliceAt hy
      have hdist := hhead y hy_in
      change d ≤ hammingDist n x y + (if x n = y n then 0 else 1) at hdist
      have hxy : x n = y n := hx.trans hy_eq.symm
      rw [ite_of_true _ _ hxy, Nat.add_zero] at hdist
      exact hdist
    | isFalse hx =>
      rw [ite_of_false _ _ hx]
      exact ih htail

private theorem isCode_sliceAt (q n d s : Nat) (C : List (Nat → Nat)) (hC : IsCode q (n + 1) d C) :
    IsCode q n d (sliceAt n s C) := by
  obtain ⟨hAlpha, hPair⟩ := hC
  refine ⟨?_, pairwiseDist_sliceAt n d s C hPair⟩
  intro x hx t ht
  exact hAlpha x (mem_sliceAt hx).1 t (Nat.lt_succ_of_lt ht)

private theorem sumRange_sliceAt_length (q n : Nat) :
    ∀ C : List (Nat → Nat), (∀ x, x ∈ C → x n < q) →
      sumRange q (fun s => Int.ofNat (sliceAt n s C).length) = Int.ofNat C.length := by
  intro C
  induction C with
  | nil =>
    intro _
    have h0 : sumRange q (fun s => Int.ofNat (sliceAt n s []).length) = sumRange q (fun _ => (0 : Int)) :=
      sumRange_congr fun _ _ => rfl
    rw [h0, sumRange_zero_fn]
    rfl
  | cons x xs ih =>
    intro hlt
    have hx : x n < q := hlt x (List.Mem.head xs)
    have hxs : ∀ y, y ∈ xs → y n < q := fun y hy => hlt y (List.Mem.tail x hy)
    have hsplit :
        sumRange q (fun s => Int.ofNat (sliceAt n s (x :: xs)).length) =
        sumRange q (fun s => if x n = s then (1 : Int) else 0) +
        sumRange q (fun s => Int.ofNat (sliceAt n s xs).length) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro s _
      change Int.ofNat (if x n = s then x :: sliceAt n s xs else sliceAt n s xs).length =
        (if x n = s then (1 : Int) else 0) + Int.ofNat (sliceAt n s xs).length
      cases Nat.decEq (x n) s with
      | isTrue h =>
        rw [ite_of_true _ _ h, ite_of_true _ _ h]
        change Int.ofNat ((sliceAt n s xs).length + 1) = 1 + Int.ofNat (sliceAt n s xs).length
        rw [int_ofNat_add, int_add_comm]
        rfl
      | isFalse h =>
        rw [ite_of_false _ _ h, ite_of_false _ _ h, int_zero_add]
    rw [hsplit, sumRange_delta q (x n) hx 1, ih hxs, int_add_comm]
    rfl

theorem code_shortening_bound (q n d : Nat) (D N : Int)
    (hprev : ∀ C', IsCode q n d C' → D * Int.ofNat C'.length ≤ N) :
    ∀ C, IsCode q (n + 1) d C → D * Int.ofNat C.length ≤ Int.ofNat q * N := by
  intro C hC
  have hlt : ∀ x, x ∈ C → x n < q := fun x hx => hC.1 x hx n (Nat.lt_succ_self n)
  rw [← sumRange_sliceAt_length q n C hlt, ← sumRange_mul_left, ← sumRange_const q N]
  apply sumRange_le_sumRange
  intro s _
  exact hprev (sliceAt n s C) (isCode_sliceAt q n d s C hC)

end GF7Delsarte