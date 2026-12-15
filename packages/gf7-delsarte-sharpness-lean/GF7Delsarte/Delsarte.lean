/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs
public import GF7Delsarte.IntArith
public import GF7Delsarte.Krawtchouk

@[expose] public section

/-!
# Universal Delsarte Linear-Programming Theory

Establishes:
1. Discrete Fubini identity `delsarte_bilinear_fubini` for arbitrary integer kernels.
2. Universal Delsarte weak duality `delsarte_weak_duality` over `Int`.
3. Universal Delsarte LP impossibility wall `delsarte_lp_impossibility_wall`.
4. Exact one-step Krawtchouk dual shortening lift `delsarte_dual_shortening`.

Zero external dependencies; literal `[]` axioms across every declaration.
-/

namespace GF7Delsarte

open IntArith

theorem primal_feasible_mono {q n deg₁ deg₂ d : Nat} {B : Nat → Int}
    (hdeg : deg₁ ≤ deg₂) (hB : PrimalFeasible q n deg₂ d B) :
    PrimalFeasible q n deg₁ d B :=
  ⟨hB.1, hB.2.1, hB.2.2.1, fun j hj1 hj2 => hB.2.2.2 j hj1 (Nat.le_trans hj2 hdeg)⟩

theorem delsarte_bilinear_fubini (n deg : Nat) (K : Nat → Nat → Int) (B a : Nat → Int) :
    sumRange (deg + 1) (fun j => a j * krawtchoukMoment n K B j) =
    sumRange (n + 1) (fun i => B i * delsartePoly deg K a i) := by
  unfold krawtchoukMoment delsartePoly
  have hL :
      sumRange (deg + 1) (fun j => a j * sumRange (n + 1) (fun i => B i * K j i)) =
      sumRange (deg + 1) (fun j => sumRange (n + 1) (fun i => a j * (B i * K j i))) :=
    sumRange_congr fun j _ => (sumRange_mul_left (n + 1) (a j) (fun i => B i * K j i)).symm
  have hR :
      sumRange (n + 1) (fun i => B i * sumRange (deg + 1) (fun j => a j * K j i)) =
      sumRange (n + 1) (fun i => sumRange (deg + 1) (fun j => B i * (a j * K j i))) :=
    sumRange_congr fun i _ => (sumRange_mul_left (deg + 1) (B i) (fun j => a j * K j i)).symm
  rw [hL, hR, sumRange_swap]
  apply sumRange_congr
  intro i _
  apply sumRange_congr
  intro j _
  exact int_mul_left_comm (a j) (B i) (K j i)

theorem delsarte_weak_duality (q n deg d : Nat) (B a : Nat → Int)
    (hB : PrimalFeasible q n deg d B) (ha : DualFeasible q n deg d a) :
    a 0 * sumRange (n + 1) B ≤ B 0 * delsartePoly deg (krawtchouk q n) a 0 := by
  obtain ⟨_, hB_nn, hB_gap, hB_mom⟩ := hB
  obtain ⟨_, ha_nn, ha_tail⟩ := ha
  have hK0 : krawtchoukMoment n (krawtchouk q n) B 0 = sumRange (n + 1) B := by
    unfold krawtchoukMoment
    apply sumRange_congr
    intro i _
    rw [krawtchouk_zero_right, int_mul_one]
  have hlower :
      a 0 * sumRange (n + 1) B ≤
      sumRange (deg + 1) (fun j => a j * krawtchoukMoment n (krawtchouk q n) B j) := by
    rw [sumRange_succ_head deg, hK0]
    apply int_le_add_nonneg_right
    apply sumRange_nonneg
    intro j hj
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    have hj2 : j + 1 ≤ deg := hj
    exact int_mul_nonneg (ha_nn (j + 1) hj1 hj2) (hB_mom (j + 1) hj1 hj2)
  have hupper :
      sumRange (n + 1) (fun i => B i * delsartePoly deg (krawtchouk q n) a i) ≤
      B 0 * delsartePoly deg (krawtchouk q n) a 0 := by
    rw [sumRange_succ_head n]
    apply int_le_add_nonpos_right
    apply sumRange_nonpos
    intro i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hin : i + 1 ≤ n := hi
    cases Nat.lt_or_ge (i + 1) d with
    | inl hlt =>
      rw [hB_gap (i + 1) hi1 hlt, int_zero_mul]
      exact int_le_refl 0
    | inr hge =>
      exact int_mul_nonneg_nonpos (hB_nn (i + 1) hin) (ha_tail (i + 1) hge hin)
  have hfub := delsarte_bilinear_fubini n deg (krawtchouk q n) B a
  rw [hfub] at hlower
  exact int_le_trans hlower hupper

theorem delsarte_lp_impossibility_wall (q n deg d : Nat) (B a : Nat → Int) (target : Int)
    (hB : PrimalFeasible q n deg d B) (hB_exceeds : B 0 * target < sumRange (n + 1) B)
    (ha : DualFeasible q n deg d a) :
    ¬ (delsartePoly deg (krawtchouk q n) a 0 ≤ a 0 * target) := by
  intro hle
  have hweak := delsarte_weak_duality q n deg d B a hB ha
  have h1 : a 0 * (B 0 * target) < a 0 * sumRange (n + 1) B :=
    int_mul_lt_mul_of_pos_left ha.1 hB_exceeds
  have h2 : B 0 * delsartePoly deg (krawtchouk q n) a 0 ≤ B 0 * (a 0 * target) :=
    int_mul_le_mul_of_nonneg_left (int_le_of_lt hB.1) hle
  have h3 : a 0 * (B 0 * target) < B 0 * (a 0 * target) :=
    int_lt_of_lt_of_le (int_lt_of_lt_of_le h1 hweak) h2
  rw [int_mul_left_comm (a 0) (B 0) target] at h3
  exact int_not_le_of_lt h3 (int_le_refl _)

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

theorem delsartePoly_liftDual (q n deg : Nat) (a : Nat → Int) (x : Nat)
    (hq : 1 ≤ q) (hx : x ≤ n + 1) :
    delsartePoly (deg + 1) (krawtchouk q (n + 1)) (liftDual n deg a) x =
      Int.ofNat (q * (n + 1 - x)) * delsartePoly deg (krawtchouk q n) a x := by
  unfold delsartePoly
  rw [sumRange_succ_head (deg + 1)]
  have hsplit :
      sumRange (deg + 1) (fun j => liftDual n deg a (j + 1) * krawtchouk q (n + 1) (j + 1) x) =
      sumRange (deg + 1) (fun j =>
        (if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) * krawtchouk q (n + 1) (j + 1) x) +
      sumRange (deg + 1) (fun j =>
        a j * (Int.ofNat (j + 1) * krawtchouk q (n + 1) (j + 1) x)) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro j hj
    have hjle : j ≤ deg := Nat.le_of_lt_succ hj
    change ((if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) +
      (if j ≤ deg then Int.ofNat (j + 1) * a j else 0)) * krawtchouk q (n + 1) (j + 1) x = _
    rw [ite_of_true _ _ hjle, int_add_mul, int_mul_assoc (Int.ofNat (j + 1)),
        int_mul_left_comm (Int.ofNat (j + 1)) (a j)]
  have hfirst :
      liftDual n deg a 0 * krawtchouk q (n + 1) 0 x +
      sumRange (deg + 1) (fun j =>
        (if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) * krawtchouk q (n + 1) (j + 1) x) =
      sumRange (deg + 1) (fun j =>
        a j * (Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x)) := by
    change (Int.ofNat (n + 1) * a 0) * krawtchouk q (n + 1) 0 x +
      (sumRange deg (fun j =>
        (if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) * krawtchouk q (n + 1) (j + 1) x) +
       (if deg + 1 ≤ deg then Int.ofNat (n - deg) * a (deg + 1) else 0) * krawtchouk q (n + 1) (deg + 1) x) =
      sumRange (deg + 1) (fun j => a j * (Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x))
    rw [ite_of_false _ _ (Nat.not_le.mpr (Nat.lt_succ_self deg)), int_zero_mul, int_add_zero]
    rw [sumRange_succ_head deg]
    have h0eq :
        Int.ofNat (n + 1) * a 0 * krawtchouk q (n + 1) 0 x =
        a 0 * (Int.ofNat (n + 1 - 0) * krawtchouk q (n + 1) 0 x) := by
      rw [Nat.sub_zero, int_mul_assoc, int_mul_left_comm (Int.ofNat (n + 1)) (a 0)]
    have htaileq :
        sumRange deg (fun j =>
          (if j + 1 ≤ deg then Int.ofNat (n - j) * a (j + 1) else 0) * krawtchouk q (n + 1) (j + 1) x) =
        sumRange deg (fun j =>
          a (j + 1) * (Int.ofNat (n + 1 - (j + 1)) * krawtchouk q (n + 1) (j + 1) x)) := by
      apply sumRange_congr
      intro j hj
      have hj1 : j + 1 ≤ deg := hj
      rw [ite_of_true _ _ hj1]
      have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ_eq_sub n j
      rw [hsub, int_mul_assoc, int_mul_left_comm (Int.ofNat (n - j)) (a (j + 1))]
    rw [h0eq, htaileq]
  rw [hsplit, ← int_add_assoc, hfirst, ← sumRange_add, ← sumRange_mul_left]
  apply sumRange_congr
  intro j _
  rw [← int_mul_add, int_add_comm (Int.ofNat (n + 1 - j) * _),
      krawtchouk_shortening_identity q n j x hq hx, int_mul_left_comm]

theorem delsarte_dual_shortening (q n deg d : Nat) (a : Nat → Int)
    (hq : 1 ≤ q) (ha : DualFeasible q n deg d a) :
    DualFeasible q (n + 1) (deg + 1) d (liftDual n deg a) ∧
    liftDual n deg a 0 = Int.ofNat (n + 1) * a 0 ∧
    delsartePoly (deg + 1) (krawtchouk q (n + 1)) (liftDual n deg a) 0 =
      Int.ofNat (q * (n + 1)) * delsartePoly deg (krawtchouk q n) a 0 := by
  obtain ⟨ha0, ha_nn, ha_tail⟩ := ha
  have h0pos : 0 < liftDual n deg a 0 := by
    unfold liftDual
    exact int_mul_pos (int_ofNat_lt (Nat.zero_lt_succ n)) ha0
  have hnn : ∀ j, 1 ≤ j → j ≤ deg + 1 → 0 ≤ liftDual n deg a j := by
    intro j hj1 hj2
    cases j with
    | zero => exact False.elim (Nat.not_lt.mpr (Nat.zero_le 0) hj1)
    | succ k =>
      unfold liftDual
      have hk : k ≤ deg := Nat.le_of_succ_le_succ hj2
      have hterm1 : 0 ≤ (if k + 1 ≤ deg then Int.ofNat (n - k) * a (k + 1) else 0) := by
        cases Nat.lt_or_ge deg (k + 1) with
        | inl hlt =>
          rw [ite_of_false _ _ (Nat.not_le.mpr hlt)]
          exact int_le_refl 0
        | inr hle =>
          rw [ite_of_true _ _ hle]
          exact int_mul_nonneg (int_ofNat_nonneg _) (ha_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hle)
      have hterm2 : 0 ≤ (if k ≤ deg then Int.ofNat (k + 1) * a k else 0) := by
        rw [ite_of_true _ _ hk]
        cases k with
        | zero => exact int_mul_nonneg (int_ofNat_nonneg _) (int_le_of_lt ha0)
        | succ k' => exact int_mul_nonneg (int_ofNat_nonneg _) (ha_nn (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) hk)
      have hsum := int_add_le_add hterm1 hterm2
      rw [int_add_zero] at hsum
      exact hsum
  have htail : ∀ i, d ≤ i → i ≤ n + 1 → delsartePoly (deg + 1) (krawtchouk q (n + 1)) (liftDual n deg a) i ≤ 0 := by
    intro i hdi hin
    rw [delsartePoly_liftDual q n deg a i hq hin]
    cases Nat.lt_or_ge i (n + 1) with
    | inl hlt =>
      exact int_mul_nonneg_nonpos (int_ofNat_nonneg _) (ha_tail i hdi (Nat.le_of_lt_succ hlt))
    | inr hge =>
      have hieq : i = n + 1 := Nat.le_antisymm hin hge
      rw [hieq, Nat.sub_self, Nat.mul_zero]
      change (0 : Int) * _ ≤ 0
      rw [int_zero_mul]
      exact int_le_refl 0
  have hval0 :
      delsartePoly (deg + 1) (krawtchouk q (n + 1)) (liftDual n deg a) 0 =
        Int.ofNat (q * (n + 1)) * delsartePoly deg (krawtchouk q n) a 0 := by
    have h := delsartePoly_liftDual q n deg a 0 hq (Nat.zero_le (n + 1))
    rw [Nat.sub_zero] at h
    exact h
  exact ⟨⟨h0pos, hnn, htail⟩, rfl, hval0⟩

end GF7Delsarte