/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs

@[expose] public section

/-!
# Zero-Axiom Integer Ring, Order, and Finite-Sum Arithmetic

Constructs all commutative-ring, ordered-ring, and finite-sum identities on core Lean `Int`
and `Nat` using literally zero axioms (`[]`, not even `propext`).
-/

namespace GF7Delsarte.IntArith

open Int (subNatNat negSucc)

/-! ### Zero-Axiom `Nat` Helpers -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  rw [nat_add_right_cancel hd]
  exact Nat.le_add_right a d

theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => False.elim (Nat.not_lt.mpr h (Nat.zero_lt_succ _))
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

theorem nat_add_sub_cancel (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => Nat.sub_zero a
  | b + 1 => by
    change (a + b + 1) - (b + 1) = a
    rw [Nat.succ_sub_succ]
    exact nat_add_sub_cancel a b

theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  rw [hd, Nat.add_comm b d, nat_add_sub_cancel d b]

theorem nat_add_sub_assoc {b c : Nat} (a : Nat) (h : c ≤ b) : a + (b - c) = (a + b) - c := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  rw [hd, Nat.add_comm c d, nat_add_sub_cancel d c, ← Nat.add_assoc a d c, nat_add_sub_cancel (a + d) c]

theorem nat_sub_succ_eq {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have h1 : a = d + (b + 1) := by rw [hd, Nat.add_comm]
  rw [h1, nat_add_sub_cancel d (b + 1)]
  have h2 : d + (b + 1) = (d + 1) + b := by
    rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
  rw [h2, nat_add_sub_cancel (d + 1) b]

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt.mpr (Nat.le_refl 0) ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.not_lt.mpr (Nat.le_refl 0) hb)
    | succ b' =>
      rw [Nat.mul_succ, Nat.add_succ]
      exact Nat.zero_lt_succ _

theorem nat_pow_pos {q : Nat} (hq : 1 ≤ q) : ∀ j, 0 < q ^ j
  | 0 => Nat.zero_lt_succ 0
  | j + 1 => by
    rw [Nat.pow_succ]
    exact nat_mul_pos (nat_pow_pos hq j) hq

theorem nat_beq_true : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true h)

theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

/-! ### `Int.subNatNat` Exact Decomposition (`[]` Axioms) -/

def pos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def neg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

theorem diffStep (a b : Nat) : subNatNat (a + 1) (b + 1) = subNatNat a b := by
  unfold subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diffShift (a b k : Nat) : subNatNat (a + k) (b + k) = subNatNat a b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (diffStep (a + k) (b + k)).trans ih

theorem diffZero (a : Nat) : subNatNat a 0 = Int.ofNat a := by
  unfold subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem zeroDiff (a : Nat) : subNatNat 0 a = -Int.ofNat a := by
  cases a <;> rfl

theorem eq_subNatNat (x : Int) : x = subNatNat (pos x) (neg x) := by
  cases x with
  | ofNat n => exact (diffZero n).symm
  | negSucc n => rfl

theorem subNatNat_eq_of_eq {a b c d : Nat} (h : a + d = c + b) :
    subNatNat a b = subNatNat c d := by
  have h1 : subNatNat a b = subNatNat (a + d) (b + d) := (diffShift a b d).symm
  have h2 : subNatNat c d = subNatNat (c + b) (d + b) := (diffShift c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

theorem subNatNat_neg (a b : Nat) : -subNatNat a b = subNatNat b a := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hlt
    have hb : b = d + (a + 1) := by rw [hd, Nat.add_comm]
    have h1 : subNatNat a b = negSucc d := by
      unfold subNatNat
      have hsub : b - a = d + 1 := by
        rw [hb]
        have h2 : d + (a + 1) = (d + 1) + a := by
          rw [Nat.add_assoc, Nat.add_comm 1 a, ← Nat.add_assoc]
        rw [h2, nat_add_sub_cancel (d + 1) a]
      rw [hsub]
    have h2 : subNatNat b a = Int.ofNat (d + 1) := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)]
      have hsub : b - a = d + 1 := by
        rw [hb]
        have h3 : d + (a + 1) = (d + 1) + a := by
          rw [Nat.add_assoc, Nat.add_comm 1 a, ← Nat.add_assoc]
        rw [h3, nat_add_sub_cancel (d + 1) a]
      rw [hsub]
    rw [h1, h2]
    rfl
  | inr hge =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hge
    have ha : a = d + b := by rw [hd, Nat.add_comm]
    have h1 : subNatNat a b = Int.ofNat d := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le hge, ha, nat_add_sub_cancel d b]
    rw [h1]
    cases d with
    | zero =>
      have hab : a = b := by rw [ha, Nat.zero_add]
      rw [hab]
      change Int.ofNat 0 = subNatNat b b
      exact (diffZero 0).symm.trans (subNatNat_eq_of_eq (by rw [Nat.zero_add, Nat.add_zero]))
    | succ d' =>
      have h2 : subNatNat b a = negSucc d' := by
        unfold subNatNat
        rw [ha, nat_add_sub_cancel (d' + 1) b]
      rw [h2]
      rfl

theorem subNatNat_ofNat_add (a b c : Nat) :
    Int.ofNat a + subNatNat b c = subNatNat (a + b) c := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero =>
      rw [diffZero, Nat.add_zero, diffZero]
      rfl
    | succ c' => rfl
  | succ b' ih =>
    cases c with
    | zero =>
      rw [diffZero, diffZero]
      rfl
    | succ c' =>
      rw [diffStep, Nat.add_succ, diffStep, ih]

theorem subNatNat_negSucc_add (a b c : Nat) :
    negSucc a + subNatNat b c = subNatNat b (c + (a + 1)) := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero =>
      rw [Nat.zero_add]
      rfl
    | succ c' =>
      change negSucc (a + c').succ = subNatNat 0 ((c' + 1) + (a + 1))
      have heq : (c' + 1) + (a + 1) = (a + c' + 1) + 1 := by
        rw [Nat.add_comm (c' + 1) (a + 1), ← Nat.add_assoc (a + 1) c' 1,
            Nat.add_assoc a 1 c', Nat.add_comm 1 c', ← Nat.add_assoc a c' 1]
      rw [heq]
      rfl
  | succ b' ih =>
    cases c with
    | zero =>
      rw [diffZero, Nat.zero_add]
      rfl
    | succ c' =>
      rw [diffStep, Nat.succ_add, diffStep, ih]

theorem subNatNat_add (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a + c) (b + d) := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le hlt
    have hb : b = k + (a + 1) := by rw [hk, Nat.add_comm]
    have h1 : subNatNat a b = negSucc k := by
      unfold subNatNat
      have hsub : b - a = k + 1 := by
        rw [hb]
        have h2 : k + (a + 1) = (k + 1) + a := by
          rw [Nat.add_assoc, Nat.add_comm 1 a, ← Nat.add_assoc]
        rw [h2, nat_add_sub_cancel (k + 1) a]
      rw [hsub]
    rw [h1, subNatNat_negSucc_add]
    apply subNatNat_eq_of_eq
    rw [hb]
    have hre : c + (k + (a + 1) + d) = (a + c) + (d + (k + 1)) := by
      rw [Nat.add_comm a c, Nat.add_assoc c a (d + (k + 1))]
      apply congrArg (fun t => c + t)
      rw [Nat.add_comm a (d + (k + 1)), Nat.add_assoc d (k + 1) a,
          Nat.add_assoc k 1 a, Nat.add_comm 1 a, ← Nat.add_assoc k a 1,
          Nat.add_assoc k a 1, Nat.add_comm d (k + (a + 1))]
    exact hre
  | inr hge =>
    obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le hge
    have ha : a = k + b := by rw [hk, Nat.add_comm]
    have h1 : subNatNat a b = Int.ofNat k := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le hge, ha, nat_add_sub_cancel k b]
    rw [h1, subNatNat_ofNat_add]
    apply subNatNat_eq_of_eq
    rw [ha]
    rw [Nat.add_assoc k c (b + d), ← Nat.add_assoc c b d, Nat.add_comm c b,
        Nat.add_assoc b c d, ← Nat.add_assoc k b (c + d), ← Nat.add_assoc (k + b) c d]

theorem subNatNat_sub (a b c d : Nat) :
    subNatNat a b - subNatNat c d = subNatNat (a + d) (b + c) := by
  change subNatNat a b + (-subNatNat c d) = subNatNat (a + d) (b + c)
  rw [subNatNat_neg, subNatNat_add]

theorem ofNat_mul_subNatNat (k c d : Nat) :
    Int.ofNat k * subNatNat c d = subNatNat (k * c) (k * d) := by
  cases Nat.lt_or_ge c d with
  | inl hlt =>
    obtain ⟨r, hr⟩ := nat_exists_eq_add_of_le hlt
    have hd : d = r + (c + 1) := by rw [hr, Nat.add_comm]
    have h1 : subNatNat c d = negSucc r := by
      unfold subNatNat
      have hsub : d - c = r + 1 := by
        rw [hd]
        have h2 : r + (c + 1) = (r + 1) + c := by
          rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]
        rw [h2, nat_add_sub_cancel (r + 1) c]
      rw [hsub]
    rw [h1]
    have hmul : Int.ofNat k * negSucc r = -Int.ofNat (k * (r + 1)) := rfl
    rw [hmul, ← zeroDiff (k * (r + 1))]
    apply subNatNat_eq_of_eq
    rw [Nat.zero_add, hd, Nat.mul_add, Nat.mul_add, Nat.mul_one,
        Nat.add_comm (k * r) (k * c + k), Nat.add_assoc (k * c) k (k * r),
        Nat.add_comm k (k * r), Nat.mul_add, Nat.mul_one]
  | inr hge =>
    obtain ⟨r, hr⟩ := nat_exists_eq_add_of_le hge
    have hc : c = r + d := by rw [hr, Nat.add_comm]
    have h1 : subNatNat c d = Int.ofNat r := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le hge, hc, nat_add_sub_cancel r d]
    rw [h1]
    have hmul : Int.ofNat k * Int.ofNat r = Int.ofNat (k * r) := rfl
    rw [hmul, ← diffZero (k * r)]
    apply subNatNat_eq_of_eq
    rw [Nat.add_zero, hc, Nat.mul_add]

theorem negSucc_mul_subNatNat (k c d : Nat) :
    negSucc k * subNatNat c d = subNatNat ((k + 1) * d) ((k + 1) * c) := by
  cases Nat.lt_or_ge c d with
  | inl hlt =>
    obtain ⟨r, hr⟩ := nat_exists_eq_add_of_le hlt
    have hd : d = r + (c + 1) := by rw [hr, Nat.add_comm]
    have h1 : subNatNat c d = negSucc r := by
      unfold subNatNat
      have hsub : d - c = r + 1 := by
        rw [hd]
        have h2 : r + (c + 1) = (r + 1) + c := by
          rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]
        rw [h2, nat_add_sub_cancel (r + 1) c]
      rw [hsub]
    rw [h1]
    have hmul : negSucc k * negSucc r = Int.ofNat ((k + 1) * (r + 1)) := rfl
    rw [hmul, ← diffZero ((k + 1) * (r + 1))]
    apply subNatNat_eq_of_eq
    rw [Nat.add_zero, hd, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
        Nat.add_comm ((k + 1) * r) ((k + 1) * c + (k + 1)),
        Nat.add_assoc ((k + 1) * c) (k + 1) ((k + 1) * r),
        Nat.add_comm (k + 1) ((k + 1) * r),
        ← Nat.add_assoc ((k + 1) * c) ((k + 1) * r) (k + 1),
        Nat.add_comm ((k + 1) * c) ((k + 1) * r),
        Nat.add_assoc ((k + 1) * r) ((k + 1) * c) (k + 1),
        Nat.add_comm ((k + 1) * c) (k + 1),
        ← Nat.add_assoc ((k + 1) * r) (k + 1) ((k + 1) * c)]
    exact (Nat.add_zero _).symm
  | inr hge =>
    obtain ⟨r, hr⟩ := nat_exists_eq_add_of_le hge
    have hc : c = r + d := by rw [hr, Nat.add_comm]
    have h1 : subNatNat c d = Int.ofNat r := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le hge, hc, nat_add_sub_cancel r d]
    rw [h1]
    have hmul : negSucc k * Int.ofNat r = -Int.ofNat ((k + 1) * r) := rfl
    rw [hmul, ← zeroDiff ((k + 1) * r)]
    apply subNatNat_eq_of_eq
    rw [Nat.zero_add, hc, Nat.mul_add, Nat.add_comm ((k + 1) * d) ((k + 1) * r)]

theorem subNatNat_mul (a b c d : Nat) :
    subNatNat a b * subNatNat c d = subNatNat (a * c + b * d) (a * d + b * c) := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le hlt
    have hb : b = k + (a + 1) := by rw [hk, Nat.add_comm]
    have h1 : subNatNat a b = negSucc k := by
      unfold subNatNat
      have hsub : b - a = k + 1 := by
        rw [hb]
        have h2 : k + (a + 1) = (k + 1) + a := by
          rw [Nat.add_assoc, Nat.add_comm 1 a, ← Nat.add_assoc]
        rw [h2, nat_add_sub_cancel (k + 1) a]
      rw [hsub]
    rw [h1, negSucc_mul_subNatNat]
    apply subNatNat_eq_of_eq
    have hba : b = (k + 1) + a := by
      rw [hb, Nat.add_assoc, Nat.add_comm 1 a, ← Nat.add_assoc]
    rw [hba, nat_add_mul (k + 1) a d, nat_add_mul (k + 1) a c]
    have hre :
        (k + 1) * d + (a * d + ((k + 1) * c + a * c)) =
        (a * c + ((k + 1) * d + a * d)) + (k + 1) * c := by
      rw [Nat.add_comm (a * d) ((k + 1) * c + a * c),
          Nat.add_comm ((k + 1) * c) (a * c),
          Nat.add_assoc (a * c) ((k + 1) * c) (a * d),
          Nat.add_comm ((k + 1) * c) (a * d),
          ← Nat.add_assoc (a * c) (a * d) ((k + 1) * c),
          ← Nat.add_assoc ((k + 1) * d) (a * c + a * d) ((k + 1) * c),
          ← Nat.add_assoc ((k + 1) * d) (a * c) (a * d),
          Nat.add_comm ((k + 1) * d) (a * c),
          Nat.add_assoc (a * c) ((k + 1) * d) (a * d)]
    exact hre
  | inr hge =>
    obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le hge
    have ha : a = k + b := by rw [hk, Nat.add_comm]
    have h1 : subNatNat a b = Int.ofNat k := by
      unfold subNatNat
      rw [nat_sub_eq_zero_of_le hge, ha, nat_add_sub_cancel k b]
    rw [h1, ofNat_mul_subNatNat]
    apply subNatNat_eq_of_eq
    rw [ha, nat_add_mul k b c, nat_add_mul k b d]
    rw [← Nat.add_assoc (k * c) (k * d + b * d) (b * c),
        ← Nat.add_assoc (k * c) (k * d) (b * d),
        Nat.add_assoc (k * c + k * d) (b * d) (b * c),
        Nat.add_comm (b * d) (b * c),
        Nat.add_assoc (k * c) (k * d) (b * c + b * d),
        Nat.add_comm (k * d) (b * c + b * d),
        ← Nat.add_assoc (k * c) (b * c + b * d) (k * d),
        ← Nat.add_assoc (k * c) (b * c) (b * d)]

theorem subNatNat_nonneg_of_le {a b : Nat} (h : b ≤ a) : (subNatNat a b).NonNeg := by
  unfold subNatNat
  rw [nat_sub_eq_zero_of_le h]
  exact Int.NonNeg.mk (a - b)

theorem le_of_subNatNat_nonneg {a b : Nat} (h : (subNatNat a b).NonNeg) : b ≤ a := by
  unfold subNatNat at h
  cases hsub : b - a with
  | zero => exact Nat.le_of_sub_eq_zero hsub
  | succ k =>
    rw [hsub] at h
    cases h

theorem subNatNat_le_of_le {a b c d : Nat} (h : a + d ≤ c + b) :
    subNatNat a b ≤ subNatNat c d := by
  change (subNatNat c d - subNatNat a b).NonNeg
  rw [subNatNat_sub, Nat.add_comm d a]
  exact subNatNat_nonneg_of_le h

theorem le_of_subNatNat_le {a b c d : Nat} (h : subNatNat a b ≤ subNatNat c d) :
    a + d ≤ c + b := by
  change (subNatNat c d - subNatNat a b).NonNeg at h
  rw [subNatNat_sub] at h
  have hle := le_of_subNatNat_nonneg h
  rw [Nat.add_comm d a] at hle
  exact hle

theorem subNatNat_lt_of_lt {a b c d : Nat} (h : a + d < c + b) :
    subNatNat a b < subNatNat c d := by
  change subNatNat a b + Int.ofNat 1 ≤ subNatNat c d
  rw [← diffZero 1, subNatNat_add, Nat.add_zero]
  apply subNatNat_le_of_le
  have hre : (a + 1) + d = (a + d) + 1 := by
    rw [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
  rw [hre]
  exact h

theorem lt_of_subNatNat_lt {a b c d : Nat} (h : subNatNat a b < subNatNat c d) :
    a + d < c + b := by
  change subNatNat a b + Int.ofNat 1 ≤ subNatNat c d at h
  rw [← diffZero 1, subNatNat_add, Nat.add_zero] at h
  have hle := le_of_subNatNat_le h
  have hre : (a + 1) + d = (a + d) + 1 := by
    rw [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
  rw [hre] at hle
  exact hle

theorem eq_of_subNatNat_eq {a b c d : Nat} (h : subNatNat a b = subNatNat c d) :
    a + d = c + b := by
  have h1 : a + d ≤ c + b := le_of_subNatNat_le (by rw [h]; exact subNatNat_le_of_le (Nat.le_refl _))
  have h2 : c + b ≤ a + d := le_of_subNatNat_le (by rw [h]; exact subNatNat_le_of_le (Nat.le_refl _))
  exact Nat.le_antisymm h1 h2

/-! ### Zero-Axiom `Int` Ring and Order Laws -/

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_add, subNatNat_add, Nat.add_comm (pos x), Nat.add_comm (neg x)]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z,
      subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add,
      Nat.add_assoc, Nat.add_assoc]

theorem int_add_zero (x : Int) : x + 0 = x := by
  cases x <;> rfl

theorem int_zero_add (x : Int) : 0 + x = x :=
  (int_add_comm 0 x).trans (int_add_zero x)

theorem int_add4_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

theorem int_neg_neg (x : Int) : - -x = x := by
  rw [eq_subNatNat x, subNatNat_neg, subNatNat_neg]

theorem int_neg_zero : -(0 : Int) = 0 := rfl

theorem int_add_neg_self (x : Int) : x + (-x) = 0 := by
  rw [eq_subNatNat x, subNatNat_neg, subNatNat_add]
  exact (subNatNat_eq_of_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])).trans (diffZero 0)

theorem int_sub_self (x : Int) : x - x = 0 := int_add_neg_self x

theorem int_sub_zero (x : Int) : x - 0 = x := int_add_zero x

theorem int_zero_sub (x : Int) : 0 - x = -x := int_zero_add (-x)

theorem int_neg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_add, subNatNat_neg, subNatNat_neg, subNatNat_neg, subNatNat_add]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_mul, subNatNat_mul,
      Nat.mul_comm (pos x) (pos y), Nat.mul_comm (neg x) (neg y),
      Nat.mul_comm (pos x) (neg y), Nat.mul_comm (neg x) (pos y),
      Nat.add_comm (neg y * pos x) (pos y * neg x)]

theorem int_mul_zero (x : Int) : x * 0 = 0 := by
  cases x <;> rfl

theorem int_zero_mul (x : Int) : 0 * x = 0 :=
  (int_mul_comm 0 x).trans (int_mul_zero x)

theorem int_mul_one (x : Int) : x * 1 = x := by
  rw [eq_subNatNat x, show (1 : Int) = subNatNat 1 0 from rfl, subNatNat_mul,
      Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem int_one_mul (x : Int) : 1 * x = x :=
  (int_mul_comm 1 x).trans (int_mul_one x)

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_neg, subNatNat_mul, subNatNat_mul, subNatNat_neg,
      Nat.add_comm (neg x * pos y), Nat.add_comm (neg x * neg y)]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z,
      subNatNat_add, subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_add,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add4_swap (pos x * pos y) (pos x * pos z) (neg x * neg y) (neg x * neg z),
      nat_add4_swap (pos x * neg y) (pos x * neg z) (neg x * pos y) (neg x * pos z)]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z)
  rw [int_mul_add, int_mul_neg]

theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  change (x + -y) * z = x * z + -(y * z)
  rw [int_add_mul, int_neg_mul]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z,
      subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_mul]
  apply subNatNat_eq_of_eq
  have hp :
      (pos x * pos y + neg x * neg y) * pos z + (pos x * neg y + neg x * pos y) * neg z =
      pos x * (pos y * pos z + neg y * neg z) + neg x * (pos y * neg z + neg y * pos z) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (neg x * (neg y * pos z)) (neg x * (pos y * neg z))]
  have hn :
      (pos x * pos y + neg x * neg y) * neg z + (pos x * neg y + neg x * pos y) * pos z =
      pos x * (pos y * neg z + neg y * pos z) + neg x * (pos y * pos z + neg y * neg z) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (neg x * (neg y * neg z)) (neg x * (pos y * pos z))]
  rw [hp, hn]

theorem int_mul_left_comm (x y z : Int) : x * (y * z) = y * (x * z) := by
  rw [← int_mul_assoc, int_mul_comm x y, int_mul_assoc]

theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem int_ofNat_nonneg (a : Nat) : (0 : Int) ≤ Int.ofNat a := by
  change (Int.ofNat a - 0).NonNeg
  rw [int_sub_zero]
  exact Int.NonNeg.mk a

theorem int_ofNat_le {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b := by
  rw [← diffZero a, ← diffZero b]
  apply subNatNat_le_of_le
  rw [Nat.add_zero, Nat.add_zero]
  exact h

theorem int_le_of_ofNat_le {a b : Nat} (h : Int.ofNat a ≤ Int.ofNat b) : a ≤ b := by
  rw [← diffZero a, ← diffZero b] at h
  have hle := le_of_subNatNat_le h
  rw [Nat.add_zero, Nat.add_zero] at hle
  exact hle

theorem int_ofNat_lt {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b := by
  rw [← diffZero a, ← diffZero b]
  apply subNatNat_lt_of_lt
  rw [Nat.add_zero, Nat.add_zero]
  exact h

theorem int_lt_of_ofNat_lt {a b : Nat} (h : Int.ofNat a < Int.ofNat b) : a < b := by
  rw [← diffZero a, ← diffZero b] at h
  have hlt := lt_of_subNatNat_lt h
  rw [Nat.add_zero, Nat.add_zero] at hlt
  exact hlt

theorem int_le_refl (x : Int) : x ≤ x := by
  rw [eq_subNatNat x]
  exact subNatNat_le_of_le (Nat.le_refl _)

theorem int_le_trans {x y z : Int} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  rw [eq_subNatNat x, eq_subNatNat y] at h1
  rw [eq_subNatNat y, eq_subNatNat z] at h2
  rw [eq_subNatNat x, eq_subNatNat z]
  have n1 := le_of_subNatNat_le h1
  have n2 := le_of_subNatNat_le h2
  have hsum := Nat.add_le_add n1 n2
  have hl : (pos x + neg y) + (pos y + neg z) = (pos x + neg z) + (pos y + neg y) := by
    rw [Nat.add_comm (pos y) (neg z), nat_add4_swap, Nat.add_comm (neg y) (pos y)]
  have hr : (pos y + neg x) + (pos z + neg y) = (pos z + neg x) + (pos y + neg y) := by
    rw [Nat.add_comm (pos y) (neg x), nat_add4_swap, Nat.add_comm (neg x) (pos z)]
  rw [hl, hr] at hsum
  exact subNatNat_le_of_le (nat_le_of_add_le_add_right hsum)

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [eq_subNatNat a, eq_subNatNat b] at h1
  rw [eq_subNatNat c, eq_subNatNat d] at h2
  rw [eq_subNatNat a, eq_subNatNat b, eq_subNatNat c, eq_subNatNat d, subNatNat_add, subNatNat_add]
  apply subNatNat_le_of_le
  rw [nat_add4_swap (pos a) (pos c) (neg b) (neg d), nat_add4_swap (pos b) (pos d) (neg a) (neg c)]
  exact Nat.add_le_add (le_of_subNatNat_le h1) (le_of_subNatNat_le h2)

theorem int_le_add_nonneg_right (a : Int) {b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := int_add_le_add (int_le_refl a) hb
  rw [int_add_zero] at h
  exact h

theorem int_le_add_nonpos_right (a : Int) {b : Int} (hb : b ≤ 0) : a + b ≤ a := by
  have h := int_add_le_add (int_le_refl a) hb
  rw [int_add_zero] at h
  exact h

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := int_add_le_add h (int_le_refl (-a))
  rw [int_add_neg_self] at h1
  exact h1

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := int_add_le_add h (int_le_refl a)
  rw [int_zero_add] at h1
  have h2 : b - a + a = b := by
    change b + -a + a = b
    rw [int_add_assoc, int_add_comm (-a) a, int_add_neg_self, int_add_zero]
  rw [h2] at h1
  exact h1

theorem int_neg_nonneg_of_nonpos {a : Int} (ha : a ≤ 0) : 0 ≤ -a := by
  have h := int_sub_nonneg_of_le ha
  rw [int_zero_sub] at h
  exact h

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  change (a - 0).NonNeg at ha
  change (b - 0).NonNeg at hb
  rw [int_sub_zero] at ha hb
  cases ha with
  | mk na =>
    cases hb with
    | mk nb => exact int_ofNat_nonneg (na * nb)

theorem int_mul_nonneg_nonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := int_mul_nonneg ha (int_neg_nonneg_of_nonpos hb)
  rw [int_mul_neg] at h
  have h2 := int_add_le_add h (int_le_refl (a * b))
  rw [int_zero_add, int_add_comm (-(a * b)), int_add_neg_self] at h2
  exact h2

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [show (0 : Int) = subNatNat 0 0 from rfl, eq_subNatNat a] at ha
  rw [show (0 : Int) = subNatNat 0 0 from rfl, eq_subNatNat b] at hb
  have na := lt_of_subNatNat_lt ha
  have nb := lt_of_subNatNat_lt hb
  rw [Nat.zero_add, Nat.add_zero] at na nb
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le na
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le nb
  have hpa : pos a = neg a + (da + 1) := by
    rw [hda]
    change (neg a + 1) + da = neg a + (da + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 da]
  have hpb : pos b = neg b + (db + 1) := by
    rw [hdb]
    change (neg b + 1) + db = neg b + (db + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 db]
  have hae : a = Int.ofNat (da + 1) := by
    rw [eq_subNatNat a, hpa]
    exact (subNatNat_eq_of_eq (by rw [Nat.add_zero, Nat.add_comm])).trans (diffZero (da + 1))
  have hbe : b = Int.ofNat (db + 1) := by
    rw [eq_subNatNat b, hpb]
    exact (subNatNat_eq_of_eq (by rw [Nat.add_zero, Nat.add_comm])).trans (diffZero (db + 1))
  rw [hae, hbe, ← int_ofNat_mul]
  exact int_ofNat_lt (nat_mul_pos (Nat.zero_lt_succ da) (Nat.zero_lt_succ db))

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h := int_mul_nonneg hc (int_sub_nonneg_of_le hab)
  rw [int_mul_sub] at h
  exact int_le_of_sub_nonneg h

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc hab

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rw [eq_subNatNat a, eq_subNatNat b] at h ⊢
  exact subNatNat_le_of_le (Nat.le_of_lt (lt_of_subNatNat_lt h))

theorem int_not_le_of_lt {a b : Int} (hlt : a < b) (hle : b ≤ a) : False := by
  rw [eq_subNatNat a, eq_subNatNat b] at hlt hle
  have n1 := lt_of_subNatNat_lt hlt
  have n2 := le_of_subNatNat_le hle
  exact Nat.not_lt.mpr n2 n1

theorem int_lt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [eq_subNatNat a, eq_subNatNat b] at h1
  rw [eq_subNatNat b, eq_subNatNat c] at h2
  rw [eq_subNatNat a, eq_subNatNat c]
  have hsum := Nat.add_lt_add_of_lt_of_le (lt_of_subNatNat_lt h1) (le_of_subNatNat_le h2)
  have hl : (pos a + neg b) + (pos b + neg c) = (pos a + neg c) + (pos b + neg b) := by
    rw [Nat.add_comm (pos b) (neg c), nat_add4_swap, Nat.add_comm (neg b) (pos b)]
  have hr : (pos b + neg a) + (pos c + neg b) = (pos c + neg a) + (pos b + neg b) := by
    rw [Nat.add_comm (pos b) (neg a), nat_add4_swap, Nat.add_comm (neg a) (pos c)]
  rw [hl, hr] at hsum
  exact subNatNat_lt_of_lt (Nat.lt_of_add_lt_add_right hsum)

theorem int_lt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [eq_subNatNat a, eq_subNatNat b] at h1
  rw [eq_subNatNat b, eq_subNatNat c] at h2
  rw [eq_subNatNat a, eq_subNatNat c]
  have hsum := Nat.add_lt_add_of_le_of_lt (le_of_subNatNat_le h1) (lt_of_subNatNat_lt h2)
  have hl : (pos a + neg b) + (pos b + neg c) = (pos a + neg c) + (pos b + neg b) := by
    rw [Nat.add_comm (pos b) (neg c), nat_add4_swap, Nat.add_comm (neg b) (pos b)]
  have hr : (pos b + neg a) + (pos c + neg b) = (pos c + neg a) + (pos b + neg b) := by
    rw [Nat.add_comm (pos b) (neg a), nat_add4_swap, Nat.add_comm (neg a) (pos c)]
  rw [hl, hr] at hsum
  exact subNatNat_lt_of_lt (Nat.lt_of_add_lt_add_right hsum)

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have hdiff : 0 < b - a := by
    rw [eq_subNatNat a, eq_subNatNat b] at hab
    rw [eq_subNatNat a, eq_subNatNat b, subNatNat_sub, show (0 : Int) = subNatNat 0 0 from rfl]
    apply subNatNat_lt_of_lt
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (neg b) (pos a)]
    exact lt_of_subNatNat_lt hab
  have hp := int_mul_pos hc hdiff
  rw [int_mul_sub] at hp
  have hadd : c * a + 1 ≤ c * b := by
    have h1 := int_add_le_add hp (int_le_refl (c * a))
    rw [int_zero_add] at h1
    have hr : c * b - c * a + c * a = c * b := by
      change c * b + -(c * a) + c * a = c * b
      rw [int_add_assoc, int_add_comm (-(c * a)), int_add_neg_self, int_add_zero]
    rw [hr, int_add_comm 1 (c * a)] at h1
    exact h1
  exact hadd

theorem int_lt_of_mul_pos_left {a b c : Int} (hc : 0 < c) (hmul : c * a < c * b) : a < b := by
  rw [eq_subNatNat a, eq_subNatNat b]
  cases Nat.lt_or_ge (pos a + neg b) (pos b + neg a) with
  | inl hlt => exact subNatNat_lt_of_lt hlt
  | inr hge =>
    have hba : b ≤ a := by
      rw [eq_subNatNat a, eq_subNatNat b]
      exact subNatNat_le_of_le hge
    have hcb : c * b ≤ c * a := int_mul_le_mul_of_nonneg_left (int_le_of_lt hc) hba
    exact False.elim (int_not_le_of_lt hmul hcb)

theorem int_le_of_mul_pos_left {a b c : Int} (hc : 0 < c) (hmul : c * a ≤ c * b) : a ≤ b := by
  rw [eq_subNatNat a, eq_subNatNat b]
  cases Nat.lt_or_ge (pos b + neg a) (pos a + neg b) with
  | inl hlt =>
    have hba : b < a := by
      rw [eq_subNatNat a, eq_subNatNat b]
      exact subNatNat_lt_of_lt hlt
    exact False.elim (int_not_le_of_lt (int_mul_lt_mul_of_pos_left hc hba) hmul)
  | inr hge => exact subNatNat_le_of_le hge

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact int_ofNat_nonneg (n * n)
  | negSucc n => exact int_ofNat_nonneg ((n + 1) * (n + 1))

/-! ### Finite Sum Algebra (`sumRange` / `sumFrom1`) -/

def sumFrom1 : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFrom1 m f + f (m + 1)

theorem sumRange_congr {m : Nat} {f g : Nat → Int} (h : ∀ i, i < m → f i = g i) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero_fn (m : Nat) : sumRange m (fun _ => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih, int_add_zero]

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  induction m with
  | zero => exact (int_add_zero 0).symm
  | succ k ih =>
    unfold sumRange
    rw [ih, int_add4_swap]

theorem sumRange_neg (m : Nat) (f : Nat → Int) :
    sumRange m (fun i => -f i) = -sumRange m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih, int_neg_add]

theorem sumRange_sub (m : Nat) (f g : Nat → Int) :
    sumRange m (fun i => f i - g i) = sumRange m f - sumRange m g := by
  change sumRange m (fun i => f i + -g i) = sumRange m f + -sumRange m g
  rw [sumRange_add, sumRange_neg]

theorem sumRange_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumRange m (fun i => c * f i) = c * sumRange m f := by
  induction m with
  | zero => exact (int_mul_zero c).symm
  | succ k ih =>
    unfold sumRange
    rw [ih, int_mul_add]

theorem sumRange_mul_right (m : Nat) (c : Int) (f : Nat → Int) :
    sumRange m (fun i => f i * c) = sumRange m f * c := by
  have h1 : sumRange m (fun i => f i * c) = sumRange m (fun i => c * f i) :=
    sumRange_congr fun i _ => int_mul_comm (f i) c
  rw [h1, sumRange_mul_left, int_mul_comm]

theorem sumRange_nonneg {m : Nat} {f : Nat → Int} (h : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ sumRange m f := by
  induction m with
  | zero => exact int_le_refl 0
  | succ k ih =>
    unfold sumRange
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    have hsum := int_add_le_add h1 h2
    rw [int_add_zero] at hsum
    exact hsum

theorem sumRange_succ_split (m : Nat) (f : Nat → Int) :
    sumRange (m + 1) f = f 0 + sumFrom1 m f := by
  induction m with
  | zero =>
    change (0 : Int) + f 0 = f 0 + 0
    rw [int_zero_add, int_add_zero]
  | succ k ih =>
    change sumRange (k + 1) f + f (k + 1) = f 0 + (sumFrom1 k f + f (k + 1))
    rw [ih, int_add_assoc]

theorem sumRange_succ_head (m : Nat) (f : Nat → Int) :
    sumRange (m + 1) f = f 0 + sumRange m (fun i => f (i + 1)) := by
  induction m with
  | zero =>
    change (0 : Int) + f 0 = f 0 + 0
    rw [int_zero_add, int_add_zero]
  | succ k ih =>
    change sumRange (k + 1) f + f (k + 1) = f 0 + (sumRange k (fun i => f (i + 1)) + f (k + 1))
    rw [ih, int_add_assoc]

theorem sumRange_le_sumRange {m : Nat} {f g : Nat → Int} (h : ∀ i, i < m → f i ≤ g i) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => exact int_le_refl 0
  | succ k ih =>
    unfold sumRange
    exact int_add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_nonpos {m : Nat} {f : Nat → Int} (h : ∀ i, i < m → f i ≤ 0) :
    sumRange m f ≤ 0 := by
  have h1 := sumRange_le_sumRange h
  rw [sumRange_zero_fn] at h1
  exact h1

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = sumRange n (fun _ => (0 : Int))
    exact (sumRange_zero_fn n).symm
  | succ k ih =>
    change sumRange k (fun i => sumRange n (fun j => f i j)) + sumRange n (fun j => f k j) =
           sumRange n (fun j => sumRange k (fun i => f i j) + f k j)
    rw [ih, ← sumRange_add]

theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rw [eq_subNatNat a, eq_subNatNat b] at h1 h2 ⊢
  exact subNatNat_eq_of_eq (Nat.le_antisymm (le_of_subNatNat_le h1) (le_of_subNatNat_le h2))

theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

theorem int_ofNat_pow (a k : Nat) : Int.ofNat (a ^ k) = (Int.ofNat a) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Int.ofNat (a ^ k * a) = (Int.ofNat a) ^ k * Int.ofNat a
    rw [int_ofNat_mul, ih]

theorem int_ofNat_sub_of_le {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have ha : a = d + b := by rw [hd, Nat.add_comm]
  rw [ha, nat_add_sub_cancel d b]
  rw [← diffZero d, ← diffZero (d + b), ← diffZero b, subNatNat_sub]
  exact subNatNat_eq_of_eq (by rw [Nat.zero_add, Nat.add_zero])

theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (hmul : a * c ≤ b * c) : a ≤ b := by
  rw [int_mul_comm a c, int_mul_comm b c] at hmul
  exact int_le_of_mul_pos_left hc hmul

theorem int_lt_of_mul_pos_right {a b c : Int} (hc : 0 < c) (hmul : a * c < b * c) : a < b := by
  rw [int_mul_comm a c, int_mul_comm b c] at hmul
  exact int_lt_of_mul_pos_left hc hmul

theorem int_sub_eq_zero_iff {a b : Int} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (fun t => t + b) h
    rw [int_zero_add] at h1
    change a + -b + b = b at h1
    rw [int_add_assoc, int_add_comm (-b) b, int_add_neg_self, int_add_zero] at h1
    exact h1
  · intro h
    rw [h, int_sub_self]

theorem sumRange_single {m k : Nat} {f : Nat → Int} (hk : k < m)
    (hzero : ∀ i, i < m → i ≠ k → f i = 0) :
    sumRange m f = f k := by
  induction m with
  | zero => exact False.elim (Nat.not_lt.mpr (Nat.zero_le k) hk)
  | succ m' ih =>
    unfold sumRange
    cases Nat.lt_or_ge k m' with
    | inl hlt =>
      have hfm : f m' = 0 := hzero m' (Nat.lt_succ_self m') (fun heq =>
        Nat.not_lt.mpr (Nat.le_refl m') (heq ▸ hlt))
      rw [ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne), hfm, int_add_zero]
    | inr hge =>
      have hkm : k = m' := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      have hrest : sumRange m' f = 0 := by
        have h1 : sumRange m' f = sumRange m' (fun _ => 0) :=
          sumRange_congr fun i hi => hzero i (Nat.lt_succ_of_lt hi) (fun heq => by
            rw [heq, hkm] at hi
            exact Nat.not_lt.mpr (Nat.le_refl m') hi)
        rw [h1, sumRange_zero_fn]
      rw [hrest, int_zero_add, hkm]

end GF7Delsarte.IntArith
