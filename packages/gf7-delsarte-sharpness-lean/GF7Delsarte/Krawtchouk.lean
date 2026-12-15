/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs
public import GF7Delsarte.IntArith

@[expose] public section

/-!
# Krawtchouk Polynomial Identities and Fast Certified Reflection Bridge

Establishes:
1. Exact binomial identities and Krawtchouk boundary / Pascal recurrences for all `q, n, j, x : Nat`.
2. The exact Krawtchouk shortening identity
   `(j + 1) K_{j+1}^{(n+1,q)}(x) + (n + 1 - j) K_j^{(n+1,q)}(x) = q (n + 1 - x) K_j^{(n,q)}(x)`
   for all `1 ≤ q`, `x ≤ n + 1`, and `j : Nat`.
3. A verified pair-integer (`Z := Nat × Nat`) generating-product evaluator `krawtchoukRowZ`
   proved equal via `Int.subNatNat` to `krawtchouk q n j x` for every `q, n, x, j` (`x ≤ n`).

Zero external dependencies; literal `[]` axioms across every declaration.
-/

namespace GF7Delsarte

open IntArith

/-! ### Local Zero-Axiom `Nat` / `Int` Convenience Lemmas -/

private theorem int_ofNat_zero : Int.ofNat 0 = 0 := rfl

private theorem nat_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero =>
    rw [Nat.sub_zero]
    rfl
  | succ b' ih =>
    change ((a + 1) - (b' + 1)) - 1 = (a - b') - 1
    rw [ih]

private theorem nat_succ_sub {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have ha : a = d + b := by rw [hd, Nat.add_comm]
  have ha1 : a + 1 = (d + 1) + b := by
    rw [ha, Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]
  rw [ha1, nat_add_sub_cancel (d + 1) b, ha, nat_add_sub_cancel d b]

/-! ### Binomial Coefficient Identities -/

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change choose k 0 + choose k 1 = k + 1
    rw [choose_zero_right, ih, Nat.add_comm]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt.mpr (Nat.le_refl 0) h)
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt.mpr (Nat.zero_le _) h)
    | succ k' =>
      have hlt : n' < k' := Nat.lt_of_succ_lt_succ h
      change choose n' k' + choose n' (k' + 1) = 0
      rw [ih hlt, ih (Nat.lt_succ_of_lt hlt)]

theorem choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      change (k' + 2) * 0 = 1 * 0
      rw [Nat.mul_zero, Nat.mul_zero]
  | succ n' ih =>
    cases k with
    | zero =>
      rw [choose_zero_right, Nat.one_mul, Nat.mul_one, choose_one]
    | succ k' =>
      change (k' + 2) * (choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2)) =
        (n' + 2) * (choose n' k' + choose n' (k' + 1))
      rw [Nat.mul_add]
      have h1 : (k' + 2) * choose (n' + 1) (k' + 1) =
          choose (n' + 1) (k' + 1) + (n' + 1) * choose n' k' := by
        have hs : k' + 2 = 1 + (k' + 1) := by rw [Nat.add_comm 1 (k' + 1)]
        rw [hs, nat_add_mul, Nat.one_mul, ih k']
      have h2 : (k' + 2) * choose (n' + 1) (k' + 2) = (n' + 1) * choose n' (k' + 1) :=
        ih (k' + 1)
      rw [h1, h2, Nat.add_assoc, ← Nat.mul_add]
      have hc : choose n' k' + choose n' (k' + 1) = choose (n' + 1) (k' + 1) := rfl
      rw [hc]
      have hn : n' + 2 = 1 + (n' + 1) := by rw [Nat.add_comm 1 (n' + 1)]
      rw [hn, nat_add_mul 1 (n' + 1), Nat.one_mul]

theorem choose_mul_sub_self (n k : Nat) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  induction n generalizing k with
  | zero =>
    change (k + 1) * 0 = (0 - k) * choose 0 k
    rw [Nat.mul_zero, nat_sub_eq_zero_of_le (Nat.zero_le k), Nat.zero_mul]
  | succ n' ih =>
    rw [choose_succ_mul]
    cases k with
    | zero =>
      rw [choose_zero_right, choose_zero_right, Nat.sub_zero]
    | succ k' =>
      have hsub : (n' + 1) - (k' + 1) = n' - k' := nat_succ_sub_succ n' k'
      rw [hsub]
      change (n' + 1) * choose n' (k' + 1) = (n' - k') * (choose n' k' + choose n' (k' + 1))
      rw [Nat.mul_add, ← ih k']
      cases Nat.lt_or_ge n' k' with
      | inl hlt =>
        have h0 : choose n' (k' + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)
        rw [h0, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
      | inr hge =>
        rw [← nat_add_mul, Nat.add_comm (k' + 1) (n' - k')]
        have hsum : (n' - k') + (k' + 1) = n' + 1 := by
          rw [← Nat.add_assoc, nat_sub_add_cancel hge]
        rw [hsum]

theorem choose_mul_sub (n k : Nat) :
    (n + 1 - k) * choose (n + 1) k = (n + 1) * choose n k := by
  cases k with
  | zero =>
    rw [Nat.sub_zero, choose_zero_right, choose_zero_right]
  | succ k' =>
    have hsub : (n + 1) - (k' + 1) = n - k' := nat_succ_sub_succ n k'
    rw [hsub]
    change (n - k') * (choose n k' + choose n (k' + 1)) = (n + 1) * choose n (k' + 1)
    rw [Nat.mul_add, ← choose_mul_sub_self n k']
    cases Nat.lt_or_ge n k' with
    | inl hlt =>
      have h0 : choose n (k' + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)
      rw [h0, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    | inr hge =>
      rw [← nat_add_mul, Nat.add_comm (k' + 1) (n - k')]
      have hsum : (n - k') + (k' + 1) = n + 1 := by
        rw [← Nat.add_assoc, nat_sub_add_cancel hge]
      rw [hsum]

/-! ### Krawtchouk Boundary Values and Pascal Recurrences -/

theorem altSign_zero : altSign 0 = 1 := rfl

theorem altSign_succ (r : Nat) : altSign (r + 1) = -altSign r := rfl

theorem krawtchouk_zero_right (q n x : Nat) : krawtchouk q n 0 x = 1 := by
  unfold krawtchouk
  change (0 : Int) + altSign 0 * Int.ofNat ((q - 1) ^ (0 - 0) * choose x 0 * choose (n - x) (0 - 0)) = 1
  rw [int_zero_add, altSign_zero, int_one_mul]
  have h1 : (q - 1) ^ (0 - 0) * choose x 0 * choose (n - x) (0 - 0) = 1 := by
    rw [Nat.sub_self, choose_zero_right, choose_zero_right, Nat.mul_one, Nat.mul_one]
    rfl
  rw [h1]
  rfl

theorem krawtchouk_x_zero (q n j : Nat) :
    krawtchouk q n j 0 = Int.ofNat ((q - 1) ^ j * choose n j) := by
  unfold krawtchouk
  have hsingle := sumRange_single (m := j + 1) (k := 0)
    (f := fun r => altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose 0 r * choose (n - 0) (j - r)))
    (Nat.zero_lt_succ j) (by
      intro r _ hne
      cases r with
      | zero => exact False.elim (hne rfl)
      | succ r' =>
        rw [choose_zero_succ, Nat.mul_zero, Nat.zero_mul]
        exact int_mul_zero (altSign (r' + 1)))
  rw [hsingle, altSign_zero, int_one_mul, Nat.sub_zero, Nat.sub_zero, choose_zero_right, Nat.mul_one]

theorem krawtchouk_n_zero_succ (q j : Nat) : krawtchouk q 0 (j + 1) 0 = 0 := by
  rw [krawtchouk_x_zero, choose_zero_succ, Nat.mul_zero, int_ofNat_zero]

theorem krawtchouk_gt_n (q n j x : Nat) (hx : x ≤ n) (hj : n < j) :
    krawtchouk q n j x = 0 := by
  unfold krawtchouk
  have hzero :
      sumRange (j + 1) (fun r =>
        altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r))) =
      sumRange (j + 1) (fun _ => (0 : Int)) := by
    apply sumRange_congr
    intro r _
    cases Nat.lt_or_ge x r with
    | inl hxr =>
      rw [choose_eq_zero_of_lt hxr, Nat.mul_zero, Nat.zero_mul]
      exact int_mul_zero (altSign r)
    | inr hrx =>
      have hlt : n - x < j - r := by
        have h1 : (n - x) + x = n := nat_sub_add_cancel hx
        have h2 : n - x + r < j := by
          have hle : n - x + r ≤ n - x + x := Nat.add_le_add_left hrx (n - x)
          rw [h1] at hle
          exact Nat.lt_of_le_of_lt hle hj
        have h3 : r ≤ j := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hrx hx) hj)
        have h4 : (j - r) + r = j := nat_sub_add_cancel h3
        rw [← h4] at h2
        exact Nat.lt_of_add_lt_add_right h2
      rw [choose_eq_zero_of_lt hlt, Nat.mul_zero]
      exact int_mul_zero (altSign r)
  rw [hzero, sumRange_zero_fn]

theorem krawtchouk_pascal_same (q n j x : Nat) (hx : x ≤ n) :
    krawtchouk q (n + 1) (j + 1) x =
      krawtchouk q n (j + 1) x + Int.ofNat (q - 1) * krawtchouk q n j x := by
  have hnx : n + 1 - x = (n - x) + 1 := nat_succ_sub hx
  unfold krawtchouk
  change sumRange (j + 1) (fun r =>
      altSign r * Int.ofNat ((q - 1) ^ (j + 1 - r) * choose x r * choose (n + 1 - x) (j + 1 - r))) +
    altSign (j + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (j + 1)) * choose x (j + 1) * choose (n + 1 - x) (j + 1 - (j + 1))) =
    (sumRange (j + 1) (fun r =>
      altSign r * Int.ofNat ((q - 1) ^ (j + 1 - r) * choose x r * choose (n - x) (j + 1 - r))) +
    altSign (j + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (j + 1)) * choose x (j + 1) * choose (n - x) (j + 1 - (j + 1)))) +
    Int.ofNat (q - 1) * sumRange (j + 1) (fun r =>
      altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r)))
  have hlast :
      altSign (j + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (j + 1)) * choose x (j + 1) * choose (n + 1 - x) (j + 1 - (j + 1))) =
      altSign (j + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (j + 1)) * choose x (j + 1) * choose (n - x) (j + 1 - (j + 1))) := by
    rw [Nat.sub_self, choose_zero_right, choose_zero_right]
  have hsplit :
      sumRange (j + 1) (fun r =>
        altSign r * Int.ofNat ((q - 1) ^ (j + 1 - r) * choose x r * choose (n + 1 - x) (j + 1 - r))) =
      sumRange (j + 1) (fun r =>
        altSign r * Int.ofNat ((q - 1) ^ (j + 1 - r) * choose x r * choose (n - x) (j + 1 - r))) +
      Int.ofNat (q - 1) * sumRange (j + 1) (fun r =>
        altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r))) := by
    rw [← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro r hr
    have hrle : r ≤ j := Nat.le_of_lt_succ hr
    have hjr : j + 1 - r = (j - r) + 1 := nat_succ_sub hrle
    rw [hnx, hjr, choose_succ_succ, Nat.mul_add, int_ofNat_add, int_mul_add, int_add_comm]
    apply congrArg (fun t =>
      altSign r * Int.ofNat ((q - 1) ^ (j - r + 1) * choose x r * choose (n - x) (j - r + 1)) + t)
    rw [← int_mul_assoc, int_mul_comm (Int.ofNat (q - 1)) (altSign r), int_mul_assoc, ← int_ofNat_mul]
    apply congrArg (fun t => altSign r * Int.ofNat t)
    change ((q - 1) ^ (j - r) * (q - 1)) * choose x r * choose (n - x) (j - r) =
      (q - 1) * ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r))
    rw [Nat.mul_comm ((q - 1) ^ (j - r)) (q - 1), nat_mul_assoc (q - 1), nat_mul_assoc (q - 1)]
  rw [hlast, hsplit, int_add_assoc, int_add_comm (Int.ofNat (q - 1) * _), ← int_add_assoc]

theorem krawtchouk_pascal_shift (q n j x : Nat) (hx : x ≤ n) :
    krawtchouk q (n + 1) (j + 1) (x + 1) =
      krawtchouk q n (j + 1) x - krawtchouk q n j x := by
  have _ := hx
  have hnx : n + 1 - (x + 1) = n - x := nat_succ_sub_succ n x
  unfold krawtchouk
  rw [sumRange_succ_head (j + 1), sumRange_succ_head (j + 1)]
  have h0 :
      altSign 0 * Int.ofNat ((q - 1) ^ (j + 1 - 0) * choose (x + 1) 0 * choose (n + 1 - (x + 1)) (j + 1 - 0)) =
      altSign 0 * Int.ofNat ((q - 1) ^ (j + 1 - 0) * choose x 0 * choose (n - x) (j + 1 - 0)) := by
    rw [hnx, choose_zero_right, choose_zero_right]
  rw [h0]
  have htail :
      sumRange (j + 1) (fun r =>
        altSign (r + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (r + 1)) * choose (x + 1) (r + 1) * choose (n + 1 - (x + 1)) (j + 1 - (r + 1)))) =
      sumRange (j + 1) (fun r =>
        altSign (r + 1) * Int.ofNat ((q - 1) ^ (j + 1 - (r + 1)) * choose x (r + 1) * choose (n - x) (j + 1 - (r + 1)))) -
      sumRange (j + 1) (fun r =>
        altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r))) := by
    rw [← sumRange_sub]
    apply sumRange_congr
    intro r _
    have hjr : j + 1 - (r + 1) = j - r := nat_succ_sub_succ j r
    rw [hnx, hjr, choose_succ_succ, Nat.mul_add, nat_add_mul, int_ofNat_add, int_mul_add, int_add_comm]
    change altSign (r + 1) * Int.ofNat ((q - 1) ^ (j - r) * choose x (r + 1) * choose (n - x) (j - r)) +
        (-altSign r) * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r)) =
      altSign (r + 1) * Int.ofNat ((q - 1) ^ (j - r) * choose x (r + 1) * choose (n - x) (j - r)) +
        -(altSign r * Int.ofNat ((q - 1) ^ (j - r) * choose x r * choose (n - x) (j - r)))
    rw [int_neg_mul]
  rw [htail]
  change _ + (_ + -_) = (_ + _) + -_
  rw [int_add_assoc]

theorem krawtchouk_zero_and_boundary (q n j x : Nat) :
    krawtchouk q n 0 x = 1 ∧
    krawtchouk q n j 0 = Int.ofNat ((q - 1) ^ j * choose n j) ∧
    krawtchouk q 0 (j + 1) 0 = 0 ∧
    (x ≤ n →
      krawtchouk q (n + 1) (j + 1) x =
        krawtchouk q n (j + 1) x + Int.ofNat (q - 1) * krawtchouk q n j x ∧
      krawtchouk q (n + 1) (j + 1) (x + 1) =
        krawtchouk q n (j + 1) x - krawtchouk q n j x) :=
  ⟨krawtchouk_zero_right q n x, krawtchouk_x_zero q n j, krawtchouk_n_zero_succ q j,
   fun hx => ⟨krawtchouk_pascal_same q n j x hx, krawtchouk_pascal_shift q n j x hx⟩⟩

/-! ### Exact Krawtchouk Shortening Identity -/

private theorem krawtchouk_at_top (q n k : Nat) :
    krawtchouk q n k n = altSign k * Int.ofNat (choose n k) := by
  unfold krawtchouk
  have hsingle := sumRange_single (m := k + 1) (k := k)
    (f := fun r => altSign r * Int.ofNat ((q - 1) ^ (k - r) * choose n r * choose (n - n) (k - r)))
    (Nat.lt_succ_self k) (by
      intro r hr hne
      have hlt : r < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hne
      obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hlt
      have hsub : k - r = d + 1 := by
        have hk : k = (d + 1) + r := by
          rw [hd, Nat.add_comm]
          change d + (r + 1) = (d + 1) + r
          rw [← Nat.add_assoc, Nat.add_assoc d r 1, Nat.add_comm r 1, ← Nat.add_assoc]
        rw [hk, nat_add_sub_cancel (d + 1) r]
      rw [Nat.sub_self, hsub, choose_zero_succ, Nat.mul_zero]
      exact int_mul_zero (altSign r))
  rw [hsingle, Nat.sub_self, Nat.sub_self, choose_zero_right, Nat.mul_one]
  change altSign k * Int.ofNat (1 * choose n k) = altSign k * Int.ofNat (choose n k)
  rw [Nat.one_mul]

private theorem krawtchouk_shortening_x_le_n (q n j x : Nat)
    (hq : 1 ≤ q) (hx : x ≤ n) :
    Int.ofNat (j + 1) * krawtchouk q (n + 1) (j + 1) x +
    Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x =
    Int.ofNat (q * (n + 1 - x)) * krawtchouk q n j x := by
  have hqeq : q = (q - 1) + 1 := (nat_sub_add_cancel hq).symm
  have hnx : n + 1 - x = (n - x) + 1 := nat_succ_sub hx
  let m := q - 1
  let c := n - x
  let T : Nat → Int := fun r => altSign r * Int.ofNat (m ^ (j - r) * choose x r * choose c (j - r))
  -- Split `(j + 1) * K_{j+1}^{(n+1)}(x)` into Part B (`= m * (c + 1) * K_j^{(n)}(x)`) + Part A.
  have h1 :
      Int.ofNat (j + 1) * krawtchouk q (n + 1) (j + 1) x =
      Int.ofNat (m * (c + 1)) * sumRange (j + 1) T +
      sumRange (j + 1) (fun r =>
        -(altSign r * Int.ofNat (m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r)))) := by
    unfold krawtchouk
    rw [← sumRange_mul_left, sumRange_succ_head (j + 1)]
    -- Handle r = 0 term
    have h0 :
        Int.ofNat (j + 1) * (altSign 0 * Int.ofNat (m ^ (j + 1 - 0) * choose x 0 * choose (n + 1 - x) (j + 1 - 0))) =
        Int.ofNat (m * (c + 1)) * T 0 := by
      simp only [T]
      rw [altSign_zero, int_one_mul, int_one_mul, Nat.sub_zero, Nat.sub_zero, choose_zero_right,
          Nat.mul_one, Nat.mul_one, hnx, ← int_ofNat_mul, ← int_ofNat_mul]
      apply congrArg Int.ofNat
      change (j + 1) * (m ^ j * m * choose (c + 1) (j + 1)) = m * (c + 1) * (m ^ j * choose c j)
      rw [Nat.mul_comm (j + 1), nat_mul_assoc, Nat.mul_comm (choose (c + 1) (j + 1)) (j + 1),
          choose_succ_mul c j]
      rw [Nat.mul_comm (m ^ j) m, nat_mul_assoc, nat_mul_assoc]
      apply congrArg (fun t => m * t)
      rw [Nat.mul_comm (m ^ j) ((c + 1) * choose c j), nat_mul_assoc, Nat.mul_comm (choose c j) (m ^ j)]
    -- Handle tail r' = 0..j (corresponding to r = r' + 1)
    have htail :
        sumRange (j + 1) (fun r =>
          Int.ofNat (j + 1) * (altSign (r + 1) * Int.ofNat (m ^ (j + 1 - (r + 1)) * choose x (r + 1) * choose (n + 1 - x) (j + 1 - (r + 1))))) =
        sumRange (j + 1) (fun r =>
          altSign (r + 1) * Int.ofNat (m ^ (j - r) * choose x (r + 1) * ((j - r) * choose (c + 1) (j - r)))) +
        sumRange (j + 1) (fun r =>
          -(altSign r * Int.ofNat (m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r)))) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro r hr
      have hrle : r ≤ j := Nat.le_of_lt_succ hr
      have hjr : j + 1 - (r + 1) = j - r := nat_succ_sub_succ j r
      have hj_split : j + 1 = (j - r) + (r + 1) := by
        rw [← Nat.add_assoc, nat_sub_add_cancel hrle]
      rw [hjr, hnx, ← int_mul_assoc, int_mul_comm (Int.ofNat (j + 1)) (altSign (r + 1)), int_mul_assoc, ← int_ofNat_mul]
      rw [hj_split, nat_add_mul (j - r) (r + 1), int_ofNat_add, int_mul_add]
      have hpart1 :
          altSign (r + 1) * Int.ofNat ((j - r) * (m ^ (j - r) * choose x (r + 1) * choose (c + 1) (j - r))) =
          altSign (r + 1) * Int.ofNat (m ^ (j - r) * choose x (r + 1) * ((j - r) * choose (c + 1) (j - r))) := by
        apply congrArg (fun t => altSign (r + 1) * Int.ofNat t)
        rw [Nat.mul_comm (j - r), nat_mul_assoc, Nat.mul_comm (choose (c + 1) (j - r)) (j - r)]
      have hpart2 :
          altSign (r + 1) * Int.ofNat ((r + 1) * (m ^ (j - r) * choose x (r + 1) * choose (c + 1) (j - r))) =
          -(altSign r * Int.ofNat (m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r))) := by
        rw [altSign_succ, int_neg_mul]
        apply congrArg (fun t => -(altSign r * Int.ofNat t))
        rw [Nat.mul_comm (r + 1), nat_mul_assoc (m ^ (j - r) * choose x (r + 1)),
            Nat.mul_comm (choose (c + 1) (j - r)) (r + 1), ← nat_mul_assoc,
            nat_mul_assoc (m ^ (j - r)), Nat.mul_comm (choose x (r + 1)) (r + 1),
            choose_mul_sub_self x r]
      rw [hpart1, hpart2]
    -- Show Part B tail matches `Int.ofNat (m * (c + 1)) * sumRange j (fun r => T (r + 1))`
    have hB_tail :
        sumRange (j + 1) (fun r =>
          altSign (r + 1) * Int.ofNat (m ^ (j - r) * choose x (r + 1) * ((j - r) * choose (c + 1) (j - r)))) =
        Int.ofNat (m * (c + 1)) * sumRange j (fun r => T (r + 1)) := by
      change sumRange j (fun r =>
          altSign (r + 1) * Int.ofNat (m ^ (j - r) * choose x (r + 1) * ((j - r) * choose (c + 1) (j - r)))) +
        altSign (j + 1) * Int.ofNat (m ^ (j - j) * choose x (j + 1) * ((j - j) * choose (c + 1) (j - j))) =
        Int.ofNat (m * (c + 1)) * sumRange j (fun r => T (r + 1))
      rw [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, int_ofNat_zero, int_mul_zero, int_add_zero, ← sumRange_mul_left]
      apply sumRange_congr
      intro r hr
      have hr1 : r + 1 ≤ j := hr
      have hjr : j - r = (j - (r + 1)) + 1 := by
        have h1 : j - (r + 1) + (r + 1) = j := nat_sub_add_cancel hr1
        have h2 : ((j - (r + 1)) + 1) + r = j := by
          rw [Nat.add_assoc (j - (r + 1)) 1 r, Nat.add_comm 1 r]
          exact h1
        exact (congrArg (fun t => t - r) h2.symm).trans (nat_add_sub_cancel ((j - (r + 1)) + 1) r)
      simp only [T]
      rw [← int_mul_assoc, int_mul_comm (Int.ofNat (m * (c + 1))) (altSign (r + 1)), int_mul_assoc, ← int_ofNat_mul]
      apply congrArg (fun t => altSign (r + 1) * Int.ofNat t)
      rw [hjr, choose_succ_mul c (j - (r + 1))]
      change m ^ (j - (r + 1)) * m * choose x (r + 1) * ((c + 1) * choose c (j - (r + 1))) =
        m * (c + 1) * (m ^ (j - (r + 1)) * choose x (r + 1) * choose c (j - (r + 1)))
      rw [Nat.mul_comm (m ^ (j - (r + 1))) m, nat_mul_assoc m, nat_mul_assoc m,
          nat_mul_assoc m (c + 1)]
      apply congrArg (fun t => m * t)
      rw [Nat.mul_comm (m ^ (j - (r + 1)) * choose x (r + 1)) ((c + 1) * choose c (j - (r + 1))),
          nat_mul_assoc (c + 1), Nat.mul_comm (choose c (j - (r + 1)))]
    rw [h0, htail, hB_tail, ← int_add_assoc, ← int_mul_add, ← sumRange_succ_head j T]
  -- Combine Part A with `(n + 1 - j) * K_j^{(n+1)}(x)` to get `(c + 1) * K_j^{(n)}(x)`.
  have h2 :
      sumRange (j + 1) (fun r =>
        -(altSign r * Int.ofNat (m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r)))) +
      Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x =
      Int.ofNat (c + 1) * sumRange (j + 1) T := by
    unfold krawtchouk
    rw [← sumRange_mul_left, ← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro r hr
    have hrle : r ≤ j := Nat.le_of_lt_succ hr
    simp only [T]
    rw [hnx]
    cases Nat.lt_or_ge x r with
    | inl hxr =>
      rw [choose_eq_zero_of_lt hxr, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul,
          int_ofNat_zero, int_mul_zero, int_neg_zero, int_mul_zero, int_mul_zero, int_add_zero]
    | inr hrx =>
      cases Nat.lt_or_ge (c + 1) (j - r) with
      | inl hcj =>
        have hcj0 : choose (c + 1) (j - r) = 0 := choose_eq_zero_of_lt hcj
        have hcj1 : choose c (j - r) = 0 := choose_eq_zero_of_lt (Nat.lt_trans (Nat.lt_succ_self c) hcj)
        rw [hcj0, hcj1, Nat.mul_zero, Nat.mul_zero, int_ofNat_zero, int_mul_zero, int_neg_zero,
            int_mul_zero, int_mul_zero, int_add_zero]
      | inr hle1 =>
        have hcoef : n + 1 - j = (c + 1 - (j - r)) + (x - r) := by
          have hxr' : (x - r) + r = x := nat_sub_add_cancel hrx
          have hcx : c + x = n := nat_sub_add_cancel hx
          have hjr' : (j - r) + r = j := nat_sub_add_cancel hrle
          have hcj' : (c + 1 - (j - r)) + (j - r) = c + 1 := nat_sub_add_cancel hle1
          have htot : ((c + 1 - (j - r)) + (x - r)) + j = n + 1 := by
            have hs : ((c + 1 - (j - r)) + (x - r)) + j = ((c + 1 - (j - r)) + (x - r)) + ((j - r) + r) :=
              congrArg (fun t => ((c + 1 - (j - r)) + (x - r)) + t) hjr'.symm
            rw [hs, ← Nat.add_assoc ((c + 1 - (j - r)) + (x - r)) (j - r) r,
                Nat.add_assoc (c + 1 - (j - r)) (x - r) (j - r),
                Nat.add_comm (x - r) (j - r), ← Nat.add_assoc (c + 1 - (j - r)) (j - r) (x - r),
                hcj', Nat.add_assoc (c + 1) (x - r) r, hxr',
                Nat.add_assoc c 1 x, Nat.add_comm 1 x, ← Nat.add_assoc c x 1, hcx]
          rw [← htot, nat_add_sub_cancel ((c + 1 - (j - r)) + (x - r)) j]
        rw [← int_mul_assoc, int_mul_comm (Int.ofNat (n + 1 - j)) (altSign r), int_mul_assoc,
            ← int_ofNat_mul, hcoef, nat_add_mul (c + 1 - (j - r)) (x - r), int_ofNat_add, int_mul_add]
        have hcancel :
            -(altSign r * Int.ofNat (m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r))) +
            (altSign r * Int.ofNat ((c + 1 - (j - r)) * (m ^ (j - r) * choose x r * choose (c + 1) (j - r))) +
             altSign r * Int.ofNat ((x - r) * (m ^ (j - r) * choose x r * choose (c + 1) (j - r)))) =
            altSign r * Int.ofNat ((c + 1 - (j - r)) * (m ^ (j - r) * choose x r * choose (c + 1) (j - r))) := by
          have heq :
              m ^ (j - r) * ((x - r) * choose x r) * choose (c + 1) (j - r) =
              (x - r) * (m ^ (j - r) * choose x r * choose (c + 1) (j - r)) := by
            rw [← nat_mul_assoc (m ^ (j - r)), Nat.mul_comm (m ^ (j - r)) (x - r),
                nat_mul_assoc (x - r), nat_mul_assoc (x - r)]
          rw [heq, int_add_comm (altSign r * Int.ofNat ((c + 1 - (j - r)) * _)),
              ← int_add_assoc, int_add_comm (-(altSign r * _)), int_add_neg_self, int_zero_add]
        rw [hcancel, ← int_mul_assoc, int_mul_comm (Int.ofNat (c + 1)) (altSign r), int_mul_assoc,
            ← int_ofNat_mul]
        apply congrArg (fun t => altSign r * Int.ofNat t)
        rw [Nat.mul_comm (c + 1 - (j - r)), nat_mul_assoc,
            Nat.mul_comm (choose (c + 1) (j - r)) (c + 1 - (j - r)),
            choose_mul_sub c (j - r),
            Nat.mul_comm (c + 1), nat_mul_assoc, Nat.mul_comm (choose c (j - r)) (c + 1),
            ← nat_mul_assoc (m ^ (j - r)), Nat.mul_comm (m ^ (j - r) * choose x r) ((c + 1) * choose c (j - r)),
            nat_mul_assoc (c + 1), Nat.mul_comm (choose c (j - r))]
  rw [h1, int_add_assoc, h2, ← int_add_mul, ← int_ofNat_add]
  have hmc : m * (c + 1) + (c + 1) = q * (n + 1 - x) := by
    rw [hnx, hqeq, nat_add_mul, Nat.one_mul]
  rw [hmc]
  rfl

theorem krawtchouk_shortening_identity (q n j x : Nat) (hq : 1 ≤ q) (hx : x ≤ n + 1) :
    Int.ofNat (j + 1) * krawtchouk q (n + 1) (j + 1) x +
    Int.ofNat (n + 1 - j) * krawtchouk q (n + 1) j x =
    Int.ofNat (q * (n + 1 - x)) * krawtchouk q n j x := by
  cases Nat.lt_or_ge x (n + 1) with
  | inl hlt =>
    have hxle : x ≤ n := Nat.le_of_lt_succ hlt
    cases Nat.lt_or_ge n j with
    | inl hnj =>
      rw [krawtchouk_gt_n q n j x hxle hnj, int_mul_zero]
      rw [krawtchouk_gt_n q (n + 1) (j + 1) x hx (Nat.succ_lt_succ hnj), int_mul_zero, int_zero_add]
      cases Nat.lt_or_ge (n + 1) j with
      | inl hn1j =>
        rw [krawtchouk_gt_n q (n + 1) j x hx hn1j, int_mul_zero]
      | inr hjn1 =>
        have hjeq : j = n + 1 := Nat.le_antisymm hjn1 hnj
        rw [hjeq, Nat.sub_self, int_ofNat_zero, int_zero_mul]
    | inr _ =>
      exact krawtchouk_shortening_x_le_n q n j x hq hxle
  | inr hge =>
    have hxeq : x = n + 1 := Nat.le_antisymm hx hge
    rw [hxeq, Nat.sub_self, Nat.mul_zero, int_ofNat_zero, int_zero_mul,
        krawtchouk_at_top q (n + 1) (j + 1), krawtchouk_at_top q (n + 1) j,
        altSign_succ, int_neg_mul, int_mul_neg,
        ← int_mul_assoc (Int.ofNat (j + 1)), int_mul_comm (Int.ofNat (j + 1)) (altSign j),
        int_mul_assoc, ← int_ofNat_mul,
        ← int_mul_assoc (Int.ofNat (n + 1 - j)), int_mul_comm (Int.ofNat (n + 1 - j)) (altSign j),
        int_mul_assoc, ← int_ofNat_mul,
        choose_mul_sub_self (n + 1) j, int_add_comm, int_add_neg_self]

/-! ### Verified Fast Pair-Integer (`Z := Nat × Nat`) Krawtchouk Reflection Engine -/

/-- Signed integer represented as a difference of two GMP-accelerated naturals `p - n`. -/
abbrev Z := Nat × Nat

def zToInt (z : Z) : Int := Int.subNatNat z.1 z.2

def zZero : Z := (0, 0)
def zOne : Z := (1, 0)
def zOfNat (k : Nat) : Z := (k, 0)
def zAdd (a b : Z) : Z := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def zNeg (a : Z) : Z := (a.2, a.1)
def zSub (a b : Z) : Z := (Nat.add a.1 b.2, Nat.add a.2 b.1)
def zScaleNat (c : Nat) (a : Z) : Z := (Nat.mul c a.1, Nat.mul c a.2)
def zMul (a b : Z) : Z := (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))

/-- Canonical cancellation reducing `(p, n)` to `(p - n, 0)` or `(0, n - p)` via `Nat.sub`. -/
def zReduce (a : Z) : Z :=
  match Nat.sub a.2 a.1 with
  | 0 => (Nat.sub a.1 a.2, 0)
  | k + 1 => (0, k + 1)

def zNonnegB (a : Z) : Bool :=
  match Nat.sub a.2 a.1 with
  | 0 => true
  | _ + 1 => false

def zNonposB (a : Z) : Bool :=
  match Nat.sub a.1 a.2 with
  | 0 => true
  | _ + 1 => false

def zEqB (a b : Z) : Bool :=
  match Nat.sub (Nat.add a.1 b.2) (Nat.add b.1 a.2), Nat.sub (Nat.add b.1 a.2) (Nat.add a.1 b.2) with
  | 0, 0 => true
  | _, _ => false

theorem zToInt_zero : zToInt zZero = 0 := rfl
theorem zToInt_one : zToInt zOne = 1 := rfl
theorem zToInt_ofNat (k : Nat) : zToInt (zOfNat k) = Int.ofNat k := diffZero k
theorem zToInt_add (a b : Z) : zToInt (zAdd a b) = zToInt a + zToInt b := (subNatNat_add a.1 a.2 b.1 b.2).symm
theorem zToInt_neg (a : Z) : zToInt (zNeg a) = -zToInt a := (subNatNat_neg a.1 a.2).symm
theorem zToInt_sub (a b : Z) : zToInt (zSub a b) = zToInt a - zToInt b := (subNatNat_sub a.1 a.2 b.1 b.2).symm

theorem zToInt_scaleNat (c : Nat) (a : Z) : zToInt (zScaleNat c a) = Int.ofNat c * zToInt a :=
  (ofNat_mul_subNatNat c a.1 a.2).symm

theorem zToInt_mul (a b : Z) : zToInt (zMul a b) = zToInt a * zToInt b :=
  (subNatNat_mul a.1 a.2 b.1 b.2).symm

theorem zToInt_reduce (a : Z) : zToInt (zReduce a) = zToInt a := by
  unfold zReduce zToInt
  cases h : Nat.sub a.2 a.1 with
  | zero =>
    have hle : a.2 ≤ a.1 := Nat.le_of_sub_eq_zero h
    apply subNatNat_eq_of_eq
    change (a.1 - a.2) + a.2 = a.1 + 0
    rw [nat_sub_add_cancel hle, Nat.add_zero]
  | succ k =>
    have hlt : a.1 < a.2 := by
      cases Nat.lt_or_ge a.1 a.2 with
      | inl hlt => exact hlt
      | inr hge =>
        have h0 : Nat.sub a.2 a.1 = 0 := nat_sub_eq_zero_of_le hge
        rw [h0] at h
        exact Nat.noConfusion h
    have hle : a.1 ≤ a.2 := Nat.le_of_lt hlt
    apply subNatNat_eq_of_eq
    change 0 + a.2 = a.1 + (k + 1)
    have hsub : a.2 - a.1 = k + 1 := h
    rw [Nat.zero_add, ← hsub, Nat.add_comm a.1 (a.2 - a.1), nat_sub_add_cancel hle]

theorem zToInt_nonneg_of_b {a : Z} (h : zNonnegB a = true) : 0 ≤ zToInt a := by
  unfold zNonnegB at h
  cases hsub : Nat.sub a.2 a.1 with
  | zero =>
    have hle : a.2 ≤ a.1 := Nat.le_of_sub_eq_zero hsub
    rw [show (0 : Int) = Int.subNatNat 0 0 from rfl]
    apply subNatNat_le_of_le
    rw [Nat.zero_add, Nat.add_zero]
    exact hle
  | succ k =>
    rw [hsub] at h
    exact Bool.noConfusion h

theorem zToInt_nonpos_of_b {a : Z} (h : zNonposB a = true) : zToInt a ≤ 0 := by
  unfold zNonposB at h
  cases hsub : Nat.sub a.1 a.2 with
  | zero =>
    have hle : a.1 ≤ a.2 := Nat.le_of_sub_eq_zero hsub
    rw [show (0 : Int) = Int.subNatNat 0 0 from rfl]
    apply subNatNat_le_of_le
    rw [Nat.add_zero, Nat.zero_add]
    exact hle
  | succ k =>
    rw [hsub] at h
    exact Bool.noConfusion h

theorem zToInt_eq_of_b {a b : Z} (h : zEqB a b = true) : zToInt a = zToInt b := by
  unfold zEqB at h
  cases h1 : Nat.sub (Nat.add a.1 b.2) (Nat.add b.1 a.2) with
  | zero =>
    cases h2 : Nat.sub (Nat.add b.1 a.2) (Nat.add a.1 b.2) with
    | zero =>
      exact subNatNat_eq_of_eq (Nat.le_antisymm (Nat.le_of_sub_eq_zero h1) (Nat.le_of_sub_eq_zero h2))
    | succ k =>
      rw [h1, h2] at h
      exact Bool.noConfusion h
  | succ k =>
    rw [h1] at h
    exact Bool.noConfusion h

/-- Coefficient lookup in a `List Z` polynomial (zero-padded beyond the list end). -/
def coeffZ : List Z → Nat → Z
  | [], _ => zZero
  | c :: _, 0 => c
  | _ :: cs, j + 1 => coeffZ cs j

def mulOnePlusMTZAux (m : Nat) (prev : Z) : List Z → List Z
  | [] => [zScaleNat m prev]
  | c :: cs => zAdd c (zScaleNat m prev) :: mulOnePlusMTZAux m c cs

def mulOnePlusMTZ (m : Nat) (p : List Z) : List Z :=
  mulOnePlusMTZAux m zZero p

def mulOneMinusTZAux (prev : Z) : List Z → List Z
  | [] => [zNeg prev]
  | c :: cs => zSub c prev :: mulOneMinusTZAux c cs

def mulOneMinusTZ (p : List Z) : List Z :=
  mulOneMinusTZAux zZero p

private theorem coeffZ_mulOnePlusMTZAux (m : Nat) (prev : Z) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulOnePlusMTZAux m prev p) j) =
      zToInt (coeffZ p j) + Int.ofNat m * (match j with | 0 => zToInt prev | k + 1 => zToInt (coeffZ p k)) := by
  induction p generalizing prev j with
  | nil =>
    cases j with
    | zero =>
      change zToInt (zScaleNat m prev) = zToInt zZero + Int.ofNat m * zToInt prev
      rw [zToInt_scaleNat, zToInt_zero, int_zero_add]
    | succ k =>
      change zToInt zZero = zToInt zZero + Int.ofNat m * zToInt zZero
      rw [zToInt_zero, int_mul_zero, int_add_zero]
  | cons c cs ih =>
    cases j with
    | zero =>
      change zToInt (zAdd c (zScaleNat m prev)) = zToInt c + Int.ofNat m * zToInt prev
      rw [zToInt_add, zToInt_scaleNat]
    | succ k =>
      change zToInt (coeffZ (mulOnePlusMTZAux m c cs) k) =
        zToInt (coeffZ cs k) + Int.ofNat m * zToInt (coeffZ (c :: cs) k)
      rw [ih c k]
      cases k with
      | zero => rfl
      | succ k' => rfl

private theorem coeffZ_mulOneMinusTZAux (prev : Z) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulOneMinusTZAux prev p) j) =
      zToInt (coeffZ p j) - (match j with | 0 => zToInt prev | k + 1 => zToInt (coeffZ p k)) := by
  induction p generalizing prev j with
  | nil =>
    cases j with
    | zero =>
      change zToInt (zNeg prev) = zToInt zZero - zToInt prev
      rw [zToInt_neg, zToInt_zero, int_zero_sub]
    | succ k =>
      change zToInt zZero = zToInt zZero - zToInt zZero
      rw [zToInt_zero, int_sub_zero]
  | cons c cs ih =>
    cases j with
    | zero =>
      change zToInt (zSub c prev) = zToInt c - zToInt prev
      rw [zToInt_sub]
    | succ k =>
      change zToInt (coeffZ (mulOneMinusTZAux c cs) k) =
        zToInt (coeffZ cs k) - zToInt (coeffZ (c :: cs) k)
      rw [ih c k]
      cases k with
      | zero => rfl
      | succ k' => rfl

theorem coeffZ_mulOnePlusMTZ_zero (m : Nat) (p : List Z) :
    zToInt (coeffZ (mulOnePlusMTZ m p) 0) = zToInt (coeffZ p 0) := by
  unfold mulOnePlusMTZ
  rw [coeffZ_mulOnePlusMTZAux, zToInt_zero, int_mul_zero, int_add_zero]

theorem coeffZ_mulOnePlusMTZ_succ (m : Nat) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulOnePlusMTZ m p) (j + 1)) =
      zToInt (coeffZ p (j + 1)) + Int.ofNat m * zToInt (coeffZ p j) :=
  coeffZ_mulOnePlusMTZAux m zZero p (j + 1)

theorem coeffZ_mulOneMinusTZ_zero (p : List Z) :
    zToInt (coeffZ (mulOneMinusTZ p) 0) = zToInt (coeffZ p 0) := by
  unfold mulOneMinusTZ
  rw [coeffZ_mulOneMinusTZAux, zToInt_zero, int_sub_zero]

theorem coeffZ_mulOneMinusTZ_succ (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulOneMinusTZ p) (j + 1)) =
      zToInt (coeffZ p (j + 1)) - zToInt (coeffZ p j) :=
  coeffZ_mulOneMinusTZAux zZero p (j + 1)

def mulTwoPlusZAux (m : Nat) (p1 p2 : Z) : List Z → List Z
  | [] => [zAdd (zScaleNat (Nat.mul 2 m) p1) (zScaleNat (Nat.mul m m) p2), zScaleNat (Nat.mul m m) p1]
  | c :: cs => zAdd (zAdd c (zScaleNat (Nat.mul 2 m) p1)) (zScaleNat (Nat.mul m m) p2) :: mulTwoPlusZAux m c p1 cs

def mulTwoPlusZ (m : Nat) (p : List Z) : List Z :=
  mulTwoPlusZAux m zZero zZero p

def mulTwoMinusZAux (p1 p2 : Z) : List Z → List Z
  | [] => [zSub p2 (zScaleNat 2 p1), p1]
  | c :: cs => zSub (zAdd c p2) (zScaleNat 2 p1) :: mulTwoMinusZAux c p1 cs

def mulTwoMinusZ (p : List Z) : List Z :=
  mulTwoMinusZAux zZero zZero p

private theorem coeffZ_mulTwoPlusZAux (m : Nat) (p1 p2 : Z) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulTwoPlusZAux m p1 p2 p) j) =
      zToInt (coeffZ p j) +
        Int.ofNat (2 * m) * (match j with | 0 => zToInt p1 | k + 1 => zToInt (coeffZ p k)) +
        Int.ofNat (m * m) * (match j with | 0 => zToInt p2 | 1 => zToInt p1 | k + 2 => zToInt (coeffZ p k)) := by
  induction p generalizing p1 p2 j with
  | nil =>
    cases j with
    | zero =>
      change zToInt (zAdd (zScaleNat (2 * m) p1) (zScaleNat (m * m) p2)) =
        zToInt zZero + Int.ofNat (2 * m) * zToInt p1 + Int.ofNat (m * m) * zToInt p2
      rw [zToInt_add, zToInt_scaleNat, zToInt_scaleNat, zToInt_zero, int_zero_add]
    | succ k =>
      cases k with
      | zero =>
        change zToInt (zScaleNat (m * m) p1) =
          zToInt zZero + Int.ofNat (2 * m) * zToInt zZero + Int.ofNat (m * m) * zToInt p1
        rw [zToInt_scaleNat, zToInt_zero, int_mul_zero, int_add_zero, int_zero_add]
      | succ k' =>
        change zToInt zZero =
          zToInt zZero + Int.ofNat (2 * m) * zToInt zZero + Int.ofNat (m * m) * zToInt zZero
        rw [zToInt_zero, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]
  | cons c cs ih =>
    cases j with
    | zero =>
      change zToInt (zAdd (zAdd c (zScaleNat (2 * m) p1)) (zScaleNat (m * m) p2)) =
        zToInt c + Int.ofNat (2 * m) * zToInt p1 + Int.ofNat (m * m) * zToInt p2
      rw [zToInt_add, zToInt_add, zToInt_scaleNat, zToInt_scaleNat]
    | succ k =>
      change zToInt (coeffZ (mulTwoPlusZAux m c p1 cs) k) = _
      rw [ih c p1 k]
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ _ => rfl

private theorem coeffZ_mulTwoMinusZAux (p1 p2 : Z) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulTwoMinusZAux p1 p2 p) j) =
      zToInt (coeffZ p j) +
        (match j with | 0 => zToInt p2 | 1 => zToInt p1 | k + 2 => zToInt (coeffZ p k)) -
        Int.ofNat 2 * (match j with | 0 => zToInt p1 | k + 1 => zToInt (coeffZ p k)) := by
  induction p generalizing p1 p2 j with
  | nil =>
    cases j with
    | zero =>
      change zToInt (zSub p2 (zScaleNat 2 p1)) =
        zToInt zZero + zToInt p2 - Int.ofNat 2 * zToInt p1
      rw [zToInt_sub, zToInt_scaleNat, zToInt_zero, int_zero_add]
    | succ k =>
      cases k with
      | zero =>
        change zToInt p1 =
          zToInt zZero + zToInt p1 - Int.ofNat 2 * zToInt zZero
        rw [zToInt_zero, int_zero_add, int_mul_zero, int_sub_zero]
      | succ k' =>
        change zToInt zZero = zToInt zZero + zToInt zZero - Int.ofNat 2 * zToInt zZero
        rw [zToInt_zero, int_add_zero, int_mul_zero, int_sub_zero]
  | cons c cs ih =>
    cases j with
    | zero =>
      change zToInt (zSub (zAdd c p2) (zScaleNat 2 p1)) =
        zToInt c + zToInt p2 - Int.ofNat 2 * zToInt p1
      rw [zToInt_sub, zToInt_add, zToInt_scaleNat]
    | succ k =>
      change zToInt (coeffZ (mulTwoMinusZAux c p1 cs) k) = _
      rw [ih c p1 k]
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ _ => rfl

private theorem coeffZ_mulTwoPlusZ_zero (m : Nat) (p : List Z) :
    zToInt (coeffZ (mulTwoPlusZ m p) 0) = zToInt (coeffZ p 0) := by
  unfold mulTwoPlusZ
  rw [coeffZ_mulTwoPlusZAux, zToInt_zero, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]

private theorem coeffZ_mulTwoPlusZ_one (m : Nat) (p : List Z) :
    zToInt (coeffZ (mulTwoPlusZ m p) 1) =
      zToInt (coeffZ p 1) + Int.ofNat (2 * m) * zToInt (coeffZ p 0) := by
  unfold mulTwoPlusZ
  rw [coeffZ_mulTwoPlusZAux]
  change zToInt (coeffZ p 1) + Int.ofNat (2 * m) * zToInt (coeffZ p 0) + Int.ofNat (m * m) * zToInt zZero = _
  rw [zToInt_zero, int_mul_zero, int_add_zero]

private theorem coeffZ_mulTwoPlusZ_succ2 (m : Nat) (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulTwoPlusZ m p) (j + 2)) =
      zToInt (coeffZ p (j + 2)) + Int.ofNat (2 * m) * zToInt (coeffZ p (j + 1)) +
        Int.ofNat (m * m) * zToInt (coeffZ p j) :=
  coeffZ_mulTwoPlusZAux m zZero zZero p (j + 2)

private theorem coeffZ_mulTwoMinusZ_zero (p : List Z) :
    zToInt (coeffZ (mulTwoMinusZ p) 0) = zToInt (coeffZ p 0) := by
  unfold mulTwoMinusZ
  rw [coeffZ_mulTwoMinusZAux, zToInt_zero, int_add_zero, int_mul_zero, int_sub_zero]

private theorem coeffZ_mulTwoMinusZ_one (p : List Z) :
    zToInt (coeffZ (mulTwoMinusZ p) 1) =
      zToInt (coeffZ p 1) - Int.ofNat 2 * zToInt (coeffZ p 0) := by
  unfold mulTwoMinusZ
  rw [coeffZ_mulTwoMinusZAux]
  change zToInt (coeffZ p 1) + zToInt zZero - Int.ofNat 2 * zToInt (coeffZ p 0) = _
  rw [zToInt_zero, int_add_zero]

private theorem coeffZ_mulTwoMinusZ_succ2 (p : List Z) (j : Nat) :
    zToInt (coeffZ (mulTwoMinusZ p) (j + 2)) =
      zToInt (coeffZ p (j + 2)) + zToInt (coeffZ p j) - Int.ofNat 2 * zToInt (coeffZ p (j + 1)) :=
  coeffZ_mulTwoMinusZAux zZero zZero p (j + 2)

private theorem int_two_mul (x : Int) : Int.ofNat 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [int_add_mul, int_one_mul]

private theorem int_two_step_plus (m a b c : Int) :
    (a + m * b) + m * (b + m * c) = a + (m + m) * b + (m * m) * c := by
  rw [int_mul_add, int_add_mul, ← int_mul_assoc m m c, int_add_assoc a, ← int_add_assoc (m * b),
      ← int_add_assoc a]

private theorem int_two_step_minus (a b c : Int) :
    (a - b) - (b - c) = a + c - (b + b) := by
  change (a + -b) + -(b + -c) = (a + c) + -(b + b)
  rw [int_neg_add, int_neg_neg, int_neg_add, int_add_assoc a (-b), int_add_comm (-b) (-b + c),
      int_add_assoc (-b) c (-b), int_add_comm c (-b), ← int_add_assoc (-b) (-b) c,
      int_add_comm (-b + -b) c, ← int_add_assoc a c]

/-- Fast certified row evaluator `[K_0^{(n,q)}(x), ..., K_n^{(n,q)}(x)]` via 2-step Pascal product. -/
def krawtchoukRowZ (q : Nat) : Nat → Nat → List Z
  | 0, _ => [zOne]
  | 1, 0 => mulOnePlusMTZ (q - 1) [zOne]
  | 1, _ + 1 => mulOneMinusTZ [zOne]
  | n + 2, 0 => mulTwoPlusZ (q - 1) (krawtchoukRowZ q n 0)
  | n + 2, 1 => mulOneMinusTZ (mulOnePlusMTZ (q - 1) (krawtchoukRowZ q n 0))
  | n + 2, x + 2 => mulTwoMinusZ (krawtchoukRowZ q n x)

private theorem krawtchoukRowZ_coeff_eq_aux (q : Nat) :
    ∀ (n : Nat),
      (∀ (x j : Nat), x ≤ n → zToInt (coeffZ (krawtchoukRowZ q n x) j) = krawtchouk q n j x) ∧
      (∀ (x j : Nat), x ≤ n + 1 → zToInt (coeffZ (krawtchoukRowZ q (n + 1) x) j) = krawtchouk q (n + 1) j x) := by
  intro n
  induction n with
  | zero =>
    have h0 : ∀ (x j : Nat), x ≤ 0 → zToInt (coeffZ (krawtchoukRowZ q 0 x) j) = krawtchouk q 0 j x := by
      intro x j hx
      have hx0 : x = 0 := Nat.le_antisymm hx (Nat.zero_le x)
      rw [hx0]
      cases j with
      | zero => exact (krawtchouk_zero_right q 0 0).symm
      | succ j' =>
        change zToInt zZero = krawtchouk q 0 (j' + 1) 0
        rw [zToInt_zero, krawtchouk_n_zero_succ]
    have h0' : ∀ j, zToInt (coeffZ [zOne] j) = krawtchouk q 0 j 0 :=
      fun j => h0 0 j (Nat.zero_le 0)
    refine ⟨h0, ?_⟩
    intro x j hx
    cases x with
    | zero =>
      cases j with
      | zero =>
        change zToInt (coeffZ (mulOnePlusMTZ (q - 1) [zOne]) 0) = krawtchouk q 1 0 0
        rw [coeffZ_mulOnePlusMTZ_zero, h0' 0, krawtchouk_zero_right, krawtchouk_zero_right]
      | succ j' =>
        change zToInt (coeffZ (mulOnePlusMTZ (q - 1) [zOne]) (j' + 1)) = krawtchouk q 1 (j' + 1) 0
        rw [coeffZ_mulOnePlusMTZ_succ, h0' (j' + 1), h0' j',
            krawtchouk_pascal_same q 0 j' 0 (Nat.zero_le 0)]
    | succ x' =>
      have hx' : x' = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ hx) (Nat.zero_le x')
      rw [hx']
      cases j with
      | zero =>
        change zToInt (coeffZ (mulOneMinusTZ [zOne]) 0) = krawtchouk q 1 0 1
        rw [coeffZ_mulOneMinusTZ_zero, h0' 0, krawtchouk_zero_right, krawtchouk_zero_right]
      | succ j' =>
        change zToInt (coeffZ (mulOneMinusTZ [zOne]) (j' + 1)) = krawtchouk q 1 (j' + 1) 1
        rw [coeffZ_mulOneMinusTZ_succ, h0' (j' + 1), h0' j',
            krawtchouk_pascal_shift q 0 j' 0 (Nat.zero_le 0)]
  | succ n' ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    intro x j hx
    cases x with
    | zero =>
      change zToInt (coeffZ (mulTwoPlusZ (q - 1) (krawtchoukRowZ q n' 0)) j) = krawtchouk q (n' + 2) j 0
      cases j with
      | zero =>
        rw [coeffZ_mulTwoPlusZ_zero, ih0 0 0 (Nat.zero_le n'), krawtchouk_zero_right, krawtchouk_zero_right]
      | succ j1 =>
        cases j1 with
        | zero =>
          rw [coeffZ_mulTwoPlusZ_one, ih0 0 1 (Nat.zero_le n'), ih0 0 0 (Nat.zero_le n'),
              krawtchouk_pascal_same q (n' + 1) 0 0 (Nat.zero_le _),
              krawtchouk_pascal_same q n' 0 0 (Nat.zero_le _), krawtchouk_zero_right, krawtchouk_zero_right]
          have h2m : Int.ofNat (2 * (q - 1)) = Int.ofNat (q - 1) + Int.ofNat (q - 1) := by
            rw [int_ofNat_mul, int_two_mul]
          rw [h2m, int_add_mul, int_add_assoc]
        | succ j2 =>
          rw [coeffZ_mulTwoPlusZ_succ2, ih0 0 (j2 + 2) (Nat.zero_le n'), ih0 0 (j2 + 1) (Nat.zero_le n'),
              ih0 0 j2 (Nat.zero_le n'),
              krawtchouk_pascal_same q (n' + 1) (j2 + 1) 0 (Nat.zero_le _),
              krawtchouk_pascal_same q n' (j2 + 1) 0 (Nat.zero_le _),
              krawtchouk_pascal_same q n' j2 0 (Nat.zero_le _)]
          have h2m : Int.ofNat (2 * (q - 1)) = Int.ofNat (q - 1) + Int.ofNat (q - 1) := by
            rw [int_ofNat_mul, int_two_mul]
          rw [h2m, int_ofNat_mul, int_two_step_plus]
    | succ x1 =>
      cases x1 with
      | zero =>
        change zToInt (coeffZ (mulOneMinusTZ (mulOnePlusMTZ (q - 1) (krawtchoukRowZ q n' 0))) j) =
          krawtchouk q (n' + 2) j 1
        cases j with
        | zero =>
          rw [coeffZ_mulOneMinusTZ_zero, coeffZ_mulOnePlusMTZ_zero, ih0 0 0 (Nat.zero_le n'),
              krawtchouk_zero_right, krawtchouk_zero_right]
        | succ j1 =>
          rw [coeffZ_mulOneMinusTZ_succ, coeffZ_mulOnePlusMTZ_succ]
          cases j1 with
          | zero =>
            rw [coeffZ_mulOnePlusMTZ_zero, ih0 0 1 (Nat.zero_le n'), ih0 0 0 (Nat.zero_le n'),
                krawtchouk_pascal_shift q (n' + 1) 0 0 (Nat.zero_le _),
                krawtchouk_pascal_same q n' 0 0 (Nat.zero_le _), krawtchouk_zero_right, krawtchouk_zero_right]
          | succ j2 =>
            rw [coeffZ_mulOnePlusMTZ_succ, ih0 0 (j2 + 2) (Nat.zero_le n'),
                ih0 0 (j2 + 1) (Nat.zero_le n'), ih0 0 j2 (Nat.zero_le n'),
                krawtchouk_pascal_shift q (n' + 1) (j2 + 1) 0 (Nat.zero_le _),
                krawtchouk_pascal_same q n' (j2 + 1) 0 (Nat.zero_le _),
                krawtchouk_pascal_same q n' j2 0 (Nat.zero_le _)]
      | succ x2 =>
        have hx2 : x2 ≤ n' := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hx)
        change zToInt (coeffZ (mulTwoMinusZ (krawtchoukRowZ q n' x2)) j) = krawtchouk q (n' + 2) j (x2 + 2)
        cases j with
        | zero =>
          rw [coeffZ_mulTwoMinusZ_zero, ih0 x2 0 hx2, krawtchouk_zero_right, krawtchouk_zero_right]
        | succ j1 =>
          cases j1 with
          | zero =>
            rw [coeffZ_mulTwoMinusZ_one, ih0 x2 1 hx2, ih0 x2 0 hx2,
                krawtchouk_pascal_shift q (n' + 1) 0 (x2 + 1) (Nat.succ_le_succ hx2),
                krawtchouk_pascal_shift q n' 0 x2 hx2, krawtchouk_zero_right, krawtchouk_zero_right,
                int_two_mul]
            change krawtchouk q n' 1 x2 + -(1 + 1) = (krawtchouk q n' 1 x2 + -1) + -1
            rw [int_neg_add, int_add_assoc]
          | succ j2 =>
            rw [coeffZ_mulTwoMinusZ_succ2, ih0 x2 (j2 + 2) hx2, ih0 x2 (j2 + 1) hx2, ih0 x2 j2 hx2,
                krawtchouk_pascal_shift q (n' + 1) (j2 + 1) (x2 + 1) (Nat.succ_le_succ hx2),
                krawtchouk_pascal_shift q n' (j2 + 1) x2 hx2,
                krawtchouk_pascal_shift q n' j2 x2 hx2,
                int_two_mul, int_two_step_minus]

theorem krawtchoukRowZ_coeff_eq (q : Nat) :
    ∀ (n x j : Nat), x ≤ n →
      zToInt (coeffZ (krawtchoukRowZ q n x) j) = krawtchouk q n j x :=
  fun n => (krawtchoukRowZ_coeff_eq_aux q n).1

end GF7Delsarte