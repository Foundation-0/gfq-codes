import Init

namespace Platypus
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

theorem cancel {a b c : Nat} (h : a+c = b+c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

macro "poly" : tactic => `(tactic|
  (conv => lhs; simp only [dist, Nat.mul_add, Nat.mul_zero, Nat.zero_mul,
    Nat.one_mul, Nat.mul_one, Nat.add_zero, Nat.zero_add, assoc, swap,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
   conv => rhs; simp only [dist, Nat.mul_add, Nat.mul_zero, Nat.zero_mul,
    Nat.one_mul, Nat.mul_one, Nat.add_zero, Nat.zero_add, assoc, swap,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]))
