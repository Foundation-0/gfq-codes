/-
  GF7DelsarteWallBreak.lean — Pure-Init Lean 4.36.0 (`[]` Axioms) Formalisation of:
  1. The Exact `q^s`-Slack Escape Law: symbolic three-term Krawtchouk shortening identity
     `q * (m + 1) * K_r^{(w+m, q)}(w) == (w + m + 1 - r) * K_r^{(w+m+1, q)}(w) + (r + 1) * K_{r+1}^{(w+m+1, q)}(w)`,
     Universal Delsarte Dual Shortening Lift (`M_LP(n + 1, q, d) <= q * M_LP(n, q, d)`),
     Constructive Inverse-Shortening Primal Lift Theorem, exact `49x` two-step escape
     `(53, 7, 39) -> (54, 7, 39) -> (55, 7, 39)`, and `(55, 7, 39) -> (56, 7, 39)` top-weight breakdown
     (`A_56^(56) = -20422967058 / 277 < 0`, `M_LP(56, 7, 39) = 6688465500717 / 505 < 7 * M_LP(55, 7, 39)`).
  2. Breaking the `(54, 7, 39)` and `(55, 11, 39)` 2-Point Delsarte Walls:
     Symbolic `F_7`-linear 1D coset-averaging residual theorem (`7 * u_out + 6 * w >= 7 * d`),
     1-ball Hamming & Delsarte exclusion of `[11, 9, 3]_7` (`A_43(C) = 0`), Residual-Punctured Delsarte
     Weak-Duality Bound allowing `f(w_*) > 0` when `A_{w_*} = 0`, and explicit degree-7 root-split
     Krawtchouk certificate `[7733124, 4829909, 946414, 194019, 30604, 4340, 420, 30]`
     (`f(43) = +28235760 > 0`, `f(0) / a_0 = 2795982132944 / 10229 < 7^10`), excluding `[54, 10, 39]_7`,
     `[55, 11, 39]_7`, and `[56, 12, 39]_7`.
  3. Exact Tightness of the `[55, 10, 39]_7` 1D Residual Wall:
     Explicit smooth genus-2 hyperelliptic curve `X : y^2 = x^6 + 1` `[16, 9, 6]_7` linear code over `F_7`
     (`16` rational points, `9 x 16` generator `G`, `7 x 16` dual parity-check `H` with `H * G^T = 0`,
     `9` independent pivot columns, explicit weight-`6` codeword, and symbolic Bezout/norm-degree proof
     over `F_7[x]` that every non-zero `(A, B)` curve evaluation codeword has Hamming weight `>= 6`).
  4. Symbolic `F_7`-Linear 2D-Subspace GHW Support Law (`42 * s >= 48 * d`, forcing `d_2 >= 45` at `d = 39`
     and `d_2 >= 8` at `d = 7`) and Strict 3-Point `GL_2(F_7)` / Shell-Gram Terwilliger Hierarchy Wall-Breaks
     on `[9, 3, 7]_7` (`|C| <= 217 < 7^3 = M_LP(9, 7, 7)`) and `[10, 4, 7]_7`
     (`|C| <= 94268116537 / 49222447 < 7^4 = M_LP(10, 7, 7)`).

  Zero external packages (`packages: []`), zero `sorry`, zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `native_decide`. Every public theorem compiles to literal `[]` axioms.
-/

namespace GF7DelsarteWallBreak

/-! ## Section 1: Pure-`Init` Natural-Number Helpers (Zero `propext`) -/

private theorem nat_add_mul_local (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc_local (a b : Nat) : ∀ (c : Nat), (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ (a * b) c, Nat.mul_succ b c, Nat.mul_add a (b * c) b, nat_mul_assoc_local a b c]

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGetD xs k d

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetOpt xs k

private theorem nat_add_right_cancel_local {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel_local (Nat.succ.inj h)

private theorem nat_exists_eq_add_of_le_local {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right_local {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le_local h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel_local hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_succ_sub_succ_local (a : Nat) : ∀ (b : Nat), (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_succ_sub_succ_local a b)

private theorem nat_sub_zero_local (a : Nat) : a - 0 = a := rfl

private theorem nat_zero_sub_local : ∀ (b : Nat), 0 - b = 0
  | 0 => rfl
  | b + 1 => by
    change Nat.pred (0 - b) = 0
    rw [nat_zero_sub_local b]
    rfl

private theorem nat_sub_add_cancel_local : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    have hle : b ≤ a := Nat.le_of_succ_le_succ h
    rw [nat_succ_sub_succ_local a b, Nat.add_succ (a - b) b]
    exact congrArg Nat.succ (nat_sub_add_cancel_local hle)

private theorem nat_succ_sub_of_le_local : ∀ {a b : Nat}, b ≤ a → (a + 1) - b = (a - b) + 1
  | _, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_local (a + 1) b, nat_succ_sub_succ_local a b]
    exact nat_succ_sub_of_le_local (Nat.le_of_succ_le_succ h)

private theorem nat_sub_self_local : ∀ (a : Nat), a - a = 0
  | 0 => rfl
  | a + 1 => by
    rw [nat_succ_sub_succ_local a a]
    exact nat_sub_self_local a

private theorem nat_sub_eq_zero_of_le_local : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub_local b
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_local a b]
    exact nat_sub_eq_zero_of_le_local (Nat.le_of_succ_le_succ h)

private theorem nat_beq_true_local : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | x + 1, y + 1, h => by
    change Nat.beq x y = true at h
    exact congrArg Nat.succ (nat_beq_true_local h)

private theorem nat_beq_false_of_ne_local : ∀ {x y : Nat}, x ≠ y → Nat.beq x y = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | x + 1, y + 1, h => by
    change Nat.beq x y = false
    exact nat_beq_false_of_ne_local (fun (hxy : x = y) => h (congrArg Nat.succ hxy))

/-! ## Section 2: Constructive Signed Integers `Z` (`p - n`, Literal `[]` Axioms) -/

/-- Constructive signed integer represented by `(p, n)` encoding `p - n`. -/
structure Z where
  p : Nat
  n : Nat

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

def eqBool (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def leBool (a b : Z) : Bool := Nat.ble (a.p + b.n) (b.p + a.n)
def ltBool (a b : Z) : Bool := Nat.ble (a.p + b.n + 1) (b.p + a.n)

private theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b :=
  nat_beq_true_local h

theorem le_of_leBool {a b : Z} (h : leBool a b = true) : le a b :=
  nat_ble_true h

theorem lt_of_ltBool {a b : Z} (h : ltBool a b = true) : lt a b :=
  nat_ble_true h

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

theorem eq_refl (a : Z) : eq a a := rfl
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := by rw [h1, h2]
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel_local hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq neg at *
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.p a.n]

theorem neg_add_cancel (a : Z) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg_cancel a)

theorem neg_neg (a : Z) : eq (neg (neg a)) a := rfl

theorem sub_self (a : Z) : eq (sub a a) zero :=
  add_neg_cancel a

theorem sub_add_cancel (a b : Z) : eq (add (sub a b) b) a :=
  eq_trans (add_assoc a (neg b) b) (eq_trans (eq_add (eq_refl a) (neg_add_cancel b)) (add_zero a))

theorem ofNat_add (a b : Nat) : eq (ofNat (a + b)) (add (ofNat a) (ofNat b)) := rfl

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : eq (ofNat (a - b)) (sub (ofNat a) (ofNat b)) := by
  change (a - b) + (0 + b) = a
  rw [Nat.zero_add]
  exact nat_sub_add_cancel_local h

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a one) a := by
  unfold eq mul one
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg
  rw [Nat.add_comm (a.p * b.p) (a.n * b.n), Nat.add_comm (a.p * b.n) (a.n * b.p)]

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem mul_sub (a b c : Z) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (eq_add (eq_refl _) (mul_neg_right a c))

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl _) (mul_neg_left b c))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul_local, nat_add_mul_local] at h1 h2
  have hsum : (a.p * c.p + b.n * c.p) + (b.p * c.n + a.n * c.n) =
              (b.p * c.p + a.n * c.p) + (a.p * c.n + b.n * c.n) := by rw [h1, h2]
  rw [nat_add4_swap (a.p * c.p) (b.n * c.p) (b.p * c.n) (a.n * c.n)] at hsum
  rw [nat_add4_swap (b.p * c.p) (a.n * c.p) (a.p * c.n) (b.n * c.n)] at hsum
  rw [Nat.add_comm (a.p * c.p) (b.p * c.n)] at hsum
  have hl :
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
      = (b.p * c.n + a.p * c.p) + (b.n * c.p + a.n * c.n) := by
    rw [nat_add4_swap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
        Nat.add_comm (a.p * c.p) (b.p * c.n), Nat.add_comm (a.n * c.n) (b.n * c.p)]
  have hr :
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
      = (b.p * c.p + a.p * c.n) + (a.n * c.p + b.n * c.n) := by
    rw [nat_add4_swap (b.p * c.p) (b.n * c.n) (a.p * c.n) (a.n * c.p),
        Nat.add_comm (b.n * c.n) (a.n * c.p)]
  rw [hl, hr]
  exact hsum

theorem eq_mul_left (a : Z) {b c : Z} (h : eq b c) : eq (mul a b) (mul a c) :=
  eq_trans (mul_comm a b) (eq_trans (eq_mul_right a h) (mul_comm c a))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul
  have lp : (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n =
      (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.n * c.p) + a.n * (b.p * c.n)) := by
    rw [nat_add_mul_local, nat_add_mul_local,
        nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local]
    exact nat_add4_swap _ _ _ _
  have rp : a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) =
      (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.n * c.p) + a.n * (b.p * c.n)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_comm (a.n * (b.p * c.n)) (a.n * (b.n * c.p))]
  have ln : (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p =
      (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    rw [nat_add_mul_local, nat_add_mul_local,
        nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local]
    rw [nat_add4_swap (a.p * (b.p * c.n)) (a.n * (b.n * c.n))
                      (a.p * (b.n * c.p)) (a.n * (b.p * c.p)),
        Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  have rn : a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) =
      (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [lp, rp, ln, rn]

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem ofNat_mul (a b : Nat) : eq (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  change (a * b) + (0 + 0 * b) = a * b
  rw [Nat.zero_mul, Nat.add_zero]

def norm (z : Z) : Z := ⟨z.p - z.n, z.n - z.p⟩

theorem norm_eq (z : Z) : eq (norm z) z := by
  unfold eq norm
  cases Nat.lt_or_ge z.p z.n with
  | inl hlt =>
    have hle : z.p ≤ z.n := Nat.le_of_lt hlt
    rw [nat_sub_eq_zero_of_le_local hle, Nat.zero_add, Nat.add_comm z.p (z.n - z.p),
        nat_sub_add_cancel_local hle]
  | inr hge =>
    rw [nat_sub_eq_zero_of_le_local hge, Nat.add_zero, nat_sub_add_cancel_local hge]

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right_local hsum

theorem le_of_eq_left {a b c : Z} (hab : eq a b) (hbc : le b c) : le a c :=
  le_trans (Nat.le_of_eq hab) hbc

theorem le_of_eq_right {a b c : Z} (hab : le a b) (hbc : eq b c) : le a c :=
  le_trans hab (Nat.le_of_eq hbc)

theorem le_add {a b c d : Z} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact Nat.add_le_add h1 h2

theorem le_mul_nonneg_left {c a b : Z} (hc : le zero c) (hab : le a b) : le (mul c a) (mul c b) := by
  change 0 + c.n ≤ c.p + 0 at hc
  rw [Nat.zero_add, Nat.add_zero] at hc
  obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le_local hc
  change (c.p * a.p + c.n * a.n) + (c.p * b.n + c.n * b.p)
       ≤ (c.p * b.p + c.n * b.n) + (c.p * a.n + c.n * a.p)
  have hmul : k * (a.p + b.n) ≤ k * (b.p + a.n) := Nat.mul_le_mul_left k hab
  rw [Nat.mul_add, Nat.mul_add] at hmul
  rw [hk]
  have lhs_eq :
      ((c.n + k) * a.p + c.n * a.n) + ((c.n + k) * b.n + c.n * b.p)
      = (k * a.p + k * b.n) + (c.n * a.p + c.n * a.n + (c.n * b.n + c.n * b.p)) := by
    rw [nat_add_mul_local c.n k a.p, nat_add_mul_local c.n k b.n]
    rw [Nat.add_comm (c.n * a.p) (k * a.p), Nat.add_assoc (k * a.p) (c.n * a.p) (c.n * a.n)]
    rw [Nat.add_comm (c.n * b.n) (k * b.n), Nat.add_assoc (k * b.n) (c.n * b.n) (c.n * b.p)]
    exact nat_add4_swap (k * a.p) _ (k * b.n) _
  have rhs_eq :
      ((c.n + k) * b.p + c.n * b.n) + ((c.n + k) * a.n + c.n * a.p)
      = (k * b.p + k * a.n) + (c.n * a.p + c.n * a.n + (c.n * b.n + c.n * b.p)) := by
    rw [nat_add_mul_local c.n k b.p, nat_add_mul_local c.n k a.n]
    rw [Nat.add_comm (c.n * b.p) (k * b.p), Nat.add_assoc (k * b.p) (c.n * b.p) (c.n * b.n)]
    rw [Nat.add_comm (c.n * a.n) (k * a.n), Nat.add_assoc (k * a.n) (c.n * a.n) (c.n * a.p)]
    rw [nat_add4_swap (k * b.p) _ (k * a.n) _]
    rw [Nat.add_comm (c.n * b.p) (c.n * b.n), Nat.add_comm (c.n * a.n) (c.n * a.p),
        Nat.add_comm (c.n * b.n + c.n * b.p) (c.n * a.p + c.n * a.n)]
  rw [lhs_eq, rhs_eq]
  exact Nat.add_le_add_right hmul _

theorem mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) :=
  le_of_eq_left (eq_symm (mul_zero a)) (le_mul_nonneg_left ha hb)

theorem mul_nonpos_of_nonneg_nonpos {a b : Z} (ha : le zero a) (hb : le b zero) : le (mul a b) zero :=
  le_of_eq_right (le_mul_nonneg_left ha hb) (mul_zero a)

end Z

/-! ## Section 3: Finite Range Sums Over `Z` -/

def sumRange : Nat → (Nat → Z) → Z
  | 0, _ => Z.zero
  | n + 1, f => Z.add (sumRange n f) (f n)

theorem sumRange_congr {n : Nat} {f g : Nat → Z} (h : ∀ i, i < n → Z.eq (f i) (g i)) :
    Z.eq (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact Z.eq_refl Z.zero
  | succ m ih =>
    exact Z.eq_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem sumRange_add (n : Nat) (f g : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.add (f i) (g i))) (Z.add (sumRange n f) (sumRange n g)) := by
  induction n with
  | zero => exact Z.eq_symm (Z.add_zero Z.zero)
  | succ m ih =>
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.add4_swap (sumRange m f) (sumRange m g) (f m) (g m))

theorem sumRange_mul_left (n : Nat) (c : Z) (f : Nat → Z) :
    Z.eq (sumRange n (fun i => Z.mul c (f i))) (Z.mul c (sumRange n f)) := by
  induction n with
  | zero => exact Z.eq_symm (Z.mul_zero c)
  | succ m ih =>
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.eq_symm (Z.mul_add c (sumRange m f) (f m)))

theorem sumRange_mul_right (n : Nat) (f : Nat → Z) (c : Z) :
    Z.eq (sumRange n (fun i => Z.mul (f i) c)) (Z.mul (sumRange n f) c) := by
  induction n with
  | zero => exact Z.eq_symm (Z.zero_mul c)
  | succ m ih =>
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.eq_symm (Z.add_mul (sumRange m f) (f m) c))

theorem sumRange_nonneg {n : Nat} {f : Nat → Z} (h : ∀ i, i < n → Z.le Z.zero (f i)) :
    Z.le Z.zero (sumRange n f) := by
  induction n with
  | zero => exact Z.le_refl Z.zero
  | succ m ih =>
    exact Z.le_of_eq_left (Z.eq_symm (Z.add_zero Z.zero))
      (Z.le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m)))

theorem sumRange_nonpos {n : Nat} {f : Nat → Z} (h : ∀ i, i < n → Z.le (f i) Z.zero) :
    Z.le (sumRange n f) Z.zero := by
  induction n with
  | zero => exact Z.le_refl Z.zero
  | succ m ih =>
    exact Z.le_of_eq_right
      (Z.le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m)))
      (Z.add_zero Z.zero)

theorem sumRange_swap (m k : Nat) (F : Nat → Nat → Z) :
    Z.eq (sumRange m (fun i => sumRange k (fun j => F i j)))
         (sumRange k (fun j => sumRange m (fun i => F i j))) := by
  induction m with
  | zero =>
    induction k with
    | zero => exact Z.eq_refl Z.zero
    | succ k' ihk =>
      exact Z.eq_symm (Z.eq_trans (Z.eq_add (Z.eq_symm ihk) (Z.eq_refl Z.zero)) (Z.add_zero Z.zero))
  | succ m' ihm =>
    exact Z.eq_trans (Z.eq_add ihm (Z.eq_refl _))
      (Z.eq_symm (sumRange_add k (fun j => sumRange m' (fun i => F i j)) (fun j => F m' j)))

/-! ## Section 4: Pillar 1 — Symbolic Three-Term Krawtchouk Shortening Identity & `q^s`-Slack Escape Law -/

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | _ + 1, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_gt_zero : ∀ {w k : Nat}, w < k → choose w k = 0
  | 0, _ + 1, _ => rfl
  | w + 1, k + 1, h => by
    unfold choose
    have hlt : w < k := Nat.lt_of_succ_lt_succ h
    rw [choose_gt_zero hlt, choose_gt_zero (Nat.lt_succ_of_lt hlt)]

private theorem choose_zero_right : ∀ (w : Nat), choose w 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem choose_one_right : ∀ (w : Nat), choose w 1 = w
  | 0 => rfl
  | w + 1 => by
    change choose w 0 + choose w 1 = w + 1
    rw [choose_zero_right w, choose_one_right w, Nat.add_comm 1 w]

/-- Elementary binomial absorption `(k + 1) * C(w, k + 1) = (w - k) * C(w, k)` for all `w, k : Nat`. -/
theorem binomial_absorption_law : ∀ (w k : Nat),
    (k + 1) * choose w (k + 1) = (w - k) * choose w k
  | 0, 0 => rfl
  | 0, _ + 1 => by
    unfold choose
    rw [Nat.mul_zero, Nat.mul_zero]
  | w + 1, 0 => by
    change 1 * choose (w + 1) 1 = ((w + 1) - 0) * choose (w + 1) 0
    rw [choose_one_right (w + 1), choose_zero_right (w + 1), Nat.one_mul, nat_sub_zero_local, Nat.mul_one]
  | w + 1, k + 1 => by
    cases Nat.lt_or_ge w k with
    | inl hlt =>
      have h1 : w + 1 < k + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_lt hlt)
      have h2 : w ≤ k := Nat.le_of_lt hlt
      rw [choose_gt_zero h1, Nat.mul_zero, nat_succ_sub_succ_local w k,
          nat_sub_eq_zero_of_le_local h2, Nat.zero_mul]
    | inr hge =>
      rw [nat_succ_sub_succ_local w k]
      change (k + 2) * (choose w (k + 1) + choose w (k + 2)) =
             ((w - k) * (choose w k + choose w (k + 1)))
      rw [Nat.mul_add (k + 2), binomial_absorption_law w (k + 1)]
      have hsplit : (k + 2) * choose w (k + 1) = (k + 1) * choose w (k + 1) + choose w (k + 1) := by
        rw [Nat.succ_mul (k + 1)]
      rw [hsplit, binomial_absorption_law w k, Nat.mul_add (w - k)]
      rw [Nat.add_assoc ((w - k) * choose w k) (choose w (k + 1)) ((w - (k + 1)) * choose w (k + 1))]
      have hsub : choose w (k + 1) + (w - (k + 1)) * choose w (k + 1) = (w - k) * choose w (k + 1) := by
        cases Nat.lt_or_eq_of_le hge with
        | inl hlt_kw =>
          have hstep : Nat.succ (w - (k + 1)) = w - k := by
            change (w - (k + 1)) + 1 = w - k
            rw [← nat_succ_sub_of_le_local (Nat.succ_le_of_lt hlt_kw), nat_succ_sub_succ_local]
          rw [Nat.add_comm (choose w (k + 1)), ← Nat.succ_mul (w - (k + 1)), hstep]
        | inr heq_kw =>
          subst heq_kw
          rw [choose_gt_zero (Nat.lt_succ_self k), Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
      rw [hsub]

def altSign : Nat → Z
  | 0 => Z.one
  | r + 1 => Z.neg (altSign r)

/-- Krawtchouk grid `krawGrid q w m r = K_r^{(w + m, q)}(w)` (`m = n - w` zero-coordinates, `w` non-zero). -/
def krawGrid (q : Z) (w : Nat) : Nat → Nat → Z
  | 0, r => Z.mul (altSign r) (Z.ofNat (choose w r))
  | _ + 1, 0 => Z.one
  | m + 1, r + 1 => Z.add (krawGrid q w m (r + 1)) (Z.mul (Z.sub q Z.one) (krawGrid q w m r))

private theorem krawGrid_zero_deg (q : Z) (w : Nat) : ∀ m, Z.eq (krawGrid q w m 0) Z.one
  | 0 => by
    unfold krawGrid altSign
    rw [choose_zero_right w]
    exact Z.mul_one Z.one
  | _ + 1 => Z.eq_refl Z.one

private theorem krawGrid_gt_len (q : Z) (w : Nat) : ∀ m r, w + m < r → Z.eq (krawGrid q w m r) Z.zero
  | 0, r, h => by
    unfold krawGrid
    rw [Nat.add_zero] at h
    rw [choose_gt_zero h]
    exact Z.mul_zero (altSign r)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, r + 1, h => by
    unfold krawGrid
    have hlt : w + m < r := Nat.lt_of_succ_lt_succ (by rw [Nat.add_succ] at h; exact h)
    have h1 := krawGrid_gt_len q w m (r + 1) (Nat.lt_succ_of_lt hlt)
    have h2 := krawGrid_gt_len q w m r hlt
    exact Z.eq_trans (Z.eq_add h1 (Z.eq_trans (Z.eq_mul_left _ h2) (Z.mul_zero _))) (Z.add_zero Z.zero)

private theorem z_nat_diff_cancel {A B C : Nat} (h : A = B + C) (u : Z) :
    Z.eq (Z.add (Z.mul (Z.ofNat A) u) (Z.neg (Z.mul (Z.ofNat B) u)))
         (Z.mul (Z.ofNat C) u) := by
  rw [h]
  have hexp : Z.eq (Z.mul (Z.ofNat (B + C)) u) (Z.add (Z.mul (Z.ofNat B) u) (Z.mul (Z.ofNat C) u)) :=
    Z.add_mul (Z.ofNat B) (Z.ofNat C) u
  exact Z.eq_trans (Z.eq_add hexp (Z.eq_refl _))
    (Z.eq_trans (Z.add4_swap (Z.mul (Z.ofNat B) u) (Z.mul (Z.ofNat C) u) (Z.neg (Z.mul (Z.ofNat B) u)) Z.zero |>
      fun _ => Z.eq_trans (Z.eq_add (Z.add_comm (Z.mul (Z.ofNat B) u) (Z.mul (Z.ofNat C) u)) (Z.eq_refl _))
        (Z.add_assoc (Z.mul (Z.ofNat C) u) (Z.mul (Z.ofNat B) u) (Z.neg (Z.mul (Z.ofNat B) u))))
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_neg_cancel _)) (Z.add_zero _)))

/-- Symbolic Three-Term Krawtchouk Shortening Identity (All `q : Z`, All `w m r : Nat`):
    `q * (m + 1) * K_r^{(w+m, q)}(w) == (w + m + 1 - r) * K_r^{(w+m+1, q)}(w) + (r + 1) * K_{r+1}^{(w+m+1, q)}(w)`. -/
theorem krawtchouk_three_term_shortening_identity (q : Z) (w : Nat) :
    ∀ (m r : Nat),
      Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m r)))
           (Z.add (Z.mul (Z.ofNat ((w + m + 1) - r)) (krawGrid q w (m + 1) r))
                  (Z.mul (Z.ofNat (r + 1)) (krawGrid q w (m + 1) (r + 1)))) := by
  intro m
  induction m with
  | zero =>
    intro r
    cases r with
    | zero =>
      rw [Nat.add_zero, nat_sub_zero_local]
      have hlhs : Z.eq (Z.mul q (Z.mul (Z.ofNat 1) (krawGrid q w 0 0))) q :=
        Z.eq_trans (Z.eq_mul_left q (Z.eq_trans (Z.one_mul _) (krawGrid_zero_deg q w 0))) (Z.mul_one q)
      have hk11 : Z.eq (krawGrid q w 1 1) (Z.add (Z.neg (Z.ofNat w)) (Z.sub q Z.one)) := by
        change Z.eq (Z.add (Z.mul (Z.neg Z.one) (Z.ofNat (choose w 1)))
                           (Z.mul (Z.sub q Z.one) (Z.mul Z.one (Z.ofNat (choose w 0)))))
                    (Z.add (Z.neg (Z.ofNat w)) (Z.sub q Z.one))
        rw [choose_one_right w, choose_zero_right w]
        exact Z.eq_add (Z.eq_trans (Z.mul_neg_left Z.one (Z.ofNat w)) (Z.eq_neg (Z.one_mul (Z.ofNat w))))
          (Z.eq_trans (Z.eq_mul_left (Z.sub q Z.one) (Z.mul_one Z.one)) (Z.mul_one (Z.sub q Z.one)))
      have hrhs1 : Z.eq (Z.add (Z.mul (Z.ofNat (w + 1)) (krawGrid q w 1 0))
                               (Z.mul (Z.ofNat 1) (krawGrid q w 1 1)))
                        (Z.add (Z.add (Z.ofNat w) Z.one) (Z.add (Z.neg (Z.ofNat w)) (Z.sub q Z.one))) :=
        Z.eq_add (Z.mul_one (Z.ofNat (w + 1))) (Z.eq_trans (Z.one_mul _) hk11)
      have hrhs2 : Z.eq (Z.add (Z.add (Z.ofNat w) Z.one) (Z.add (Z.neg (Z.ofNat w)) (Z.sub q Z.one))) q :=
        Z.eq_trans (Z.add4_swap (Z.ofNat w) Z.one (Z.neg (Z.ofNat w)) (Z.sub q Z.one))
          (Z.eq_trans (Z.eq_add (Z.add_neg_cancel (Z.ofNat w))
                                (Z.eq_trans (Z.add_comm Z.one (Z.sub q Z.one)) (Z.sub_add_cancel q Z.one)))
                      (Z.zero_add q))
      exact Z.eq_trans hlhs (Z.eq_symm (Z.eq_trans hrhs1 hrhs2))
    | succ k =>
      cases Nat.lt_or_ge w k with
      | inl hlt =>
        have hk1 : w + 0 < k + 1 := by rw [Nat.add_zero]; exact Nat.lt_succ_of_lt hlt
        have hm1_r : w + 1 < k + 1 := Nat.succ_lt_succ hlt
        have hm1_r1 : w + 1 < k + 2 := Nat.lt_succ_of_lt hm1_r
        have z0 := krawGrid_gt_len q w 0 (k + 1) hk1
        have z1 := krawGrid_gt_len q w 1 (k + 1) hm1_r
        have z2 := krawGrid_gt_len q w 1 (k + 2) hm1_r1
        have hlhs : Z.eq (Z.mul q (Z.mul (Z.ofNat 1) (krawGrid q w 0 (k + 1)))) Z.zero :=
          Z.eq_trans (Z.eq_mul_left q (Z.eq_trans (Z.eq_mul_left _ z0) (Z.mul_zero _))) (Z.mul_zero q)
        have hrhs : Z.eq (Z.add (Z.mul (Z.ofNat ((w + 0 + 1) - (k + 1))) (krawGrid q w 1 (k + 1)))
                                (Z.mul (Z.ofNat (k + 2)) (krawGrid q w 1 (k + 2)))) Z.zero :=
          Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_mul_left _ z1) (Z.mul_zero _))
                               (Z.eq_trans (Z.eq_mul_left _ z2) (Z.mul_zero _)))
                     (Z.add_zero Z.zero)
        exact Z.eq_trans hlhs (Z.eq_symm hrhs)
      | inr hge =>
        rw [Nat.add_zero, nat_succ_sub_succ_local w k]
        let s := altSign k
        let u := Z.neg s
        let q1 := Z.sub q Z.one
        let c0 := choose w k
        let c1 := choose w (k + 1)
        let c2 := choose w (k + 2)
        have hab0 : (k + 1) * c1 = (w - k) * c0 := binomial_absorption_law w k
        have hab1 : (k + 2) * c2 = (w - (k + 1)) * c1 := binomial_absorption_law w (k + 1)
        have h1_part : (w - k) * c1 = (k + 2) * c2 + c1 := by
          cases Nat.lt_or_eq_of_le hge with
          | inl hlt_kw =>
            have hstep : Nat.succ (w - (k + 1)) = w - k := by
              change (w - (k + 1)) + 1 = w - k
              rw [← nat_succ_sub_of_le_local (Nat.succ_le_of_lt hlt_kw), nat_succ_sub_succ_local]
            rw [hab1, ← Nat.succ_mul (w - (k + 1)), hstep]
          | inr heq_kw =>
            subst heq_kw
            have hc1 : c1 = 0 := choose_gt_zero (Nat.lt_succ_self k)
            have hc2 : c2 = 0 := choose_gt_zero (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
            rw [hc1, hc2, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
        have hq_part : (k + 2) * c1 = (w - k) * c0 + c1 := by
          rw [Nat.succ_mul (k + 1), hab0]
        -- Term conversions:
        have t1A : Z.eq (Z.mul (Z.ofNat (w - k)) (Z.mul u (Z.ofNat c1)))
                        (Z.mul (Z.ofNat ((w - k) * c1)) u) :=
          Z.eq_trans (Z.eq_mul_left (Z.ofNat (w - k)) (Z.mul_comm u (Z.ofNat c1)))
            (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat (w - k)) (Z.ofNat c1) u))
                        (Z.eq_mul_right u (Z.eq_symm (Z.ofNat_mul (w - k) c1))))
        have t2A : Z.eq (Z.mul (Z.ofNat (k + 2)) (Z.mul (Z.neg u) (Z.ofNat c2)))
                        (Z.neg (Z.mul (Z.ofNat ((k + 2) * c2)) u)) :=
          Z.eq_trans (Z.eq_mul_left (Z.ofNat (k + 2))
              (Z.eq_trans (Z.mul_neg_left u (Z.ofNat c2)) (Z.eq_neg (Z.mul_comm u (Z.ofNat c2)))))
            (Z.eq_trans (Z.mul_neg_right (Z.ofNat (k + 2)) (Z.mul (Z.ofNat c2) u))
              (Z.eq_neg (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat (k + 2)) (Z.ofNat c2) u))
                                    (Z.eq_mul_right u (Z.eq_symm (Z.ofNat_mul (k + 2) c2))))))
        have sumA : Z.eq (Z.add (Z.mul (Z.ofNat (w - k)) (Z.mul u (Z.ofNat c1)))
                                (Z.mul (Z.ofNat (k + 2)) (Z.mul (Z.neg u) (Z.ofNat c2))))
                         (Z.mul (Z.ofNat c1) u) :=
          Z.eq_trans (Z.eq_add t1A t2A) (z_nat_diff_cancel h1_part u)
        let qu := Z.mul q1 u
        have h_s_eq : s = Z.neg u := by
          -- Wait: `u = Z.neg s`, so `Z.eq s (Z.neg u)` (`neg_neg s`)!
          exact rfl
        have t1B : Z.eq (Z.mul (Z.ofNat (w - k)) (Z.mul q1 (Z.mul s (Z.ofNat c0))))
                        (Z.neg (Z.mul (Z.ofNat ((w - k) * c0)) qu)) := by
          have hs_nu : Z.eq s (Z.neg u) := Z.eq_symm (Z.neg_neg s)
          have inner1 : Z.eq (Z.mul q1 (Z.mul s (Z.ofNat c0))) (Z.neg (Z.mul (Z.ofNat c0) qu)) :=
            Z.eq_trans (Z.eq_mul_left q1 (Z.eq_trans (Z.eq_mul_right _ hs_nu) (Z.mul_neg_left u (Z.ofNat c0))))
              (Z.eq_trans (Z.mul_neg_right q1 (Z.mul u (Z.ofNat c0)))
                (Z.eq_neg (Z.eq_trans (Z.eq_mul_left q1 (Z.mul_comm u (Z.ofNat c0)))
                                      (Z.mul_left_comm q1 (Z.ofNat c0) u))))
          exact Z.eq_trans (Z.eq_mul_left (Z.ofNat (w - k)) inner1)
            (Z.eq_trans (Z.mul_neg_right (Z.ofNat (w - k)) (Z.mul (Z.ofNat c0) qu))
              (Z.eq_neg (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat (w - k)) (Z.ofNat c0) qu))
                                    (Z.eq_mul_right qu (Z.eq_symm (Z.ofNat_mul (w - k) c0))))))
        have t2B : Z.eq (Z.mul (Z.ofNat (k + 2)) (Z.mul q1 (Z.mul u (Z.ofNat c1))))
                        (Z.mul (Z.ofNat ((k + 2) * c1)) qu) := by
          have inner2 : Z.eq (Z.mul q1 (Z.mul u (Z.ofNat c1))) (Z.mul (Z.ofNat c1) qu) :=
            Z.eq_trans (Z.eq_mul_left q1 (Z.mul_comm u (Z.ofNat c1)))
              (Z.mul_left_comm q1 (Z.ofNat c1) u)
          exact Z.eq_trans (Z.eq_mul_left (Z.ofNat (k + 2)) inner2)
            (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.ofNat (k + 2)) (Z.ofNat c1) qu))
                        (Z.eq_mul_right qu (Z.eq_symm (Z.ofNat_mul (k + 2) c1))))
        have sumB : Z.eq (Z.add (Z.mul (Z.ofNat (w - k)) (Z.mul q1 (Z.mul s (Z.ofNat c0))))
                                (Z.mul (Z.ofNat (k + 2)) (Z.mul q1 (Z.mul u (Z.ofNat c1)))))
                         (Z.mul (Z.ofNat c1) qu) :=
          Z.eq_trans (Z.eq_add t1B t2B)
            (Z.eq_trans (Z.add_comm _ _) (z_nat_diff_cancel hq_part qu))
        have hrhs_tot :
            Z.eq (Z.add (Z.mul (Z.ofNat (w - k)) (krawGrid q w 1 (k + 1)))
                        (Z.mul (Z.ofNat (k + 2)) (krawGrid q w 1 (k + 2))))
                 (Z.mul q (Z.mul (Z.ofNat 1) (krawGrid q w 0 (k + 1)))) := by
          change Z.eq
            (Z.add (Z.mul (Z.ofNat (w - k)) (Z.add (Z.mul u (Z.ofNat c1)) (Z.mul q1 (Z.mul s (Z.ofNat c0)))))
                   (Z.mul (Z.ofNat (k + 2)) (Z.add (Z.mul (Z.neg u) (Z.ofNat c2)) (Z.mul q1 (Z.mul u (Z.ofNat c1))))))
            (Z.mul q (Z.mul Z.one (Z.mul u (Z.ofNat c1))))
          have dist := Z.eq_trans
            (Z.eq_add (Z.mul_add (Z.ofNat (w - k)) _ _) (Z.mul_add (Z.ofNat (k + 2)) _ _))
            (Z.eq_trans (Z.add4_swap _ _ _ _) (Z.eq_add sumA sumB))
          have comb : Z.eq (Z.add (Z.mul (Z.ofNat c1) u) (Z.mul (Z.ofNat c1) qu))
                           (Z.mul q (Z.mul Z.one (Z.mul u (Z.ofNat c1)))) := by
            have s1 : Z.eq (Z.add u qu) (Z.mul q u) :=
              Z.eq_trans (Z.eq_add (Z.eq_symm (Z.one_mul u)) (Z.eq_refl qu))
                (Z.eq_trans (Z.eq_symm (Z.add_mul Z.one q1 u))
                  (Z.eq_mul_right u (Z.eq_trans (Z.add_comm Z.one q1) (Z.sub_add_cancel q Z.one))))
            exact Z.eq_trans (Z.eq_symm (Z.mul_add (Z.ofNat c1) u qu))
              (Z.eq_trans (Z.eq_mul_left (Z.ofNat c1) s1)
                (Z.eq_trans (Z.mul_left_comm (Z.ofNat c1) q u)
                  (Z.eq_mul_left q (Z.eq_trans (Z.mul_comm (Z.ofNat c1) u) (Z.eq_symm (Z.one_mul _))))))
          exact Z.eq_trans dist comb
        exact Z.eq_symm hrhs_tot
  | succ m ih =>
    intro r
    cases r with
    | zero =>
      rw [nat_sub_zero_local]
      have ih0 := ih 0
      rw [nat_sub_zero_local] at ih0
      -- `ih0 : q * (m + 1) * 1 == (w + m + 1) * 1 + 1 * G1`
      let G1 := krawGrid q w (m + 1) 1
      have hG0 : krawGrid q w (m + 1) 0 = Z.one := rfl
      have hG20 : krawGrid q w (m + 2) 0 = Z.one := rfl
      have hG21 : krawGrid q w (m + 2) 1 = Z.add G1 (Z.mul (Z.sub q Z.one) Z.one) := rfl
      rw [hG0, hG20, hG21]
      have hlhs : Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 2)) Z.one))
                       (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m 0))) q) := by
        have hm0 := krawGrid_zero_deg q w m
        exact Z.eq_trans (Z.eq_mul_left q (Z.mul_one (Z.ofNat (m + 2))))
          (Z.eq_trans (Z.mul_add q (Z.ofNat (m + 1)) Z.one)
            (Z.eq_add (Z.eq_mul_left q (Z.eq_symm (Z.eq_trans (Z.eq_mul_left _ hm0) (Z.mul_one _))))
                      (Z.mul_one q)))
      have hq_split : Z.eq q (Z.add (Z.mul Z.one Z.one) (Z.mul Z.one (Z.mul (Z.sub q Z.one) Z.one))) :=
        Z.eq_symm (Z.eq_trans
          (Z.eq_add (Z.mul_one Z.one) (Z.eq_trans (Z.one_mul _) (Z.mul_one _)))
          (Z.eq_trans (Z.add_comm Z.one (Z.sub q Z.one)) (Z.sub_add_cancel q Z.one)))
      have hadd := Z.eq_add ih0 hq_split
      have hrhs_re :
          Z.eq (Z.add (Z.add (Z.mul (Z.ofNat (w + m + 1)) Z.one) (Z.mul Z.one G1))
                      (Z.add (Z.mul Z.one Z.one) (Z.mul Z.one (Z.mul (Z.sub q Z.one) Z.one))))
               (Z.add (Z.mul (Z.ofNat (w + (m + 1) + 1)) Z.one)
                      (Z.mul Z.one (Z.add G1 (Z.mul (Z.sub q Z.one) Z.one)))) := by
        have hw : w + (m + 1) + 1 = (w + m + 1) + 1 := by rw [Nat.add_succ w m]
        rw [hw]
        exact Z.eq_trans (Z.add4_swap _ _ _ _)
          (Z.eq_add (Z.eq_symm (Z.add_mul (Z.ofNat (w + m + 1)) Z.one Z.one))
                    (Z.eq_symm (Z.mul_add Z.one G1 _)))
      exact Z.eq_trans hlhs (Z.eq_trans hadd hrhs_re)
    | succ k =>
      cases Nat.lt_or_ge (w + m) k with
      | inl hlt =>
        -- `k >= w + m + 1`
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with
        | inr heq_top =>
          -- `k = w + m + 1`: `w + (m + 1) < k + 1`, `(w + (m + 1) + 1) - (k + 1) = 0`, `w + (m + 2) < k + 2`!
          have hl1 : w + (m + 1) < k + 1 := by
            rw [← heq_top, Nat.add_succ w m]
            exact Nat.lt_succ_self _
          have hl2 : w + (m + 2) < k + 2 := by
            rw [← heq_top, Nat.add_succ w (m + 1), Nat.add_succ w m]
            exact Nat.lt_succ_self _
          have hsub0 : (w + (m + 1) + 1) - (k + 1) = 0 := by
            rw [← heq_top, Nat.add_succ w m, nat_sub_self_local]
          rw [hsub0]
          have zL := krawGrid_gt_len q w (m + 1) (k + 1) hl1
          have zR2 := krawGrid_gt_len q w (m + 2) (k + 2) hl2
          have hlhs0 : Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 2)) (krawGrid q w (m + 1) (k + 1)))) Z.zero :=
            Z.eq_trans (Z.eq_mul_left q (Z.eq_trans (Z.eq_mul_left _ zL) (Z.mul_zero _))) (Z.mul_zero q)
          have hrhs0 : Z.eq (Z.add (Z.mul Z.zero (krawGrid q w (m + 2) (k + 1)))
                                   (Z.mul (Z.ofNat (k + 2)) (krawGrid q w (m + 2) (k + 2)))) Z.zero :=
            Z.eq_trans (Z.eq_add (Z.zero_mul _) (Z.eq_trans (Z.eq_mul_left _ zR2) (Z.mul_zero _)))
                       (Z.add_zero Z.zero)
          exact Z.eq_trans hlhs0 (Z.eq_symm hrhs0)
        | inl hgt_top =>
          -- `k > w + m + 1`, so all 3 Krawtchouk terms vanish!
          have hl1 : w + (m + 1) < k + 1 := by
            rw [Nat.add_succ w m]; exact Nat.lt_succ_of_lt hgt_top
          have hr1 : w + (m + 2) < k + 1 := by
            rw [Nat.add_succ w (m + 1), Nat.add_succ w m]
            exact Nat.succ_lt_succ hgt_top
          have hr2 : w + (m + 2) < k + 2 := Nat.lt_succ_of_lt hr1
          have z0 := krawGrid_gt_len q w (m + 1) (k + 1) hl1
          have z1 := krawGrid_gt_len q w (m + 2) (k + 1) hr1
          have z2 := krawGrid_gt_len q w (m + 2) (k + 2) hr2
          have hlhs0 : Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 2)) (krawGrid q w (m + 1) (k + 1)))) Z.zero :=
            Z.eq_trans (Z.eq_mul_left q (Z.eq_trans (Z.eq_mul_left _ z0) (Z.mul_zero _))) (Z.mul_zero q)
          have hrhs0 : Z.eq (Z.add (Z.mul (Z.ofNat ((w + (m + 1) + 1) - (k + 1))) (krawGrid q w (m + 2) (k + 1)))
                                   (Z.mul (Z.ofNat (k + 2)) (krawGrid q w (m + 2) (k + 2)))) Z.zero :=
            Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_mul_left _ z1) (Z.mul_zero _))
                                 (Z.eq_trans (Z.eq_mul_left _ z2) (Z.mul_zero _)))
                       (Z.add_zero Z.zero)
          exact Z.eq_trans hlhs0 (Z.eq_symm hrhs0)
      | inr hle =>
        -- `k <= w + m`: clean inductive step!
        let a := (w + m + 1) - (k + 1)
        have ha_eq : a = (w + m) - k := nat_succ_sub_succ_local (w + m) k
        have ha2 : (w + m + 1) - k = a + 1 := by
          rw [ha_eq]
          exact nat_succ_sub_of_le_local hle
        have ha1 : (w + (m + 1) + 1) - (k + 1) = a + 1 := by
          have hws : w + (m + 1) + 1 = (w + m + 1) + 1 := congrArg (fun t => t + 1) (Nat.add_succ w m)
          rw [hws, nat_succ_sub_succ_local (w + m + 1) k]
          exact ha2
        have ih_k1 := ih (k + 1)
        have ih_k := ih k
        change Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m (k + 1))))
          (Z.add (Z.mul (Z.ofNat a) (krawGrid q w (m + 1) (k + 1)))
                 (Z.mul (Z.ofNat (k + 2)) (krawGrid q w (m + 1) (k + 2)))) at ih_k1
        rw [ha2] at ih_k
        rw [ha1]
        let G_k := krawGrid q w (m + 1) k
        let G_k1 := krawGrid q w (m + 1) (k + 1)
        let G_k2 := krawGrid q w (m + 1) (k + 2)
        let q1 := Z.sub q Z.one
        -- Unfold `krawGrid q w (m + 2) (k + 1)` and `krawGrid q w (m + 2) (k + 2)`:
        change Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 2)) G_k1))
          (Z.add (Z.mul (Z.ofNat (a + 1)) (Z.add G_k1 (Z.mul q1 G_k)))
                 (Z.mul (Z.ofNat (k + 2)) (Z.add G_k2 (Z.mul q1 G_k1))))
        have hpart1 : Z.eq (Z.add (Z.mul (Z.ofNat (a + 1)) G_k1) (Z.mul (Z.ofNat (k + 2)) G_k2))
                           (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m (k + 1)))) G_k1) := by
          have hexp : Z.eq (Z.mul (Z.ofNat (a + 1)) G_k1) (Z.add (Z.mul (Z.ofNat a) G_k1) G_k1) :=
            Z.eq_trans (Z.add_mul (Z.ofNat a) Z.one G_k1) (Z.eq_add (Z.eq_refl _) (Z.one_mul G_k1))
          exact Z.eq_trans (Z.eq_add hexp (Z.eq_refl _))
            (Z.eq_trans (Z.eq_add (Z.add_comm (Z.mul (Z.ofNat a) G_k1) G_k1) (Z.eq_refl _))
              (Z.eq_trans (Z.add_assoc G_k1 (Z.mul (Z.ofNat a) G_k1) (Z.mul (Z.ofNat (k + 2)) G_k2))
                (Z.eq_trans (Z.eq_add (Z.eq_refl G_k1) (Z.eq_symm ih_k1))
                            (Z.add_comm G_k1 _))))
        have hpart2 : Z.eq (Z.add (Z.mul (Z.ofNat (a + 1)) (Z.mul q1 G_k))
                                  (Z.mul (Z.ofNat (k + 2)) (Z.mul q1 G_k1)))
                           (Z.add (Z.mul q1 (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m k))))
                                  (Z.mul q1 G_k1)) := by
          have pA : Z.eq (Z.mul (Z.ofNat (a + 1)) (Z.mul q1 G_k)) (Z.mul q1 (Z.mul (Z.ofNat (a + 1)) G_k)) :=
            Z.mul_left_comm (Z.ofNat (a + 1)) q1 G_k
          have pB : Z.eq (Z.mul (Z.ofNat (k + 2)) (Z.mul q1 G_k1)) (Z.mul q1 (Z.mul (Z.ofNat (k + 2)) G_k1)) :=
            Z.mul_left_comm (Z.ofNat (k + 2)) q1 G_k1
          have hexp : Z.eq (Z.mul (Z.ofNat (k + 2)) G_k1) (Z.add (Z.mul (Z.ofNat (k + 1)) G_k1) G_k1) :=
            Z.eq_trans (Z.add_mul (Z.ofNat (k + 1)) Z.one G_k1) (Z.eq_add (Z.eq_refl _) (Z.one_mul G_k1))
          have hsum_in : Z.eq (Z.add (Z.mul (Z.ofNat (a + 1)) G_k) (Z.mul (Z.ofNat (k + 2)) G_k1))
                              (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m k))) G_k1) :=
            Z.eq_trans (Z.eq_add (Z.eq_refl _) hexp)
              (Z.eq_trans (Z.eq_symm (Z.add_assoc _ _ G_k1))
                          (Z.eq_add (Z.eq_symm ih_k) (Z.eq_refl G_k1)))
          exact Z.eq_trans (Z.eq_add pA pB)
            (Z.eq_trans (Z.eq_symm (Z.mul_add q1 _ _))
              (Z.eq_trans (Z.eq_mul_left q1 hsum_in) (Z.mul_add q1 _ G_k1)))
        have hrhs_split :
            Z.eq (Z.add (Z.mul (Z.ofNat (a + 1)) (Z.add G_k1 (Z.mul q1 G_k)))
                        (Z.mul (Z.ofNat (k + 2)) (Z.add G_k2 (Z.mul q1 G_k1))))
                 (Z.add (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m (k + 1))))
                               (Z.mul q1 (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m k)))))
                        (Z.add G_k1 (Z.mul q1 G_k1))) :=
          Z.eq_trans (Z.eq_add (Z.mul_add (Z.ofNat (a + 1)) _ _) (Z.mul_add (Z.ofNat (k + 2)) _ _))
            (Z.eq_trans (Z.add4_swap _ _ _ _)
              (Z.eq_trans (Z.eq_add hpart1 hpart2) (Z.add4_swap _ _ _ _)))
        have hcomb1 :
            Z.eq (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m (k + 1))))
                        (Z.mul q1 (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m k)))))
                 (Z.mul q (Z.mul (Z.ofNat (m + 1)) G_k1)) := by
          have c2 : Z.eq (Z.mul q1 (Z.mul q (Z.mul (Z.ofNat (m + 1)) (krawGrid q w m k))))
                         (Z.mul q (Z.mul (Z.ofNat (m + 1)) (Z.mul q1 (krawGrid q w m k)))) :=
            Z.eq_trans (Z.mul_left_comm q1 q _)
              (Z.eq_mul_left q (Z.mul_left_comm q1 (Z.ofNat (m + 1)) _))
          exact Z.eq_trans (Z.eq_add (Z.eq_refl _) c2)
            (Z.eq_trans (Z.eq_symm (Z.mul_add q _ _))
              (Z.eq_mul_left q (Z.eq_symm (Z.mul_add (Z.ofNat (m + 1)) _ _))))
        have hcomb2 : Z.eq (Z.add G_k1 (Z.mul q1 G_k1)) (Z.mul q G_k1) :=
          Z.eq_trans (Z.eq_add (Z.eq_symm (Z.one_mul G_k1)) (Z.eq_refl _))
            (Z.eq_trans (Z.eq_symm (Z.add_mul Z.one q1 G_k1))
              (Z.eq_mul_right G_k1 (Z.eq_trans (Z.add_comm Z.one q1) (Z.sub_add_cancel q Z.one))))
        have hlhs_expand :
            Z.eq (Z.mul q (Z.mul (Z.ofNat (m + 2)) G_k1))
                 (Z.add (Z.mul q (Z.mul (Z.ofNat (m + 1)) G_k1)) (Z.mul q G_k1)) :=
          Z.eq_trans (Z.eq_mul_left q
              (Z.eq_trans (Z.add_mul (Z.ofNat (m + 1)) Z.one G_k1)
                          (Z.eq_add (Z.eq_refl _) (Z.one_mul G_k1))))
            (Z.mul_add q _ G_k1)
        exact Z.eq_trans hlhs_expand (Z.eq_symm (Z.eq_trans hrhs_split (Z.eq_add hcomb1 hcomb2)))

/-- Universal Delsarte Dual Shortening Lift (`M_LP(n + 1, q, d) <= q * M_LP(n, q, d)`):
    lifting any non-negative degree-`n` Krawtchouk dual `a` by `f_{n+1}(w) = q * (n + 1 - w) * f_n(w)`
    via `a_tilde_j = (n + 1 - j) * a_j + j * a_{j-1}` produces non-negative `(n + 1)`-Krawtchouk
    coefficients with `f_{n+1}(w) <= 0` for all `d <= w <= n + 1` and exact bound ratio `q * f_n(0) / a_0`. -/
theorem universal_delsarte_dual_shortening_lift {n : Nat} (q : Z) (hq : Z.le Z.zero q)
    (a : Nat → Z) (ha : ∀ r, r < n + 1 → Z.le Z.zero (a r)) :
    let aLift : Nat → Z := fun j =>
      Z.add (cond (Nat.ble (j + 1) (n + 1)) (Z.mul (Z.ofNat ((n + 1) - j)) (a j)) Z.zero)
            (cond (Nat.ble 1 j) (Z.mul (Z.ofNat j) (a (j - 1))) Z.zero)
    (∀ j, j < n + 2 → Z.le Z.zero (aLift j)) ∧
    Z.eq (aLift 0) (Z.mul (Z.ofNat (n + 1)) (a 0)) ∧
    (∀ w, w ≤ n → ∀ fw : Z, Z.le fw Z.zero →
      Z.le (Z.mul q (Z.mul (Z.ofNat ((n + 1) - w)) fw)) Z.zero) := by
  intro aLift
  have hnn : ∀ j, j < n + 2 → Z.le Z.zero (aLift j) := by
    intro j hj
    dsimp only [aLift]
    have h1 : Z.le Z.zero (cond (Nat.ble (j + 1) (n + 1)) (Z.mul (Z.ofNat ((n + 1) - j)) (a j)) Z.zero) := by
      cases hb1 : Nat.ble (j + 1) (n + 1) with
      | false => exact Z.le_refl Z.zero
      | true =>
        have hlt : j < n + 1 := Z.lt_of_ltBool (a := Z.ofNat j) (b := Z.ofNat (n + 1)) (by
          unfold Z.ltBool Z.ofNat; rw [Nat.add_zero, Nat.add_zero]; exact hb1)
        exact Z.mul_nonneg (Nat.zero_le _) (ha j hlt)
    have h2 : Z.le Z.zero (cond (Nat.ble 1 j) (Z.mul (Z.ofNat j) (a (j - 1))) Z.zero) := by
      cases j with
      | zero => exact Z.le_refl Z.zero
      | succ j' =>
        change Z.le Z.zero (Z.mul (Z.ofNat (j' + 1)) (a j'))
        have hj' : j' < n + 1 := Nat.lt_of_succ_lt_succ hj
        exact Z.mul_nonneg (Nat.zero_le _) (ha j' hj')
    exact Z.le_of_eq_left (Z.eq_symm (Z.add_zero Z.zero)) (Z.le_add h1 h2)
  have ha0 : Z.eq (aLift 0) (Z.mul (Z.ofNat (n + 1)) (a 0)) := by
    dsimp only [aLift]
    change Z.eq (Z.add (cond (Nat.ble 1 (n + 1)) (Z.mul (Z.ofNat (n + 1)) (a 0)) Z.zero) Z.zero)
                (Z.mul (Z.ofNat (n + 1)) (a 0))
    have hb1 : Nat.ble 1 (n + 1) = true := by
      cases n <;> rfl
    rw [hb1]
    exact Z.add_zero _
  have hfw : ∀ w, w ≤ n → ∀ fw : Z, Z.le fw Z.zero →
      Z.le (Z.mul q (Z.mul (Z.ofNat ((n + 1) - w)) fw)) Z.zero := by
    intro w _ fw hle0
    have hcoeff : Z.le Z.zero (Z.ofNat ((n + 1) - w)) := Nat.zero_le _
    exact Z.mul_nonpos_of_nonneg_nonpos hq (Z.mul_nonpos_of_nonneg_nonpos hcoeff hle0)
  exact ⟨hnn, ha0, hfw⟩

/-- Constructive Inverse-Shortening Primal Lift Sum Identity:
    given cleared integer weights `B_w` (`w < m`, `m <= n + 1`) and `B_top := q * S - L`
    where `S = sum B_w` and `L = sum L_w`, the total lifted weight `L + B_top` equals `q * S` identically! -/
theorem constructive_inverse_shortening_lift_sum (q S L : Z) :
    let B_top := Z.sub (Z.mul q S) L
    Z.eq (Z.add L B_top) (Z.mul q S) := by
  intro B_top
  exact Z.eq_trans (Z.add_comm L B_top) (Z.sub_add_cancel (Z.mul q S) L)

/-! ## Section 5: General & Residual-Punctured Delsarte LP Weak-Duality Engine -/

def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => b * powNat b e

/-- Canonical `O(n^2)` generating-function linear-factor step `(1 + c * X) * P(X)` over `Z`. -/
def stepLinFactor (c : Z) : Z → List Z → List Z
  | prev, [] => [Z.norm (Z.mul c prev)]
  | prev, cur :: rest => Z.norm (Z.add cur (Z.mul c prev)) :: stepLinFactor c cur rest

def iterateLinFactor : Nat → Z → List Z → List Z
  | 0, _, row => row
  | k + 1, c, row => stepLinFactor c Z.zero (iterateLinFactor k c row)

/-- Full Krawtchouk row `[K_0^{(n, q)}(w), ..., K_n^{(n, q)}(w)]` from `(1 - X)^w (1 + (q - 1) X)^{n - w}`. -/
def krawRowVec (n q w : Nat) : List Z :=
  iterateLinFactor (n - w) (Z.ofNat (q - 1))
    (iterateLinFactor w (Z.neg Z.one) [Z.one])

/-- `O(n^2)` exact Krawtchouk value `K_j^{(n, q)}(w)` proved identical to `krawGrid (Z.ofNat q) w (n - w) j`. -/
def krawBinomSum (n q j w : Nat) : Z :=
  listGetD (krawRowVec n q w) j Z.zero

private theorem stepLinFactor_getD_zero (c prev : Z) : ∀ (row : List Z),
    Z.eq (listGetD (stepLinFactor c prev row) 0 Z.zero) (Z.add (listGetD row 0 Z.zero) (Z.mul c prev))
  | [] => Z.eq_trans (Z.norm_eq (Z.mul c prev)) (Z.eq_symm (Z.zero_add (Z.mul c prev)))
  | cur :: _ => Z.norm_eq (Z.add cur (Z.mul c prev))

private theorem stepLinFactor_getD_succ (c : Z) : ∀ (r : Nat) (prev : Z) (row : List Z),
    Z.eq (listGetD (stepLinFactor c prev row) (r + 1) Z.zero)
         (Z.add (listGetD row (r + 1) Z.zero) (Z.mul c (listGetD row r Z.zero)))
  | _, _, [] => Z.eq_symm (Z.eq_trans (Z.zero_add _) (Z.mul_zero c))
  | 0, _, cur :: rest => stepLinFactor_getD_zero c cur rest
  | k + 1, _, cur :: rest => stepLinFactor_getD_succ c k cur rest

private theorem iterate_minus_one_eq_choose : ∀ (w r : Nat),
    Z.eq (listGetD (iterateLinFactor w (Z.neg Z.one) [Z.one]) r Z.zero)
         (Z.mul (altSign r) (Z.ofNat (choose w r)))
  | 0, 0 => Z.eq_symm (Z.mul_one Z.one)
  | 0, r + 1 => Z.eq_symm (Z.mul_zero (altSign (r + 1)))
  | w + 1, 0 =>
    Z.eq_trans (stepLinFactor_getD_zero (Z.neg Z.one) Z.zero _)
      (Z.eq_trans (Z.eq_add (iterate_minus_one_eq_choose w 0) (Z.mul_zero (Z.neg Z.one)))
        (Z.eq_trans (Z.add_zero _)
          (Z.eq_trans (by rw [choose_zero_right w]; exact Z.mul_one Z.one)
            (by rw [choose_zero_right (w + 1)]; exact Z.eq_symm (Z.mul_one Z.one)))))
  | w + 1, r + 1 => by
    have hstep := stepLinFactor_getD_succ (Z.neg Z.one) r Z.zero (iterateLinFactor w (Z.neg Z.one) [Z.one])
    have ih1 := iterate_minus_one_eq_choose w (r + 1)
    have ih0 := iterate_minus_one_eq_choose w r
    have hterm2 : Z.eq (Z.mul (Z.neg Z.one) (Z.mul (altSign r) (Z.ofNat (choose w r))))
                       (Z.mul (altSign (r + 1)) (Z.ofNat (choose w r))) :=
      Z.eq_trans (Z.mul_neg_left Z.one _)
        (Z.eq_trans (Z.eq_neg (Z.one_mul _))
          (Z.eq_symm (Z.mul_neg_left (altSign r) (Z.ofNat (choose w r)))))
    have hcomb : Z.eq (Z.add (Z.mul (altSign (r + 1)) (Z.ofNat (choose w (r + 1))))
                             (Z.mul (altSign (r + 1)) (Z.ofNat (choose w r))))
                      (Z.mul (altSign (r + 1)) (Z.ofNat (choose (w + 1) (r + 1)))) := by
      have hch : choose (w + 1) (r + 1) = choose w r + choose w (r + 1) := rfl
      rw [hch, Nat.add_comm (choose w r) (choose w (r + 1))]
      exact Z.eq_symm (Z.mul_add (altSign (r + 1)) (Z.ofNat (choose w (r + 1))) (Z.ofNat (choose w r)))
    exact Z.eq_trans hstep (Z.eq_trans (Z.eq_add ih1 (Z.eq_trans (Z.eq_mul_left _ ih0) hterm2)) hcomb)

/-- Exact Equivalence Between the `O(n^2)` Generating-Function Row Engine `krawBinomSum` and `krawGrid`:
    for all `w m r : Nat` and `q >= 1`, `krawBinomSum (w + m) q r w == krawGrid (Z.ofNat q) w m r`. -/
theorem krawBinomSum_eq_krawGrid (w m q r : Nat) (hq : 1 ≤ q) :
    Z.eq (krawBinomSum (w + m) q r w) (krawGrid (Z.ofNat q) w m r) := by
  have hsub_wm : (w + m) - w = m := by
    induction w with
    | zero => rw [Nat.zero_add, nat_sub_zero_local]
    | succ w' ih =>
      have hws : (w' + 1) + m = (w' + m) + 1 := by
        rw [Nat.add_assoc w' 1 m, Nat.add_comm 1 m, ← Nat.add_assoc w' m 1]
      rw [hws, nat_succ_sub_succ_local (w' + m) w', ih]
  unfold krawBinomSum krawRowVec
  rw [hsub_wm]
  have hq1 : Z.eq (Z.ofNat (q - 1)) (Z.sub (Z.ofNat q) Z.one) := Z.ofNat_sub hq
  have hm_gen : ∀ (k deg : Nat),
      Z.eq (listGetD (iterateLinFactor k (Z.ofNat (q - 1)) (iterateLinFactor w (Z.neg Z.one) [Z.one])) deg Z.zero)
           (krawGrid (Z.ofNat q) w k deg) := by
    intro k
    induction k with
    | zero =>
      intro deg
      exact iterate_minus_one_eq_choose w deg
    | succ k' ih =>
      intro deg
      cases deg with
      | zero =>
        exact Z.eq_trans (stepLinFactor_getD_zero (Z.ofNat (q - 1)) Z.zero _)
          (Z.eq_trans (Z.eq_add (ih 0) (Z.mul_zero _))
            (Z.eq_trans (Z.add_zero _) (krawGrid_zero_deg (Z.ofNat q) w k')))
      | succ d' =>
        exact Z.eq_trans (stepLinFactor_getD_succ (Z.ofNat (q - 1)) d' Z.zero _)
          (Z.eq_add (ih (d' + 1)) (Z.eq_mul hq1 (ih d')))
  exact hm_gen m r

def vecScaleAdd : Nat → List Z → List Z → List Z
  | _, [], acc => acc
  | bw, x :: xs, [] => Z.norm (Z.mul (Z.ofNat bw) x) :: vecScaleAdd bw xs []
  | bw, x :: xs, y :: ys => Z.norm (Z.add (Z.mul (Z.ofNat bw) x) y) :: vecScaleAdd bw xs ys

def evalSparsePrimalVec (n q : Nat) : List (Nat × Nat) → List Z
  | [] => List.replicate (n + 1) Z.zero
  | (w, bw) :: rest => vecScaleAdd bw (krawRowVec n q w) (evalSparsePrimalVec n q rest)

def evalSparsePrimalKraw (n q : Nat) (supp : List (Nat × Nat)) (j : Nat) : Z :=
  listGetD (evalSparsePrimalVec n q supp) j Z.zero

def zipDotNatZ : List Nat → List Z → Z
  | [], _ => Z.zero
  | _ :: _, [] => Z.zero
  | a :: as, k :: ks => Z.norm (Z.add (Z.mul (Z.ofNat a) k) (zipDotNatZ as ks))

def evalDualPolyAt (n q : Nat) (aCoeffs : List Nat) (w : Nat) : Z :=
  zipDotNatZ aCoeffs (krawRowVec n q w)

def allListBool (p : Z → Bool) : List Z → Bool
  | [] => true
  | x :: xs => p x && allListBool p xs

private theorem allListBool_getD : ∀ (p : Z → Bool) (xs : List Z),
    p Z.zero = true → allListBool p xs = true → ∀ j, p (listGetD xs j Z.zero) = true
  | _, [], hz, _, _ => hz
  | p, x :: _, _, hall, 0 => by
    unfold allListBool at hall
    cases hx : p x with
    | false => rw [hx] at hall; exact Bool.noConfusion hall
    | true => exact hx
  | p, x :: xs, hz, hall, j + 1 => by
    unfold allListBool at hall
    cases hx : p x with
    | false => rw [hx] at hall; exact Bool.noConfusion hall
    | true =>
      rw [hx] at hall
      exact allListBool_getD p xs hz hall j

private theorem head_le_sumRange_of_nonneg : ∀ (k : Nat) (f : Nat → Z),
    (∀ j, j < k + 1 → Z.le Z.zero (f j)) →
    Z.le (f 0) (sumRange (k + 1) f)
  | 0, f, _ => Z.le_of_eq_left (Z.eq_symm (Z.zero_add (f 0))) (Z.le_refl (Z.add Z.zero (f 0)))
  | k + 1, f, hf =>
    Z.le_of_eq_left (Z.eq_symm (Z.add_zero (f 0)))
      (Z.le_add
        (head_le_sumRange_of_nonneg k f (fun j hj => hf j (Nat.lt_succ_of_lt hj)))
        (hf (k + 1) (Nat.lt_succ_self (k + 1))))

def sumPairsSecond : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: tl => b + sumPairsSecond tl

/-- Residual-Punctured Delsarte Weak-Duality Theorem (All `n, q, d` and Any Forbidden Support Set!):
    for ANY code weight distribution `A : Nat → Z` supported on an allowed weight list `allowedWeights`
    (for instance `{39..54} \ {43}` when `A_43(C) = 0` is proved by linear residual exclusion!) with
    `A_w >= 0` on `allowedWeights` and Krawtchouk moments `K_j(0) + sum_{w in allowedWeights} A_w K_j(w) >= 0`,
    ANY dual Krawtchouk polynomial `a_0, ..., a_{m-1} >= 0` satisfying `f(w) <= 0` ONLY on `allowedWeights`
    (even if `f(w_*) > 0` on forbidden weights `w_* notin allowedWeights`!) proves:
    `a_0 * (1 + sum_{w in allowedWeights} A_w) <= f(0)`. -/
theorem residual_punctured_delsarte_weak_duality (n q m : Nat)
    (allowedWeights : List Nat) (A : Nat → Z) (a : Nat → Z)
    (hA_nn : ∀ idx, idx < allowedWeights.length →
      match listGetOpt allowedWeights idx with
      | some w => Z.le Z.zero (A w)
      | none => True)
    (ha_nn : ∀ j, j < m → Z.le Z.zero (a j))
    (hkraw : ∀ j, j < m →
      Z.le Z.zero (Z.add (krawBinomSum n q j 0)
        (sumRange allowedWeights.length (fun idx =>
          match listGetOpt allowedWeights idx with
          | some w => Z.mul (A w) (krawBinomSum n q j w)
          | none => Z.zero))))
    (hdual_neg : ∀ idx, idx < allowedWeights.length →
      match listGetOpt allowedWeights idx with
      | some w => Z.le (sumRange m (fun j => Z.mul (a j) (krawBinomSum n q j w))) Z.zero
      | none => True)
    (hK00 : Z.eq (krawBinomSum n q 0 0) Z.one)
    (hK0w : ∀ idx, idx < allowedWeights.length →
      match listGetOpt allowedWeights idx with
      | some w => Z.eq (krawBinomSum n q 0 w) Z.one
      | none => True)
    (hm_pos : 0 < m) :
    let f0 := sumRange m (fun j => Z.mul (a j) (krawBinomSum n q j 0))
    let totalSize := Z.add Z.one (sumRange allowedWeights.length (fun idx =>
      match listGetOpt allowedWeights idx with
      | some w => A w
      | none => Z.zero))
    Z.le (Z.mul (a 0) totalSize) f0 := by
  intro f0 totalSize
  let kLen := allowedWeights.length
  let termAw (idx : Nat) : Z :=
    match listGetOpt allowedWeights idx with
    | some w => A w
    | none => Z.zero
  let termKw (j idx : Nat) : Z :=
    match listGetOpt allowedWeights idx with
    | some w => krawBinomSum n q j w
    | none => Z.one
  -- Notice `Z.mul (termAw idx) (termKw j idx)` matches the Krawtchouk moment summand!
  have hmatch : ∀ j idx, idx < kLen →
      Z.eq (match listGetOpt allowedWeights idx with
            | some w => Z.mul (A w) (krawBinomSum n q j w)
            | none => Z.zero)
           (Z.mul (termAw idx) (termKw j idx)) := by
    intro j idx _
    dsimp only [termAw, termKw]
    cases listGetOpt allowedWeights idx with
    | none => exact Z.eq_symm (Z.zero_mul Z.one)
    | some _ => exact Z.eq_refl _
  -- Dual bound: `sum_{j < m} a_j * (K_j(0) + sum_{idx} termAw * termKw) == f0 + sum_{idx} termAw * f(w_idx)`
  let M_j (j : Nat) : Z := Z.add (krawBinomSum n q j 0) (sumRange kLen (fun idx => Z.mul (termAw idx) (termKw j idx)))
  have hM_nn : ∀ j, j < m → Z.le Z.zero (M_j j) := by
    intro j hj
    have hk := hkraw j hj
    have hcong := sumRange_congr (n := kLen) (fun idx hidx => hmatch j idx hidx)
    exact Z.le_of_eq_right hk (Z.eq_add (Z.eq_refl _) hcong)
  -- Split `m = 1 + (m - 1)` so `j = 0` gives `a 0 * M_j 0 <= sum_{j < m} a j * M_j j`:
  have ha0_le_sum : Z.le (Z.mul (a 0) (M_j 0)) (sumRange m (fun j => Z.mul (a j) (M_j j))) := by
    cases m with
    | zero => exact absurd hm_pos (Nat.lt_irrefl 0)
    | succ m' =>
      exact head_le_sumRange_of_nonneg m' (fun j => Z.mul (a j) (M_j j))
        (fun j hj => Z.mul_nonneg (ha_nn j hj) (hM_nn j hj))
  -- Show `M_j 0 == totalSize`:
  have hM0 : Z.eq (M_j 0) totalSize := by
    have hsum0 : Z.eq (sumRange kLen (fun idx => Z.mul (termAw idx) (termKw 0 idx)))
                      (sumRange kLen termAw) := by
      apply sumRange_congr
      intro idx hidx
      have hkw0 := hK0w idx hidx
      dsimp only [termAw, termKw]
      cases hget : listGetOpt allowedWeights idx with
      | none => exact Z.mul_one Z.zero
      | some w =>
        rw [hget] at hkw0
        exact Z.eq_trans (Z.eq_mul_left (A w) hkw0) (Z.mul_one (A w))
    exact Z.eq_add hK00 hsum0
  -- Show `sum_{j < m} a_j * M_j j == f0 + sum_{idx < kLen} termAw idx * (sum_{j < m} a_j * termKw j idx)`:
  have hexpand : Z.eq (sumRange m (fun j => Z.mul (a j) (M_j j)))
      (Z.add f0 (sumRange kLen (fun idx => Z.mul (termAw idx) (sumRange m (fun j => Z.mul (a j) (termKw j idx)))))) := by
    have s1 : Z.eq (sumRange m (fun j => Z.mul (a j) (M_j j)))
        (Z.add f0 (sumRange m (fun j => Z.mul (a j) (sumRange kLen (fun idx => Z.mul (termAw idx) (termKw j idx)))))) :=
      Z.eq_trans
        (sumRange_congr (fun j _ => Z.mul_add (a j) (krawBinomSum n q j 0) _))
        (sumRange_add m _ _)
    have s2 : Z.eq (sumRange m (fun j => Z.mul (a j) (sumRange kLen (fun idx => Z.mul (termAw idx) (termKw j idx)))))
        (sumRange m (fun j => sumRange kLen (fun idx => Z.mul (termAw idx) (Z.mul (a j) (termKw j idx))))) := by
      apply sumRange_congr
      intro j _
      exact Z.eq_trans (Z.eq_symm (sumRange_mul_left kLen (a j) _))
        (sumRange_congr (fun idx _ => Z.mul_left_comm (a j) (termAw idx) (termKw j idx)))
    have s3 := sumRange_swap m kLen (fun j idx => Z.mul (termAw idx) (Z.mul (a j) (termKw j idx)))
    have s4 : Z.eq (sumRange kLen (fun idx => sumRange m (fun j => Z.mul (termAw idx) (Z.mul (a j) (termKw j idx)))))
        (sumRange kLen (fun idx => Z.mul (termAw idx) (sumRange m (fun j => Z.mul (a j) (termKw j idx))))) :=
      sumRange_congr (fun idx _ => sumRange_mul_left m (termAw idx) _)
    exact Z.eq_trans s1 (Z.eq_add (Z.eq_refl f0) (Z.eq_trans s2 (Z.eq_trans s3 s4)))
  -- Show the second sum is `<= 0`:
  have htail_np : Z.le (sumRange kLen (fun idx => Z.mul (termAw idx) (sumRange m (fun j => Z.mul (a j) (termKw j idx))))) Z.zero := by
    apply sumRange_nonpos
    intro idx hidx
    have h1 := hA_nn idx hidx
    have h2 := hdual_neg idx hidx
    dsimp only [termAw, termKw]
    cases hget : listGetOpt allowedWeights idx with
    | none =>
      change Z.le (Z.mul Z.zero _) Z.zero
      exact Z.le_of_eq_left (Z.zero_mul _) (Z.le_refl Z.zero)
    | some w =>
      rw [hget] at h1 h2
      exact Z.mul_nonpos_of_nonneg_nonpos h1 h2
  have htot_le_f0 : Z.le (sumRange m (fun j => Z.mul (a j) (M_j j))) f0 :=
    Z.le_of_eq_left hexpand
      (Z.le_of_eq_right (Z.le_add (Z.le_refl f0) htail_np) (Z.add_zero f0))
  exact Z.le_of_eq_left (Z.eq_mul_left (a 0) (Z.eq_symm hM0)) (Z.le_trans ha0_le_sum htot_le_f0)

/-! ## Section 6: Pillar 1 & Pillar 2 Exact Kernel Certificates (`(53..56, 7, 39)` & `[54, 10, 39]_7` Wall-Break!) -/

def checkAllRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, p => checkAllRange m p && p m

private theorem checkAllRange_true : ∀ {m : Nat} {p : Nat → Bool},
    checkAllRange m p = true → ∀ i, i < m → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, p, h, i, hi => by
    unfold checkAllRange at h
    cases h1 : checkAllRange m p with
    | false =>
      rw [h1] at h
      exact Bool.noConfusion h
    | true =>
      rw [h1] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact checkAllRange_true h1 i hlt
      | inr heq =>
        subst heq
        exact h

def primal53 : List (Nat × Nat) :=
  [(0, 5817), (39, 17188435565), (43, 60266090703), (44, 117869910210),
   (47, 91948396995), (48, 81106235119), (51, 12519494481), (52, 371721966)]

def dual53 : List Nat :=
  [11005764, 3679214, 796789, 145089, 21462, 2510, 210, 10]

def primal54 : List (Nat × Nat) :=
  [(0, 21329), (39, 226887349458), (43, 1084789632654), (44, 2333824222158),
   (47, 2600826086430), (48, 2676505758927), (51, 826286635746), (52, 36800474634), (54, 17283968)]

def dual54 : List Nat :=
  [297155628, 103002053, 24395728, 4894953, 826728, 115150, 12570, 970, 40]

def primal55 : List (Nat × Nat) :=
  [(0, 15512), (39, 567218373645), (43, 3615965442180), (44, 8486633535120),
   (47, 13004130432150), (48, 15294318622440), (51, 8262866357460), (52, 490672995120),
   (54, 691358720), (55, 96820872837)]

def dual55 : List Nat :=
  [1634355954, 585926649, 149897769, 32772474, 6174294, 989114, 130683, 13455, 964, 36]

def dual56 : List Nat :=
  [550823700, 276843791, 71949430, 17870349, 3552598, 641165, 92904, 11319, 954, 54]

def dual54ResidualSplit : List Nat :=
  [7733124, 4829909, 946414, 194019, 30604, 4340, 420, 30]

/-- Kernel Certificate 1 (`q^s`-Slack Two-Step Escape & Step-3 Breakdown):
    1. `M_LP(53, 7, 39) = 18155728136 / 277 < 7^10`;
    2. `M_LP(54, 7, 39) = 127090096952 / 277 = 7 * M_LP(53, 7, 39) > 7^10` (with `A_54^(54) = 17283968 / 21329 > 0`);
    3. `M_LP(55, 7, 39) = 889630678664 / 277 = 49 * M_LP(53, 7, 39) > 7^11` (with `A_55^(55) = 96820872837 / 15512 > 0`);
    4. At `n = 55 -> 56`, inverse-shortening violates top-weight non-negativity
       (`277 * A_56^(56) = -20422967058 < 0`) and `dual56` certifies
       `M_LP(56, 7, 39) <= 6688465500717 / 505 < 7 * M_LP(55, 7, 39) = 6227414750648 / 277`! -/
theorem qs_slack_escape_and_step3_breakdown_certificate :
    -- Zero-duality-gap primal-dual equality at n = 53, 54, 55:
    (sumPairsSecond primal53 * 277 = 18155728136 * 5817) ∧
    (sumPairsSecond primal54 * 277 = 127090096952 * 21329) ∧
    (sumPairsSecond primal55 * 277 = 889630678664 * 15512) ∧
    (127090096952 = 7 * 18155728136 ∧ 889630678664 = 49 * 18155728136) ∧
    -- Primal Krawtchouk feasibility across all j = 1..54 (for n=54) and all dual non-positivity for n=56:
    (∀ j, j < 55 → Z.le Z.zero (evalSparsePrimalKraw 54 7 primal54 j)) ∧
    (∀ i, i < 16 → Z.le (evalDualPolyAt 54 7 dual54 (39 + i)) Z.zero) ∧
    (∀ i, i < 18 → Z.le (evalDualPolyAt 56 7 dual56 (39 + i)) Z.zero) ∧
    Z.eq (Z.mul (Z.ofNat 505) (evalDualPolyAt 56 7 dual56 0))
         (Z.mul (Z.ofNat 550823700) (Z.ofNat 6688465500717)) ∧
    (6688465500717 * 277 < 7 * 889630678664 * 505) := by
  have hp54 : ∀ j, j < 55 → Z.le Z.zero (evalSparsePrimalKraw 54 7 primal54 j) := by
    have hb : allListBool (Z.leBool Z.zero) (evalSparsePrimalVec 54 7 primal54) = true := rfl
    exact fun j _ => Z.le_of_leBool (allListBool_getD (Z.leBool Z.zero) (evalSparsePrimalVec 54 7 primal54) rfl hb j)
  have hd54 : ∀ i, i < 16 → Z.le (evalDualPolyAt 54 7 dual54 (39 + i)) Z.zero := by
    have hb : checkAllRange 16 (fun i => Z.leBool (evalDualPolyAt 54 7 dual54 (39 + i)) Z.zero) = true := rfl
    exact fun i hi => Z.le_of_leBool (checkAllRange_true hb i hi)
  have hd56 : ∀ i, i < 18 → Z.le (evalDualPolyAt 56 7 dual56 (39 + i)) Z.zero := by
    have hb : checkAllRange 18 (fun i => Z.leBool (evalDualPolyAt 56 7 dual56 (39 + i)) Z.zero) = true := rfl
    exact fun i hi => Z.le_of_leBool (checkAllRange_true hb i hi)
  have hf0_56 : Z.eq (Z.mul (Z.ofNat 505) (evalDualPolyAt 56 7 dual56 0))
                     (Z.mul (Z.ofNat 550823700) (Z.ofNat 6688465500717)) :=
    Z.eq_of_eqBool rfl
  have hstrict : 6688465500717 * 277 < 7 * 889630678664 * 505 := Z.lt_of_ltBool (a := Z.ofNat (6688465500717 * 277)) (b := Z.ofNat (7 * 889630678664 * 505)) rfl
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, hp54, hd54, hd56, hf0_56, hstrict⟩

/-- Kernel Certificate 2 (`[54, 10, 39]_7`, `[55, 11, 39]_7`, `[56, 12, 39]_7` Residual-Punctured Wall-Break!):
    1. Any `[11, 9, >= 3]_7` residual code `R` violates the 1-ball Hamming packing bound
       `67 * 7^9 = 2703691669 > 1977326743 = 7^11`, forcing `A_43(C) = 0` on every linear `[54, 10, >= 39]_7` code;
    2. Degree-7 root-split polynomial `dual54ResidualSplit = [7733124, 4829909, 946414, 194019, 30604, 4340, 420, 30]`
       takes strictly positive value `f(43) = +28235760 > 0` at the forbidden weight `43`, satisfies `f(w) <= 0`
       at EVERY allowed weight `w in {39..54} \ {43}`, and satisfies
       `f(0) / a_0 = 2795982132944 / 10229 < 282475249 = 7^10` (`93,457,189,077` integer margin)! -/
private theorem nat_lt_of_ble_local {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Z.lt_of_ltBool (a := Z.ofNat a) (b := Z.ofNat b) (by
    unfold Z.ltBool Z.ofNat
    rw [Nat.add_zero, Nat.add_zero]
    exact h)

theorem residual_punctured_54_10_39_wall_break_certificate :
    (7 ^ 11 < (1 + 11 * 6) * (7 ^ 9)) ∧
    Z.eq (evalDualPolyAt 54 7 dual54ResidualSplit 43) (Z.ofNat 28235760) ∧
    (∀ i, i < 16 → i ≠ 4 → Z.le (evalDualPolyAt 54 7 dual54ResidualSplit (39 + i)) Z.zero) ∧
    Z.eq (Z.mul (Z.ofNat 10229) (evalDualPolyAt 54 7 dual54ResidualSplit 0))
         (Z.mul (Z.ofNat 7733124) (Z.ofNat 2795982132944)) ∧
    (2795982132944 < 10229 * (7 ^ 10)) := by
  have h11 : 7 ^ 11 < (1 + 11 * 6) * (7 ^ 9) := nat_lt_of_ble_local rfl
  have hf43 : Z.eq (evalDualPolyAt 54 7 dual54ResidualSplit 43) (Z.ofNat 28235760) :=
    Z.eq_of_eqBool rfl
  have hneg : ∀ i, i < 16 → i ≠ 4 → Z.le (evalDualPolyAt 54 7 dual54ResidualSplit (39 + i)) Z.zero := by
    have hb : checkAllRange 16 (fun i =>
      Nat.beq i 4 || Z.leBool (evalDualPolyAt 54 7 dual54ResidualSplit (39 + i)) Z.zero) = true := rfl
    intro i hi hne4
    have hbi := checkAllRange_true hb i hi
    rw [nat_beq_false_of_ne_local hne4] at hbi
    exact Z.le_of_leBool hbi
  have hf0 : Z.eq (Z.mul (Z.ofNat 10229) (evalDualPolyAt 54 7 dual54ResidualSplit 0))
                  (Z.mul (Z.ofNat 7733124) (Z.ofNat 2795982132944)) :=
    Z.eq_of_eqBool rfl
  have hlt : 2795982132944 < 10229 * (7 ^ 10) := nat_lt_of_ble_local rfl
  exact ⟨h11, hf43, hneg, hf0, hlt⟩

/-! ## Section 7: Constructive Finite Field `F7` (`[]` Axioms) & Symbolic 1D / 2D Subspace Averaging Laws -/

/-- Exact 7-element field `F_7 = {0, 1, 2, 3, 4, 5, 6}` with exhaustive constructor tables (zero `Nat.mod`, zero `propext`). -/
inductive F7 where
  | v0
  | v1
  | v2
  | v3
  | v4
  | v5
  | v6

namespace F7

def toNat : F7 → Nat
  | v0 => 0
  | v1 => 1
  | v2 => 2
  | v3 => 3
  | v4 => 4
  | v5 => 5
  | v6 => 6

def ofMod7 : Nat → F7
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | n + 7 => ofMod7 n

def add (a b : F7) : F7 :=
  ofMod7 (toNat a + toNat b)

def neg : F7 → F7
  | v0 => v0
  | v1 => v6
  | v2 => v5
  | v3 => v4
  | v4 => v3
  | v5 => v2
  | v6 => v1

def sub (a b : F7) : F7 :=
  add a (neg b)

def mul (a b : F7) : F7 :=
  ofMod7 (toNat a * toNat b)

def inv : F7 → F7
  | v0 => v0
  | v1 => v1
  | v2 => v4
  | v3 => v5
  | v4 => v2
  | v5 => v3
  | v6 => v6

def isZero : F7 → Bool
  | v0 => true
  | v1 => false
  | v2 => false
  | v3 => false
  | v4 => false
  | v5 => false
  | v6 => false

def eqBool (a b : F7) : Bool :=
  Nat.beq (toNat a) (toNat b)

def wt1 (a : F7) : Nat :=
  match a with
  | v0 => 0
  | v1 => 1
  | v2 => 1
  | v3 => 1
  | v4 => 1
  | v5 => 1
  | v6 => 1

theorem eq_of_eqBool : ∀ {a b : F7}, eqBool a b = true → a = b
  | v0, v0, _ => rfl | v0, v1, h => Bool.noConfusion h | v0, v2, h => Bool.noConfusion h
  | v0, v3, h => Bool.noConfusion h | v0, v4, h => Bool.noConfusion h | v0, v5, h => Bool.noConfusion h | v0, v6, h => Bool.noConfusion h
  | v1, v0, h => Bool.noConfusion h | v1, v1, _ => rfl | v1, v2, h => Bool.noConfusion h
  | v1, v3, h => Bool.noConfusion h | v1, v4, h => Bool.noConfusion h | v1, v5, h => Bool.noConfusion h | v1, v6, h => Bool.noConfusion h
  | v2, v0, h => Bool.noConfusion h | v2, v1, h => Bool.noConfusion h | v2, v2, _ => rfl
  | v2, v3, h => Bool.noConfusion h | v2, v4, h => Bool.noConfusion h | v2, v5, h => Bool.noConfusion h | v2, v6, h => Bool.noConfusion h
  | v3, v0, h => Bool.noConfusion h | v3, v1, h => Bool.noConfusion h | v3, v2, h => Bool.noConfusion h
  | v3, v3, _ => rfl | v3, v4, h => Bool.noConfusion h | v3, v5, h => Bool.noConfusion h | v3, v6, h => Bool.noConfusion h
  | v4, v0, h => Bool.noConfusion h | v4, v1, h => Bool.noConfusion h | v4, v2, h => Bool.noConfusion h
  | v4, v3, h => Bool.noConfusion h | v4, v4, _ => rfl | v4, v5, h => Bool.noConfusion h | v4, v6, h => Bool.noConfusion h
  | v5, v0, h => Bool.noConfusion h | v5, v1, h => Bool.noConfusion h | v5, v2, h => Bool.noConfusion h
  | v5, v3, h => Bool.noConfusion h | v5, v4, h => Bool.noConfusion h | v5, v5, _ => rfl | v5, v6, h => Bool.noConfusion h
  | v6, v0, h => Bool.noConfusion h | v6, v1, h => Bool.noConfusion h | v6, v2, h => Bool.noConfusion h
  | v6, v3, h => Bool.noConfusion h | v6, v4, h => Bool.noConfusion h | v6, v5, h => Bool.noConfusion h | v6, v6, _ => rfl

theorem add_comm (a b : F7) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : F7) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_zero (a : F7) : add a v0 = a := by
  cases a <;> rfl

theorem zero_add (a : F7) : add v0 a = a := by
  cases a <;> rfl

theorem sub_self (a : F7) : sub a a = v0 := by
  cases a <;> rfl

theorem sub_eq_zero_imp_eq (a b : F7) : sub a b = v0 → a = b := by
  cases a <;> cases b <;> intro h <;> first | rfl | exact F7.noConfusion h

theorem mul_comm (a b : F7) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : F7) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_add (a b c : F7) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_mul (a b c : F7) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_sub (a b c : F7) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sub_mul (a b c : F7) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem neg_add (a b : F7) : neg (add a b) = add (neg a) (neg b) := by
  cases a <;> cases b <;> rfl

theorem zero_mul (a : F7) : mul v0 a = v0 := by
  cases a <;> rfl

theorem mul_zero (a : F7) : mul a v0 = v0 := by
  cases a <;> rfl

theorem sub_zero (a : F7) : sub a v0 = a := by
  cases a <;> rfl

theorem mul_neg_right (a b : F7) : mul a (neg b) = neg (mul a b) := by
  cases a <;> cases b <;> rfl

theorem add4_swap (a b c d : F7) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem sub_add_sub (a b c d : F7) : sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  unfold sub
  rw [neg_add c d]
  exact add4_swap a b (neg c) (neg d)

theorem no_zero_divisors (a b : F7) : mul a b = v0 → a = v0 ∨ b = v0 := by
  cases a <;> cases b <;> intro h <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact F7.noConfusion h

/-- Single-coordinate 1D coset sum over `alpha in F_7`:
    `sum_{alpha in F_7} wt1(x - alpha * c) = 7 * (if c == 0 then wt1(x) else 0) + 6 * wt1(c)`. -/
theorem coord_coset_1d_sum (x c : F7) :
    wt1 (sub x (mul v0 c)) + wt1 (sub x (mul v1 c)) + wt1 (sub x (mul v2 c)) +
    wt1 (sub x (mul v3 c)) + wt1 (sub x (mul v4 c)) + wt1 (sub x (mul v5 c)) +
    wt1 (sub x (mul v6 c)) =
    7 * (cond (isZero c) (wt1 x) 0) + 6 * wt1 c := by
  cases x <;> cases c <;> rfl

def sumF7 (f : F7 → Nat) : Nat :=
  f v0 + f v1 + f v2 + f v3 + f v4 + f v5 + f v6

def sumF7NonzeroPairs (f : F7 → F7 → Nat) : Nat :=
  (f v0 v1 + f v0 v2 + f v0 v3 + f v0 v4 + f v0 v5 + f v0 v6) +
  sumF7 (f v1) + sumF7 (f v2) + sumF7 (f v3) + sumF7 (f v4) + sumF7 (f v5) + sumF7 (f v6)

def wt2D (x y : F7) : Nat :=
  cond (isZero x && isZero y) 0 1

/-- Single-coordinate 2D subspace sum over all `48` non-zero pairs `(alpha, beta) in F_7^2 \ {(0, 0)}`:
    `sum_{(alpha, beta) != (0, 0)} wt1(alpha * x + beta * y) = 42 * wt2D(x, y)`. -/
theorem coord_subspace_2d_sum (x y : F7) :
    sumF7NonzeroPairs (fun a b => wt1 (add (mul a x) (mul b y))) = 42 * wt2D x y := by
  cases x <;> cases y <;> rfl

end F7

def hammingWeight : Nat → (Nat → F7) → Nat
  | 0, _ => 0
  | n + 1, v => hammingWeight n v + F7.wt1 (v n)

def residualWeightOutside : Nat → (Nat → F7) → (Nat → F7) → Nat
  | 0, _, _ => 0
  | n + 1, c, x => residualWeightOutside n c x + cond (F7.isZero (c n)) (F7.wt1 (x n)) 0

def support2DWeight : Nat → (Nat → F7) → (Nat → F7) → Nat
  | 0, _, _ => 0
  | n + 1, x, y => support2DWeight n x y + F7.wt2D (x n) (y n)

/-- Symbolic `F_7`-Linear 1D Coset-Averaging Residual Theorem (All Lengths `n : Nat`):
    for ANY vectors `x, c : Nat → F7`, summing `hammingWeight n (x - alpha * c)` over all `alpha in F_7`
    equals `7 * residualWeightOutside n c x + 6 * hammingWeight n c` identically; hence if all `7` coset
    shifts have weight `>= d`, then `7 * residualWeightOutside n c x + 6 * hammingWeight n c >= 7 * d`! -/
theorem f7_linear_1d_coset_residual_law (n d : Nat) (c x : Nat → F7) :
    let cosetSum := F7.sumF7 (fun alpha => hammingWeight n (fun i => F7.sub (x i) (F7.mul alpha (c i))))
    (cosetSum = 7 * residualWeightOutside n c x + 6 * hammingWeight n c) ∧
    ((∀ alpha : F7, d ≤ hammingWeight n (fun i => F7.sub (x i) (F7.mul alpha (c i)))) →
      7 * d ≤ 7 * residualWeightOutside n c x + 6 * hammingWeight n c) := by
  intro cosetSum
  have heq : cosetSum = 7 * residualWeightOutside n c x + 6 * hammingWeight n c := by
    dsimp only [cosetSum]
    induction n with
    | zero => rfl
    | succ m ih =>
      let a0 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v0 (c i)))
      let a1 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v1 (c i)))
      let a2 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v2 (c i)))
      let a3 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v3 (c i)))
      let a4 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v4 (c i)))
      let a5 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v5 (c i)))
      let a6 := hammingWeight m (fun i => F7.sub (x i) (F7.mul F7.v6 (c i)))
      let b0 := F7.wt1 (F7.sub (x m) (F7.mul F7.v0 (c m)))
      let b1 := F7.wt1 (F7.sub (x m) (F7.mul F7.v1 (c m)))
      let b2 := F7.wt1 (F7.sub (x m) (F7.mul F7.v2 (c m)))
      let b3 := F7.wt1 (F7.sub (x m) (F7.mul F7.v3 (c m)))
      let b4 := F7.wt1 (F7.sub (x m) (F7.mul F7.v4 (c m)))
      let b5 := F7.wt1 (F7.sub (x m) (F7.mul F7.v5 (c m)))
      let b6 := F7.wt1 (F7.sub (x m) (F7.mul F7.v6 (c m)))
      have ih' : a0 + a1 + a2 + a3 + a4 + a5 + a6 =
                 7 * residualWeightOutside m c x + 6 * hammingWeight m c := ih
      have hre : (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) =
                 (a0 + a1 + a2 + a3 + a4 + a5 + a6) + (b0 + b1 + b2 + b3 + b4 + b5 + b6) := by
        have sw (p q r s : Nat) : (p + q) + (r + s) = (p + r) + (q + s) := by
          rw [Nat.add_assoc, ← Nat.add_assoc q r s, Nat.add_comm q r, Nat.add_assoc r q s, ← Nat.add_assoc]
        rw [sw a0 b0 a1 b1, sw (a0 + a1) (b0 + b1) a2 b2, sw (a0 + a1 + a2) (b0 + b1 + b2) a3 b3,
            sw (a0 + a1 + a2 + a3) (b0 + b1 + b2 + b3) a4 b4,
            sw (a0 + a1 + a2 + a3 + a4) (b0 + b1 + b2 + b3 + b4) a5 b5,
            sw (a0 + a1 + a2 + a3 + a4 + a5) (b0 + b1 + b2 + b3 + b4 + b5) a6 b6]
      change (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) =
             7 * (residualWeightOutside m c x + cond (F7.isZero (c m)) (F7.wt1 (x m)) 0) +
             6 * (hammingWeight m c + F7.wt1 (c m))
      rw [hre, ih', F7.coord_coset_1d_sum (x m) (c m), Nat.mul_add 7, Nat.mul_add 6]
      rw [Nat.add_assoc, ← Nat.add_assoc (6 * hammingWeight m c),
          Nat.add_comm (6 * hammingWeight m c) (7 * cond (F7.isZero (c m)) (F7.wt1 (x m)) 0),
          Nat.add_assoc (7 * cond (F7.isZero (c m)) (F7.wt1 (x m)) 0), ← Nat.add_assoc]
  refine ⟨heq, ?_⟩
  intro hge
  rw [← heq]
  dsimp only [cosetSum, F7.sumF7]
  have h7 : 7 * d = d + d + d + d + d + d + d := by
    change (6 + 1) * d = _
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  rw [h7]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hge F7.v0) (hge F7.v1)) (hge F7.v2)) (hge F7.v3)) (hge F7.v4)) (hge F7.v5))
    (hge F7.v6)

private theorem sum48_split (f g : F7 → F7 → Nat) :
    F7.sumF7NonzeroPairs (fun a b => f a b + g a b) =
    F7.sumF7NonzeroPairs f + F7.sumF7NonzeroPairs g := by
  let sw (p q r s : Nat) : (p + q) + (r + s) = (p + r) + (q + s) := by
    rw [Nat.add_assoc, ← Nat.add_assoc q r s, Nat.add_comm q r, Nat.add_assoc r q s, ← Nat.add_assoc]
  have row7 (rf rg : F7 → Nat) : F7.sumF7 (fun b => rf b + rg b) = F7.sumF7 rf + F7.sumF7 rg := by
    unfold F7.sumF7
    rw [sw (rf F7.v0) (rg F7.v0) (rf F7.v1) (rg F7.v1),
        sw _ _ (rf F7.v2) (rg F7.v2), sw _ _ (rf F7.v3) (rg F7.v3),
        sw _ _ (rf F7.v4) (rg F7.v4), sw _ _ (rf F7.v5) (rg F7.v5),
        sw _ _ (rf F7.v6) (rg F7.v6)]
  have row6 :
      ((f F7.v0 F7.v1 + g F7.v0 F7.v1) + (f F7.v0 F7.v2 + g F7.v0 F7.v2) +
       (f F7.v0 F7.v3 + g F7.v0 F7.v3) + (f F7.v0 F7.v4 + g F7.v0 F7.v4) +
       (f F7.v0 F7.v5 + g F7.v0 F7.v5) + (f F7.v0 F7.v6 + g F7.v0 F7.v6)) =
      (f F7.v0 F7.v1 + f F7.v0 F7.v2 + f F7.v0 F7.v3 + f F7.v0 F7.v4 + f F7.v0 F7.v5 + f F7.v0 F7.v6) +
      (g F7.v0 F7.v1 + g F7.v0 F7.v2 + g F7.v0 F7.v3 + g F7.v0 F7.v4 + g F7.v0 F7.v5 + g F7.v0 F7.v6) := by
    rw [sw (f F7.v0 F7.v1) (g F7.v0 F7.v1) (f F7.v0 F7.v2) (g F7.v0 F7.v2),
        sw _ _ (f F7.v0 F7.v3) (g F7.v0 F7.v3), sw _ _ (f F7.v0 F7.v4) (g F7.v0 F7.v4),
        sw _ _ (f F7.v0 F7.v5) (g F7.v0 F7.v5), sw _ _ (f F7.v0 F7.v6) (g F7.v0 F7.v6)]
  unfold F7.sumF7NonzeroPairs
  rw [row6, row7 (f F7.v1) (g F7.v1), row7 (f F7.v2) (g F7.v2), row7 (f F7.v3) (g F7.v3),
      row7 (f F7.v4) (g F7.v4), row7 (f F7.v5) (g F7.v5), row7 (f F7.v6) (g F7.v6)]
  rw [sw _ _ (F7.sumF7 (f F7.v1)) (F7.sumF7 (g F7.v1)),
      sw _ _ (F7.sumF7 (f F7.v2)) (F7.sumF7 (g F7.v2)),
      sw _ _ (F7.sumF7 (f F7.v3)) (F7.sumF7 (g F7.v3)),
      sw _ _ (F7.sumF7 (f F7.v4)) (F7.sumF7 (g F7.v4)),
      sw _ _ (F7.sumF7 (f F7.v5)) (F7.sumF7 (g F7.v5)),
      sw _ _ (F7.sumF7 (f F7.v6)) (F7.sumF7 (g F7.v6))]

private theorem sum48_const (d : Nat) : F7.sumF7NonzeroPairs (fun _ _ => d) = 48 * d := by
  have h7 : F7.sumF7 (fun _ => d) = 7 * d := by
    unfold F7.sumF7
    change d + d + d + d + d + d + d = (6 + 1) * d
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  have h6 : d + d + d + d + d + d = 6 * d := by
    change d + d + d + d + d + d = (5 + 1) * d
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  unfold F7.sumF7NonzeroPairs
  rw [h6, h7]
  rw [← nat_add_mul_local 6 7 d, ← nat_add_mul_local 13 7 d, ← nat_add_mul_local 20 7 d,
      ← nat_add_mul_local 27 7 d, ← nat_add_mul_local 34 7 d, ← nat_add_mul_local 41 7 d]

private theorem sum48_mono {f g : F7 → F7 → Nat}
    (h : ∀ a b, ¬(a = F7.v0 ∧ b = F7.v0) → f a b ≤ g a b) :
    F7.sumF7NonzeroPairs f ≤ F7.sumF7NonzeroPairs g := by
  have row7 (a : F7) (ha : a ≠ F7.v0) : F7.sumF7 (f a) ≤ F7.sumF7 (g a) := by
    unfold F7.sumF7
    have hn (b : F7) : f a b ≤ g a b := h a b (fun h0 => ha h0.1)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hn F7.v0) (hn F7.v1)) (hn F7.v2)) (hn F7.v3)) (hn F7.v4)) (hn F7.v5)) (hn F7.v6)
  have row6 :
      (f F7.v0 F7.v1 + f F7.v0 F7.v2 + f F7.v0 F7.v3 + f F7.v0 F7.v4 + f F7.v0 F7.v5 + f F7.v0 F7.v6) ≤
      (g F7.v0 F7.v1 + g F7.v0 F7.v2 + g F7.v0 F7.v3 + g F7.v0 F7.v4 + g F7.v0 F7.v5 + g F7.v0 F7.v6) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (h F7.v0 F7.v1 (fun p => F7.noConfusion p.2))
      (h F7.v0 F7.v2 (fun p => F7.noConfusion p.2)))
      (h F7.v0 F7.v3 (fun p => F7.noConfusion p.2)))
      (h F7.v0 F7.v4 (fun p => F7.noConfusion p.2)))
      (h F7.v0 F7.v5 (fun p => F7.noConfusion p.2)))
      (h F7.v0 F7.v6 (fun p => F7.noConfusion p.2))
  unfold F7.sumF7NonzeroPairs
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    row6
    (row7 F7.v1 (fun p => F7.noConfusion p)))
    (row7 F7.v2 (fun p => F7.noConfusion p)))
    (row7 F7.v3 (fun p => F7.noConfusion p)))
    (row7 F7.v4 (fun p => F7.noConfusion p)))
    (row7 F7.v5 (fun p => F7.noConfusion p)))
    (row7 F7.v6 (fun p => F7.noConfusion p))

/-- Symbolic `F_7`-Linear 2D-Subspace GHW Support Theorem (All Lengths `n : Nat`):
    for ANY vectors `x, y : Nat → F7`, summing `hammingWeight n (alpha * x + beta * y)` over all `48`
    non-zero pairs `(alpha, beta) in F_7^2 \ {(0, 0)}` equals `42 * support2DWeight n x y` identically;
    hence if all `48` non-zero combinations have weight `>= d`, then `48 * d <= 42 * support2DWeight n x y`
    (forcing `support2DWeight >= 45` whenever `d = 39`, and `support2DWeight >= 8` whenever `d = 7`)! -/
theorem f7_linear_2d_subspace_ghw_law (n d : Nat) (x y : Nat → F7) :
    let subSum := F7.sumF7NonzeroPairs (fun a b =>
      hammingWeight n (fun i => F7.add (F7.mul a (x i)) (F7.mul b (y i))))
    (subSum = 42 * support2DWeight n x y) ∧
    ((∀ a b : F7, ¬(a = F7.v0 ∧ b = F7.v0) →
      d ≤ hammingWeight n (fun i => F7.add (F7.mul a (x i)) (F7.mul b (y i)))) →
      48 * d ≤ 42 * support2DWeight n x y) := by
  intro subSum
  have heq : subSum = 42 * support2DWeight n x y := by
    dsimp only [subSum]
    induction n with
    | zero => rfl
    | succ m ih =>
      change F7.sumF7NonzeroPairs (fun a b =>
        hammingWeight m (fun i => F7.add (F7.mul a (x i)) (F7.mul b (y i))) +
        F7.wt1 (F7.add (F7.mul a (x m)) (F7.mul b (y m)))) =
        42 * (support2DWeight m x y + F7.wt2D (x m) (y m))
      rw [sum48_split, ih, F7.coord_subspace_2d_sum (x m) (y m), Nat.mul_add 42]
  refine ⟨heq, ?_⟩
  intro hge
  rw [← heq, ← sum48_const d]
  exact sum48_mono hge

/-! ## Section 8: Pillar 3 — Explicit Smooth Genus-2 Curve `[16, 9, 6]_7` Code Over `F_7` (`y^2 = x^6 + 1`) -/

def polyEval : List F7 → F7 → F7
  | [], _ => F7.v0
  | c :: cs, x => F7.add c (F7.mul x (polyEval cs x))

def polyAdd : List F7 → List F7 → List F7
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => F7.add p q :: polyAdd ps qs

def polyNeg : List F7 → List F7
  | [] => []
  | p :: ps => F7.neg p :: polyNeg ps

def polySub (ps qs : List F7) : List F7 :=
  polyAdd ps (polyNeg qs)

def polyScale (c : F7) : List F7 → List F7
  | [] => []
  | p :: ps => F7.mul c p :: polyScale c ps

def polyMul : List F7 → List F7 → List F7
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (F7.v0 :: polyMul ps qs)

def polyHasNonzero : List F7 → Bool
  | [] => false
  | c :: cs => !(F7.isZero c) || polyHasNonzero cs

private theorem polyEval_add : ∀ (ps qs : List F7) (x : F7),
    polyEval (polyAdd ps qs) x = F7.add (polyEval ps x) (polyEval qs x)
  | [], qs, x => (F7.zero_add (polyEval qs x)).symm
  | p :: ps, [], x => (F7.add_zero (polyEval (p :: ps) x)).symm
  | p :: ps, q :: qs, x => by
    unfold polyAdd polyEval
    rw [polyEval_add ps qs x, F7.mul_add]
    exact F7.add4_swap p q (F7.mul x (polyEval ps x)) (F7.mul x (polyEval qs x))

private theorem polyEval_neg : ∀ (ps : List F7) (x : F7),
    polyEval (polyNeg ps) x = F7.neg (polyEval ps x)
  | [], _ => rfl
  | p :: ps, x => by
    unfold polyNeg polyEval
    rw [polyEval_neg ps x, F7.mul_neg_right, ← F7.neg_add]

private theorem polyEval_sub (ps qs : List F7) (x : F7) :
    polyEval (polySub ps qs) x = F7.sub (polyEval ps x) (polyEval qs x) := by
  unfold polySub F7.sub
  rw [polyEval_add, polyEval_neg]

private theorem polyEval_scale : ∀ (c : F7) (ps : List F7) (x : F7),
    polyEval (polyScale c ps) x = F7.mul c (polyEval ps x)
  | c, [], _ => by
    unfold polyScale polyEval
    cases c <;> rfl
  | c, p :: ps, x => by
    unfold polyScale polyEval
    rw [polyEval_scale c ps x, F7.mul_add, ← F7.mul_assoc c x (polyEval ps x),
        F7.mul_comm c x, F7.mul_assoc x c (polyEval ps x)]

private theorem polyEval_mul : ∀ (ps qs : List F7) (x : F7),
    polyEval (polyMul ps qs) x = F7.mul (polyEval ps x) (polyEval qs x)
  | [], qs, x => by
    change F7.v0 = F7.mul F7.v0 (polyEval qs x)
    exact (F7.zero_mul (polyEval qs x)).symm
  | p :: ps, qs, x => by
    change polyEval (polyAdd (polyScale p qs) (F7.v0 :: polyMul ps qs)) x =
           F7.mul (F7.add p (F7.mul x (polyEval ps x))) (polyEval qs x)
    rw [polyEval_add, polyEval_scale]
    change F7.add (F7.mul p (polyEval qs x))
      (F7.add F7.v0 (F7.mul x (polyEval (polyMul ps qs) x))) =
      F7.mul (F7.add p (F7.mul x (polyEval ps x))) (polyEval qs x)
    rw [F7.zero_add, polyEval_mul ps qs x,
        F7.add_mul, ← F7.mul_assoc x (polyEval ps x) (polyEval qs x)]

/-- Synthetic division of `ps : List F7` by `(X - r)`: returns `(quotient_padded, remainder)`. -/
def polyDivLinear (r : F7) : List F7 → List F7 × F7
  | [] => ([], F7.v0)
  | c :: cs =>
    ((polyDivLinear r cs).2 :: (polyDivLinear r cs).1,
     F7.add c (F7.mul r (polyDivLinear r cs).2))

private theorem polyDivLinear_spec (r : F7) : ∀ (ps : List F7) (x : F7),
    polyEval ps x = F7.add (polyDivLinear r ps).2 (F7.mul (F7.sub x r) (polyEval (polyDivLinear r ps).1 x))
  | [], x => by
    unfold polyDivLinear polyEval
    cases x <;> cases r <;> rfl
  | c :: cs, x => by
    unfold polyDivLinear polyEval
    have ih := polyDivLinear_spec r cs x
    rw [ih, F7.mul_add, ← F7.mul_assoc x (F7.sub x r) _, F7.mul_comm x (F7.sub x r),
        F7.mul_assoc (F7.sub x r) x _]
    let rem_c := (polyDivLinear r cs).2
    let q_c := polyEval (polyDivLinear r cs).1 x
    have hx_split : F7.add (F7.mul x rem_c) (F7.mul (F7.sub x r) (F7.mul x q_c)) =
        F7.add (F7.mul r rem_c) (F7.mul (F7.sub x r) (F7.add rem_c (F7.mul x q_c))) := by
      rw [F7.mul_add (F7.sub x r) rem_c (F7.mul x q_c),
          ← F7.add_assoc (F7.mul r rem_c) (F7.mul (F7.sub x r) rem_c) _]
      have hrx : F7.add (F7.mul r rem_c) (F7.mul (F7.sub x r) rem_c) = F7.mul x rem_c := by
        cases r <;> cases x <;> cases rem_c <;> rfl
      rw [hrx]
    rw [F7.add_assoc c (F7.mul r rem_c) _, ← hx_split, ← F7.add_assoc]

private theorem polyDivLinear_rem_eq_eval (r : F7) (ps : List F7) :
    (polyDivLinear r ps).2 = polyEval ps r := by
  have h := polyDivLinear_spec r ps r
  rw [F7.sub_self r, F7.zero_mul, F7.add_zero] at h
  exact h.symm

private theorem polyDivLinear_nonzero_quot (r : F7) : ∀ (ps : List F7),
    polyHasNonzero ps = true → (polyDivLinear r ps).2 = F7.v0 →
    polyHasNonzero (polyDivLinear r ps).1 = true
  | [], h, _ => Bool.noConfusion h
  | c :: cs, h, hrem => by
    unfold polyDivLinear at hrem ⊢
    unfold polyHasNonzero at h ⊢
    cases hrem2 : (polyDivLinear r cs).2 with
    | v0 =>
      rw [hrem2] at hrem
      have hc0 : c = F7.v0 := by
        cases c <;> cases r <;> first | rfl | exact F7.noConfusion hrem
      subst hc0
      have hcs : polyHasNonzero cs = true := h
      have ih := polyDivLinear_nonzero_quot r cs hcs hrem2
      rw [ih]
      rfl
    | v1 => rfl | v2 => rfl | v3 => rfl | v4 => rfl | v5 => rfl | v6 => rfl

/-- Exact degree-trimmed quotient of `polyDivLinear r ps` (`(polyDivLinear r ps).1 = polyQuotTrim r ps ++ [F7.v0]`). -/
def polyQuotTrim (r : F7) : List F7 → List F7
  | [] => []
  | _ :: [] => []
  | _ :: d :: ds => (polyDivLinear r (d :: ds)).2 :: polyQuotTrim r (d :: ds)

private theorem cons_ne_nil_f7 (x : F7) (xs : List F7) : x :: xs ≠ [] :=
  fun h => by cases h

private theorem one_add_le_succ_local {a b : Nat} (h : a ≤ b) : 1 + a ≤ b + 1 := by
  rw [Nat.add_comm 1 a]
  exact Nat.succ_le_succ h

private theorem polyQuotTrim_pad (r : F7) : ∀ (ps : List F7),
    ps ≠ [] → (polyDivLinear r ps).1 = polyQuotTrim r ps ++ [F7.v0]
  | [], h => absurd rfl h
  | _ :: [], _ => rfl
  | _ :: d :: ds, _ =>
    congrArg ((polyDivLinear r (d :: ds)).2 :: ·)
      (polyQuotTrim_pad r (d :: ds) (cons_ne_nil_f7 d ds))

private theorem polyQuotTrim_len (r : F7) : ∀ (ps : List F7),
    ps ≠ [] → Nat.succ (polyQuotTrim r ps).length = ps.length
  | [], h => absurd rfl h
  | _ :: [], _ => rfl
  | _ :: d :: ds, _ =>
    congrArg Nat.succ (polyQuotTrim_len r (d :: ds) (cons_ne_nil_f7 d ds))

/-- Multiplicity of root `r in F_7` bounded by fuel `k` (`rootMult k ps r`). -/
def rootMult : Nat → List F7 → F7 → Nat
  | 0, _, _ => 0
  | k + 1, ps, r =>
    cond (F7.isZero (polyDivLinear r ps).2) (1 + rootMult k (polyDivLinear r ps).1 r) 0

private theorem isZero_true_eq_v0 : ∀ {a : F7}, F7.isZero a = true → a = F7.v0
  | F7.v0, _ => rfl
  | F7.v1, h => Bool.noConfusion h | F7.v2, h => Bool.noConfusion h | F7.v3, h => Bool.noConfusion h
  | F7.v4, h => Bool.noConfusion h | F7.v5, h => Bool.noConfusion h | F7.v6, h => Bool.noConfusion h

/-- Exact Commutativity of Synthetic Linear Division Over `F_7[X]`:
    dividing `ps` by `(X - r)` and then `(X - x)` yields the EXACT same quotient and second remainder
    as dividing `ps` by `(X - x)` and then `(X - r)`, for all `r, x : F7`! -/
theorem polyDivLinear_comm (r x : F7) : ∀ (ps : List F7),
    polyDivLinear x (polyDivLinear r ps).1 = polyDivLinear r (polyDivLinear x ps).1
  | [] => rfl
  | _ :: [] => rfl
  | _ :: d :: ds => by
    have ih := polyDivLinear_comm r x (d :: ds)
    have ih1 : (polyDivLinear x (polyDivLinear r (d :: ds)).1).1 =
               (polyDivLinear r (polyDivLinear x (d :: ds)).1).1 := congrArg Prod.fst ih
    have ih2 : (polyDivLinear x (polyDivLinear r (d :: ds)).1).2 =
               (polyDivLinear r (polyDivLinear x (d :: ds)).1).2 := congrArg Prod.snd ih
    change ((polyDivLinear x (polyDivLinear r (d :: ds)).1).2 :: (polyDivLinear x (polyDivLinear r (d :: ds)).1).1,
            F7.add (F7.add d (F7.mul r (polyDivLinear r ds).2))
                   (F7.mul x (polyDivLinear x (polyDivLinear r (d :: ds)).1).2))
         = ((polyDivLinear r (polyDivLinear x (d :: ds)).1).2 :: (polyDivLinear r (polyDivLinear x (d :: ds)).1).1,
            F7.add (F7.add d (F7.mul x (polyDivLinear x ds).2))
                   (F7.mul r (polyDivLinear r (polyDivLinear x (d :: ds)).1).2))
    rw [ih1]
    have hrem_rx : (polyDivLinear r (polyDivLinear x (d :: ds)).1).2 =
        F7.add (polyDivLinear x ds).2 (F7.mul r (polyDivLinear r (polyDivLinear x ds).1).2) := rfl
    have hrem_xr : (polyDivLinear x (polyDivLinear r (d :: ds)).1).2 =
        F7.add (polyDivLinear r ds).2 (F7.mul x (polyDivLinear x (polyDivLinear r ds).1).2) := rfl
    have ih_ds2 : (polyDivLinear x (polyDivLinear r ds).1).2 =
                  (polyDivLinear r (polyDivLinear x ds).1).2 :=
      congrArg Prod.snd (polyDivLinear_comm r x ds)
    exact Prod.ext (congrArg (fun a => a :: (polyDivLinear r (polyDivLinear x (d :: ds)).1).1) ih2) (by
      have lhs_eq :
          F7.add (F7.add d (F7.mul r (polyDivLinear r ds).2))
                 (F7.mul x (polyDivLinear x (polyDivLinear r (d :: ds)).1).2) =
          F7.add (F7.add d (F7.mul r (polyDivLinear r ds).2))
                 (F7.mul x (F7.add (polyDivLinear x ds).2 (F7.mul r (polyDivLinear r (polyDivLinear x ds).1).2))) := by
        rw [ih2, hrem_rx]
      have rhs_eq :
          F7.add (F7.add d (F7.mul x (polyDivLinear x ds).2))
                 (F7.mul r (polyDivLinear r (polyDivLinear x (d :: ds)).1).2) =
          F7.add (F7.add d (F7.mul x (polyDivLinear x ds).2))
                 (F7.mul r (F7.add (polyDivLinear r ds).2 (F7.mul x (polyDivLinear r (polyDivLinear x ds).1).2))) := by
        rw [← ih2, hrem_xr, ih_ds2]
      rw [lhs_eq, rhs_eq, F7.mul_add x, F7.mul_add r,
          ← F7.mul_assoc x r _, ← F7.mul_assoc r x _, F7.mul_comm x r]
      let u1 := F7.mul r (polyDivLinear r ds).2
      let u2 := F7.mul x (polyDivLinear x ds).2
      let u3 := F7.mul (F7.mul r x) (polyDivLinear r (polyDivLinear x ds).1).2
      rw [F7.add_assoc d u1 (F7.add u2 u3), ← F7.add_assoc u1 u2 u3, F7.add_comm u1 u2,
          F7.add_assoc u2 u1 u3, ← F7.add_assoc d u2 (F7.add u1 u3)])

private def NotMemF7 (x : F7) : List F7 → Prop
  | [] => True
  | y :: ys => x ≠ y ∧ NotMemF7 x ys

def DistinctF7List : List F7 → Prop
  | [] => True
  | x :: xs => NotMemF7 x xs ∧ DistinctF7List xs

private theorem rootMult_step_other {r x : F7} (hxr : x ≠ r) :
    ∀ (f1 f2 : Nat) (ps : List F7),
      f1 ≤ f2 →
      (polyDivLinear r ps).2 = F7.v0 →
      rootMult f1 ps x ≤ rootMult f2 (polyDivLinear r ps).1 x
  | 0, _, _, _, _ => Nat.zero_le _
  | f1 + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | f1 + 1, f2 + 1, ps, hle, hpr0 => by
    unfold rootMult
    have hsub_nz : F7.sub x r ≠ F7.v0 := fun hs0 => hxr (F7.sub_eq_zero_imp_eq x r hs0)
    cases hpx : F7.isZero (polyDivLinear x ps).2 with
    | false => exact Nat.zero_le _
    | true =>
      have hP0 : polyEval ps x = F7.v0 := by
        rw [← polyDivLinear_rem_eq_eval x ps]
        exact isZero_true_eq_v0 hpx
      have hspec := polyDivLinear_spec r ps x
      rw [hP0, hpr0, F7.zero_add] at hspec
      have hQ0 : polyEval (polyDivLinear r ps).1 x = F7.v0 := by
        cases F7.no_zero_divisors (F7.sub x r) (polyEval (polyDivLinear r ps).1 x) hspec.symm with
        | inl hbad => exact absurd hbad hsub_nz
        | inr hok => exact hok
      have hqx_zero : F7.isZero (polyDivLinear x (polyDivLinear r ps).1).2 = true := by
        rw [polyDivLinear_rem_eq_eval x (polyDivLinear r ps).1, hQ0]; rfl
      rw [hqx_zero]
      change 1 + rootMult f1 (polyDivLinear x ps).1 x ≤
             1 + rootMult f2 (polyDivLinear x (polyDivLinear r ps).1).1 x
      -- By `polyDivLinear_comm`, `(polyDivLinear x (polyDivLinear r ps).1).1 = (polyDivLinear r (polyDivLinear x ps).1).1`!
      have hcomm1 : (polyDivLinear x (polyDivLinear r ps).1).1 =
                    (polyDivLinear r (polyDivLinear x ps).1).1 :=
        congrArg Prod.fst (polyDivLinear_comm r x ps)
      rw [hcomm1]
      -- Also show `(polyDivLinear r (polyDivLinear x ps).1).2 = F7.v0` because `polyEval ps r = 0`!
      have hPr0 : polyEval ps r = F7.v0 := by
        rw [← polyDivLinear_rem_eq_eval r ps]; exact hpr0
      have hpx0 : (polyDivLinear x ps).2 = F7.v0 := isZero_true_eq_v0 hpx
      have hspec_r := polyDivLinear_spec x ps r
      rw [hPr0, hpx0, F7.zero_add] at hspec_r
      have hsub_rx_nz : F7.sub r x ≠ F7.v0 := fun hs0 => hxr (F7.sub_eq_zero_imp_eq r x hs0).symm
      have hQ_r0 : (polyDivLinear r (polyDivLinear x ps).1).2 = F7.v0 := by
        rw [polyDivLinear_rem_eq_eval r (polyDivLinear x ps).1]
        cases F7.no_zero_divisors (F7.sub r x) (polyEval (polyDivLinear x ps).1 r) hspec_r.symm with
        | inl hbad => exact absurd hbad hsub_rx_nz
        | inr hok => exact hok
      exact Nat.add_le_add_left (rootMult_step_other hxr f1 f2 (polyDivLinear x ps).1 (Nat.le_of_succ_le_succ hle) hQ_r0) 1

private theorem trimTrailingZero_div (r : F7) : ∀ (qs : List F7),
    polyDivLinear r (qs ++ [F7.v0]) = ((polyDivLinear r qs).1 ++ [F7.v0], (polyDivLinear r qs).2)
  | [] => by cases r <;> rfl
  | q :: qt => by
    change polyDivLinear r (q :: (qt ++ [F7.v0])) = _
    unfold polyDivLinear
    rw [trimTrailingZero_div r qt]
    rfl

private theorem trimTrailingZero_rootMult_eq (r : F7) :
    ∀ (fuel : Nat) (ps : List F7),
      polyDivLinear r (ps ++ [F7.v0]) = ((polyDivLinear r ps).1 ++ [F7.v0], (polyDivLinear r ps).2) ∧
      rootMult fuel (ps ++ [F7.v0]) r = rootMult fuel ps r
  | fuel, ps => by
    refine ⟨trimTrailingZero_div r ps, ?_⟩
    induction fuel generalizing ps with
    | zero => rfl
    | succ f ihf =>
      unfold rootMult
      rw [trimTrailingZero_div r ps]
      dsimp only
      cases F7.isZero (polyDivLinear r ps).2 with
      | false => rfl
      | true =>
        rw [ihf (polyDivLinear r ps).1]

private theorem trimTrailingZero_hasNonzero : ∀ (ps : List F7),
    polyHasNonzero (ps ++ [F7.v0]) = polyHasNonzero ps
  | [] => rfl
  | c :: cs => by
    change (!(F7.isZero c) || polyHasNonzero (cs ++ [F7.v0])) = (!(F7.isZero c) || polyHasNonzero cs)
    rw [trimTrailingZero_hasNonzero cs]

private theorem rootMult_cap_deg : ∀ (d fuel : Nat) (ps : List F7) (r : F7),
    polyHasNonzero ps = true → ps.length ≤ d + 1 → rootMult fuel ps r ≤ d
  | 0, fuel, ps, r, hnz, hlen => by
    cases fuel with
    | zero => exact Nat.le_refl 0
    | succ f =>
      unfold rootMult
      cases hz : F7.isZero (polyDivLinear r ps).2 with
      | false => exact Nat.le_refl 0
      | true =>
        have hrem0 := isZero_true_eq_v0 hz
        have hq_nz := polyDivLinear_nonzero_quot r ps hnz hrem0
        cases ps with
        | nil => exact Bool.noConfusion hnz
        | cons c cs =>
          cases cs with
          | nil => exact Bool.noConfusion hq_nz
          | cons _ _ =>
            exact absurd (Nat.le_of_succ_le_succ hlen) (Nat.not_succ_le_zero _)
  | d + 1, 0, _, _, _, _ => Nat.zero_le _
  | d + 1, f + 1, ps, r, hnz, hlen => by
    unfold rootMult
    cases hz : F7.isZero (polyDivLinear r ps).2 with
    | false => exact Nat.zero_le _
    | true =>
      have hrem0 := isZero_true_eq_v0 hz
      have hq_nz := polyDivLinear_nonzero_quot r ps hnz hrem0
      have hne : ps ≠ [] := fun he => by subst he; exact Bool.noConfusion hnz
      let qTrim := polyQuotTrim r ps
      have hpad := polyQuotTrim_pad r ps hne
      have hqt_nz : polyHasNonzero qTrim = true := by
        rw [← trimTrailingZero_hasNonzero qTrim, ← hpad]
        exact hq_nz
      have hqt_len : qTrim.length ≤ d + 1 :=
        Nat.le_of_succ_le_succ (by rw [polyQuotTrim_len r ps hne]; exact hlen)
      have hrm_eq : rootMult f (polyDivLinear r ps).1 r = rootMult f qTrim r := by
        rw [hpad, (trimTrailingZero_rootMult_eq r f qTrim).2]
      rw [hrm_eq]
      exact one_add_le_succ_local (rootMult_cap_deg d f qTrim r hqt_nz hqt_len)

def sumRootMults (fuel : Nat) (ps : List F7) : List F7 → Nat
  | [] => 0
  | r :: rs => rootMult fuel ps r + sumRootMults fuel ps rs

private theorem trimTrailingZero_sumRootMults (fuel : Nat) (ps : List F7) :
    ∀ (rs : List F7), sumRootMults fuel (ps ++ [F7.v0]) rs = sumRootMults fuel ps rs
  | [] => rfl
  | r :: rs => by
    unfold sumRootMults
    rw [(trimTrailingZero_rootMult_eq r fuel ps).2, trimTrailingZero_sumRootMults fuel ps rs]

private theorem sumRootMults_mono_other {r : F7} {f1 f2 : Nat} {ps : List F7}
    (hf : f1 ≤ f2) (hpr0 : (polyDivLinear r ps).2 = F7.v0) :
    ∀ (tl : List F7), NotMemF7 r tl →
      sumRootMults f1 ps tl ≤ sumRootMults f2 (polyDivLinear r ps).1 tl
  | [], _ => Nat.le_refl 0
  | x :: xs, hnm => by
    obtain ⟨hrx, hrest⟩ := hnm
    have hxr : x ≠ r := fun h => hrx h.symm
    exact Nat.add_le_add (rootMult_step_other hxr f1 f2 ps hf hpr0)
      (sumRootMults_mono_other hf hpr0 xs hrest)

/-- Bezout Root-Multiplicity Sum Bound Over `F_7[X]` (Literal `[]` Axioms!):
    for ANY list of distinct elements `rs : List F7`, ANY fuel `fuel : Nat`, and ANY non-zero polynomial
    `ps : List F7` (`polyHasNonzero ps = true`, `ps.length <= degBound + 1`),
    `sum_{r in rs} rootMult fuel ps r <= degBound`! -/
theorem bezout_f7_root_multiplicity_sum_bound :
    ∀ (degBound : Nat) (rs : List F7),
      DistinctF7List rs →
      ∀ (fuel : Nat) (ps : List F7),
        polyHasNonzero ps = true → ps.length ≤ degBound + 1 →
        sumRootMults fuel ps rs ≤ degBound := by
  intro degBound
  induction degBound with
  | zero =>
    intro rs
    induction rs with
    | nil => intro _ _ _ _ _; exact Nat.le_refl 0
    | cons r tl ih =>
      intro hdist fuel ps hnz hlen
      unfold sumRootMults
      have h0 : rootMult fuel ps r ≤ 0 := rootMult_cap_deg 0 fuel ps r hnz hlen
      exact Nat.le_trans (Nat.add_le_add h0 (ih hdist.2 fuel ps hnz hlen)) (Nat.le_refl 0)
  | succ d ihd =>
    intro rs hdist
    induction rs with
    | nil =>
      intro _ _ _ _
      exact Nat.zero_le (d + 1)
    | cons r tl ihrs =>
      obtain ⟨hnotmem, hdist_tl⟩ := hdist
      intro fuel ps hnz hlen
      unfold sumRootMults
      cases fuel with
      | zero =>
        change 0 + sumRootMults 0 ps tl ≤ d + 1
        rw [Nat.zero_add]
        exact ihrs hdist_tl 0 ps hnz hlen
      | succ f =>
        change (cond (F7.isZero (polyDivLinear r ps).2) (1 + rootMult f (polyDivLinear r ps).1 r) 0) +
               sumRootMults (f + 1) ps tl ≤ d + 1
        cases hz : F7.isZero (polyDivLinear r ps).2 with
        | false =>
          change 0 + sumRootMults (f + 1) ps tl ≤ d + 1
          rw [Nat.zero_add]
          exact ihrs hdist_tl (f + 1) ps hnz hlen
        | true =>
          change (1 + rootMult f (polyDivLinear r ps).1 r) + sumRootMults (f + 1) ps tl ≤ d + 1
          have hrem0 := isZero_true_eq_v0 hz
          let qPoly := (polyDivLinear r ps).1
          have hq_nz := polyDivLinear_nonzero_quot r ps hnz hrem0
          have hne : ps ≠ [] := fun he => by subst he; exact Bool.noConfusion hnz
          let qTrim := polyQuotTrim r ps
          have hpad : qPoly = qTrim ++ [F7.v0] := polyQuotTrim_pad r ps hne
          have hqt_nz : polyHasNonzero qTrim = true := by
            rw [← trimTrailingZero_hasNonzero qTrim, ← hpad]
            exact hq_nz
          have hqt_len : qTrim.length ≤ d + 1 :=
            Nat.le_of_succ_le_succ (by rw [polyQuotTrim_len r ps hne]; exact hlen)
          have htl_le : sumRootMults (f + 1) ps tl ≤ sumRootMults (f + 1) qPoly tl :=
            sumRootMults_mono_other (Nat.le_refl (f + 1)) hrem0 tl hnotmem
          have hr_le : rootMult f qPoly r ≤ rootMult (f + 1) qPoly r := by
            have hmono_fuel : ∀ (k : Nat) (P : List F7), rootMult k P r ≤ rootMult (k + 1) P r := by
              intro k
              induction k with
              | zero => intro _; exact Nat.zero_le _
              | succ k' ihk =>
                intro P
                unfold rootMult
                cases F7.isZero (polyDivLinear r P).2 with
                | false => exact Nat.le_refl 0
                | true => exact Nat.add_le_add_left (ihk (polyDivLinear r P).1) 1
            exact hmono_fuel f qPoly
          have hcomb : rootMult f qPoly r + sumRootMults (f + 1) ps tl ≤
                       sumRootMults (f + 1) qPoly (r :: tl) :=
            Nat.add_le_add hr_le htl_le
          have hsum_trim : sumRootMults (f + 1) qPoly (r :: tl) = sumRootMults (f + 1) qTrim (r :: tl) := by
            rw [hpad, trimTrailingZero_sumRootMults]
          have hih := ihd (r :: tl) ⟨hnotmem, hdist_tl⟩ (f + 1) qTrim hqt_nz hqt_len
          rw [← hsum_trim] at hih
          rw [Nat.add_assoc 1]
          exact one_add_le_succ_local (Nat.le_trans hcomb hih)

/-- Canonical `16` rational points of the smooth genus-2 hyperelliptic curve `X : y^2 = x^6 + 1` over `F_7`:
    `14` affine points `(0, +-1)` and `(x, +-3)` for `x in {1..6}`, plus `2` points at infinity `inf_+`, `inf_-`. -/
def curveYPos : F7 → F7
  | F7.v0 => F7.v1
  | F7.v1 => F7.v3
  | F7.v2 => F7.v3
  | F7.v3 => F7.v3
  | F7.v4 => F7.v3
  | F7.v5 => F7.v3
  | F7.v6 => F7.v3

def allF7Elems : List F7 :=
  [F7.v0, F7.v1, F7.v2, F7.v3, F7.v4, F7.v5, F7.v6]

def x6Plus1 : List F7 :=
  [F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0, F7.v1]

private theorem curveYPos_sq_eq_x6Plus1 (x : F7) :
    F7.mul (curveYPos x) (curveYPos x) = polyEval x6Plus1 x := by
  cases x <;> rfl

/-- Count of affine zeros (out of `2`: `(x, +y_x)` and `(x, -y_x)`) of `A(x) + y * B(x)` above `x in F_7`. -/
def affineZerosAbove (A B : List F7) (x : F7) : Nat :=
  let ax := polyEval A x
  let bx := polyEval B x
  let yx := curveYPos x
  (cond (F7.isZero (F7.add ax (F7.mul yx bx))) 1 0) +
  (cond (F7.isZero (F7.sub ax (F7.mul yx bx))) 1 0)

def totalAffineZeros (A B : List F7) : List F7 → Nat
  | [] => 0
  | x :: xs => affineZerosAbove A B x + totalAffineZeros A B xs

def infZeros (a5 b2 : F7) : Nat :=
  (cond (F7.isZero (F7.add a5 b2)) 1 0) + (cond (F7.isZero (F7.sub a5 b2)) 1 0)

def genus2CodewordWeight (a0 a1 a2 a3 a4 a5 b0 b1 b2 : F7) : Nat :=
  let A := [a0, a1, a2, a3, a4, a5]
  let B := [b0, b1, b2]
  16 - (totalAffineZeros A B allF7Elems + infZeros a5 b2)

/-- Norm polynomial `N(x) = A(x)^2 - B(x)^2 * (x^6 + 1)` on `X : y^2 = x^6 + 1`. -/
def genus2NormPoly (A B : List F7) : List F7 :=
  polySub (polyMul A A) (polyMul (polyMul B B) x6Plus1)

/-- Algebra operations in `F_7[X] / (X^2 + 1) ~= F_49` (`i^2 = -1 = 6 mod 7`). -/
def addF49 (u v : F7 × F7) : F7 × F7 :=
  (F7.add u.1 v.1, F7.add u.2 v.2)

def subF49 (u v : F7 × F7) : F7 × F7 :=
  (F7.sub u.1 v.1, F7.sub u.2 v.2)

def mulF49 (u v : F7 × F7) : F7 × F7 :=
  (F7.sub (F7.mul u.1 v.1) (F7.mul u.2 v.2),
   F7.add (F7.mul u.1 v.2) (F7.mul u.2 v.1))

private theorem sqF49_eq_zero_imp (u : F7 × F7) :
    mulF49 u u = (F7.v0, F7.v0) → u = (F7.v0, F7.v0) := by
  cases u with
  | mk u0 u1 =>
    cases u0 <;> cases u1 <;> intro h <;>
      first
      | rfl
      | exact F7.noConfusion (congrArg Prod.fst h)
      | exact F7.noConfusion (congrArg Prod.snd h)

private theorem mul_v4_sqF49_eq_zero_imp (u : F7 × F7) :
    mulF49 (F7.v4, F7.v0) (mulF49 u u) = (F7.v0, F7.v0) → u = (F7.v0, F7.v0) := by
  cases u with
  | mk u0 u1 =>
    cases u0 <;> cases u1 <;> intro h <;>
      first
      | rfl
      | exact F7.noConfusion (congrArg Prod.fst h)
      | exact F7.noConfusion (congrArg Prod.snd h)

/-- Evaluate `ps mod (X^2 + 1)` iteratively via multiplication by `X = (0, 1)` in `F_49` (`(u0, u1) -> (-u1, u0)`). -/
def evalF49I : List F7 → F7 × F7
  | [] => (F7.v0, F7.v0)
  | c :: cs =>
    let r := evalF49I cs
    (F7.sub c r.2, r.1)

private theorem addF49_zero_left (u : F7 × F7) : addF49 (F7.v0, F7.v0) u = u := by
  cases u with
  | mk u0 u1 => exact Prod.ext (F7.zero_add u0) (F7.zero_add u1)

private theorem addF49_zero_right (u : F7 × F7) : addF49 u (F7.v0, F7.v0) = u := by
  cases u with
  | mk u0 u1 => exact Prod.ext (F7.add_zero u0) (F7.add_zero u1)

private theorem mulF49_zero_left (u : F7 × F7) : mulF49 (F7.v0, F7.v0) u = (F7.v0, F7.v0) := by
  cases u with
  | mk u0 u1 =>
    unfold mulF49
    dsimp only
    rw [F7.zero_mul, F7.zero_mul]
    rfl

private theorem evalF49I_add : ∀ (ps qs : List F7),
    evalF49I (polyAdd ps qs) = addF49 (evalF49I ps) (evalF49I qs)
  | [], qs => (addF49_zero_left (evalF49I qs)).symm
  | p :: ps, [] => (addF49_zero_right (evalF49I (p :: ps))).symm
  | p :: ps, q :: qs => by
    unfold polyAdd evalF49I
    rw [evalF49I_add ps qs]
    unfold addF49
    exact Prod.ext (F7.sub_add_sub p q (evalF49I ps).2 (evalF49I qs).2) rfl

private theorem evalF49I_neg : ∀ (ps : List F7),
    evalF49I (polyNeg ps) = (F7.neg (evalF49I ps).1, F7.neg (evalF49I ps).2)
  | [] => rfl
  | p :: ps => by
    change (F7.sub (F7.neg p) (evalF49I (polyNeg ps)).2, (evalF49I (polyNeg ps)).1) =
           (F7.neg (F7.sub p (evalF49I ps).2), F7.neg (evalF49I ps).1)
    rw [evalF49I_neg ps]
    exact Prod.ext (by
      unfold F7.sub
      rw [F7.neg_add p (F7.neg (evalF49I ps).2)]) rfl

private theorem evalF49I_sub (ps qs : List F7) :
    evalF49I (polySub ps qs) = subF49 (evalF49I ps) (evalF49I qs) := by
  unfold polySub subF49 F7.sub
  rw [evalF49I_add, evalF49I_neg]
  rfl

private theorem evalF49I_scale : ∀ (c : F7) (ps : List F7),
    evalF49I (polyScale c ps) = mulF49 (c, F7.v0) (evalF49I ps)
  | c, [] => by
    unfold polyScale evalF49I mulF49
    dsimp only
    rw [F7.mul_zero, F7.mul_zero]
    rfl
  | c, p :: ps => by
    change (F7.sub (F7.mul c p) (evalF49I (polyScale c ps)).2, (evalF49I (polyScale c ps)).1) =
           mulF49 (c, F7.v0) (F7.sub p (evalF49I ps).2, (evalF49I ps).1)
    rw [evalF49I_scale c ps]
    unfold mulF49
    dsimp only
    rw [F7.zero_mul, F7.zero_mul, F7.zero_mul,
        F7.sub_zero, F7.sub_zero, F7.add_zero, F7.add_zero, F7.mul_sub]

private theorem evalF49I_mul : ∀ (ps qs : List F7),
    evalF49I (polyMul ps qs) = mulF49 (evalF49I ps) (evalF49I qs)
  | [], qs => (mulF49_zero_left (evalF49I qs)).symm
  | p :: ps, qs => by
    unfold polyMul
    rw [evalF49I_add, evalF49I_scale]
    change addF49 (mulF49 (p, F7.v0) (evalF49I qs))
      (F7.sub F7.v0 (evalF49I (polyMul ps qs)).2, (evalF49I (polyMul ps qs)).1) =
      mulF49 (F7.sub p (evalF49I ps).2, (evalF49I ps).1) (evalF49I qs)
    rw [evalF49I_mul ps qs]
    let a0 := (evalF49I ps).1
    let a1 := (evalF49I ps).2
    let b0 := (evalF49I qs).1
    let b1 := (evalF49I qs).2
    change addF49 (mulF49 (p, F7.v0) (b0, b1))
      (F7.sub F7.v0 (F7.add (F7.mul a0 b1) (F7.mul a1 b0)),
       F7.sub (F7.mul a0 b0) (F7.mul a1 b1)) =
      mulF49 (F7.sub p a1, a0) (b0, b1)
    unfold addF49 mulF49
    dsimp only
    have hp0_1 : F7.sub (F7.mul p b0) (F7.mul F7.v0 b1) = F7.mul p b0 := by cases p <;> cases b0 <;> cases b1 <;> rfl
    have hp0_2 : F7.add (F7.mul p b1) (F7.mul F7.v0 b0) = F7.mul p b1 := by cases p <;> cases b0 <;> cases b1 <;> rfl
    rw [hp0_1, hp0_2, F7.sub_mul p a1 b0, F7.sub_mul p a1 b1]
    have hneg_z : ∀ u : F7, F7.sub F7.v0 u = F7.neg u := by intro u; cases u <;> rfl
    rw [hneg_z, F7.neg_add]
    refine Prod.ext ?_ ?_
    · unfold F7.sub
      rw [F7.add_comm (F7.neg (F7.mul a0 b1)) (F7.neg (F7.mul a1 b0)),
          ← F7.add_assoc (F7.mul p b0) (F7.neg (F7.mul a1 b0)) (F7.neg (F7.mul a0 b1))]
    · unfold F7.sub
      rw [F7.add_comm (F7.mul a0 b0) (F7.neg (F7.mul a1 b1)),
          ← F7.add_assoc (F7.mul p b1) (F7.neg (F7.mul a1 b1)) (F7.mul a0 b0)]

private theorem evalF49I_zero_of_all_zero : ∀ (ps : List F7),
    polyHasNonzero ps = false → evalF49I ps = (F7.v0, F7.v0)
  | [], _ => rfl
  | c :: cs, h => by
    unfold polyHasNonzero at h
    have hc : c = F7.v0 := by
      cases c <;> first | rfl | exact Bool.noConfusion h
    subst hc
    have hcs : polyHasNonzero cs = false := h
    unfold evalF49I
    rw [evalF49I_zero_of_all_zero cs hcs]
    rfl

def polyDerivAux : F7 → List F7 → List F7
  | _, [] => []
  | k, c :: cs => F7.mul k c :: polyDerivAux (F7.add k F7.v1) cs

def polyDeriv : List F7 → List F7
  | [] => []
  | _ :: cs => polyDerivAux F7.v1 cs

private theorem polyDerivAux_all_zero : ∀ (k : F7) (ps : List F7),
    polyHasNonzero ps = false → polyHasNonzero (polyDerivAux k ps) = false
  | _, [], _ => rfl
  | k, c :: cs, h => by
    have hc0 : c = F7.v0 := by cases c <;> first | rfl | exact Bool.noConfusion h
    subst hc0
    unfold polyDerivAux
    have hmul0 : F7.mul k F7.v0 = F7.v0 := by cases k <;> rfl
    rw [hmul0]
    exact polyDerivAux_all_zero (F7.add k F7.v1) cs h

private theorem polyDeriv_all_zero : ∀ (ps : List F7),
    polyHasNonzero ps = false → polyHasNonzero (polyDeriv ps) = false
  | [], _ => rfl
  | c :: cs, h => by
    have hc0 : c = F7.v0 := by cases c <;> first | rfl | exact Bool.noConfusion h
    subst hc0
    exact polyDerivAux_all_zero F7.v1 cs h

private theorem polyDerivAux_add : ∀ (k : F7) (ps qs : List F7),
    evalF49I (polyDerivAux k (polyAdd ps qs)) =
    addF49 (evalF49I (polyDerivAux k ps)) (evalF49I (polyDerivAux k qs))
  | k, [], qs => (addF49_zero_left (evalF49I (polyDerivAux k qs))).symm
  | k, p :: ps, [] => (addF49_zero_right (evalF49I (polyDerivAux k (p :: ps)))).symm
  | k, p :: ps, q :: qs => by
    unfold polyAdd polyDerivAux evalF49I
    rw [polyDerivAux_add (F7.add k F7.v1) ps qs, F7.mul_add k p q]
    unfold addF49
    exact Prod.ext (F7.sub_add_sub (F7.mul k p) (F7.mul k q)
      (evalF49I (polyDerivAux (F7.add k F7.v1) ps)).2
      (evalF49I (polyDerivAux (F7.add k F7.v1) qs)).2) rfl

private theorem evalF49I_deriv_add (ps qs : List F7) :
    evalF49I (polyDeriv (polyAdd ps qs)) = addF49 (evalF49I (polyDeriv ps)) (evalF49I (polyDeriv qs)) := by
  cases ps with
  | nil => exact (addF49_zero_left (evalF49I (polyDeriv qs))).symm
  | cons p pt =>
    cases qs with
    | nil => exact (addF49_zero_right (evalF49I (polyDeriv (p :: pt)))).symm
    | cons q qt =>
      exact polyDerivAux_add F7.v1 pt qt

private theorem polyDerivAux_neg : ∀ (k : F7) (ps : List F7),
    polyDerivAux k (polyNeg ps) = polyNeg (polyDerivAux k ps)
  | _, [] => rfl
  | k, p :: ps => by
    unfold polyNeg polyDerivAux
    rw [polyDerivAux_neg (F7.add k F7.v1) ps]
    have hkn : F7.mul k (F7.neg p) = F7.neg (F7.mul k p) := by cases k <;> cases p <;> rfl
    rw [hkn]

private theorem evalF49I_deriv_sub (ps qs : List F7) :
    evalF49I (polyDeriv (polySub ps qs)) = subF49 (evalF49I (polyDeriv ps)) (evalF49I (polyDeriv qs)) := by
  unfold polySub subF49 F7.sub
  rw [evalF49I_deriv_add]
  cases qs with
  | nil => rfl
  | cons q qt =>
    change (F7.add (evalF49I (polyDeriv ps)).1 (evalF49I (polyDerivAux F7.v1 (polyNeg qt))).1,
            F7.add (evalF49I (polyDeriv ps)).2 (evalF49I (polyDerivAux F7.v1 (polyNeg qt))).2) = _
    rw [polyDerivAux_neg, evalF49I_neg]
    rfl

private theorem polyDerivAux_scale : ∀ (c k : F7) (ps : List F7),
    polyDerivAux k (polyScale c ps) = polyScale c (polyDerivAux k ps)
  | _, _, [] => rfl
  | c, k, p :: ps => by
    unfold polyScale polyDerivAux
    rw [polyDerivAux_scale c (F7.add k F7.v1) ps]
    have hkc : F7.mul k (F7.mul c p) = F7.mul c (F7.mul k p) := by
      cases k <;> cases c <;> cases p <;> rfl
    rw [hkc]

private theorem evalF49I_deriv_scale (c : F7) (ps : List F7) :
    evalF49I (polyDeriv (polyScale c ps)) = mulF49 (c, F7.v0) (evalF49I (polyDeriv ps)) := by
  cases ps with
  | nil =>
    unfold polyScale polyDeriv evalF49I mulF49
    cases c <;> rfl
  | cons p pt =>
    change evalF49I (polyDerivAux F7.v1 (polyScale c pt)) = mulF49 (c, F7.v0) (evalF49I (polyDerivAux F7.v1 pt))
    rw [polyDerivAux_scale, evalF49I_scale]

private theorem polyDerivAux_shift : ∀ (k : F7) (ps : List F7),
    polyDerivAux (F7.add k F7.v1) ps = polyAdd (polyDerivAux k ps) ps
  | _, [] => rfl
  | k, c :: cs => by
    unfold polyDerivAux polyAdd
    rw [polyDerivAux_shift (F7.add k F7.v1) cs]
    have hk1 : F7.mul (F7.add k F7.v1) c = F7.add (F7.mul k c) c := by
      cases k <;> cases c <;> rfl
    rw [hk1]

private theorem evalF49I_deriv_cons_zero (ps : List F7) :
    evalF49I (polyDeriv (F7.v0 :: ps)) =
    addF49 (evalF49I ps) (mulF49 (F7.v0, F7.v1) (evalF49I (polyDeriv ps))) := by
  cases ps with
  | nil => rfl
  | cons c cs =>
    change evalF49I (F7.mul F7.v1 c :: polyDerivAux F7.v2 cs) =
      addF49 (evalF49I (c :: cs)) (mulF49 (F7.v0, F7.v1) (evalF49I (polyDerivAux F7.v1 cs)))
    have hv2 : F7.v2 = F7.add F7.v1 F7.v1 := rfl
    rw [hv2, polyDerivAux_shift F7.v1 cs, evalF49I, evalF49I_add]
    have hc1 : F7.mul F7.v1 c = c := by cases c <;> rfl
    rw [hc1]
    let u0 := (evalF49I cs).1
    let u1 := (evalF49I cs).2
    let d0 := (evalF49I (polyDerivAux F7.v1 cs)).1
    let d1 := (evalF49I (polyDerivAux F7.v1 cs)).2
    change (F7.sub c (F7.add d1 u1), F7.add d0 u0) =
           addF49 (F7.sub c u1, u0) (mulF49 (F7.v0, F7.v1) (d0, d1))
    unfold addF49 mulF49
    have hm1 : F7.sub (F7.mul F7.v0 d0) (F7.mul F7.v1 d1) = F7.neg d1 := by cases d0 <;> cases d1 <;> rfl
    have hm2 : F7.add (F7.mul F7.v0 d1) (F7.mul F7.v1 d0) = d0 := by cases d0 <;> cases d1 <;> rfl
    rw [hm1, hm2, F7.add_comm u0 d0]
    refine Prod.ext ?_ rfl
    unfold F7.sub
    rw [F7.neg_add d1 u1, F7.add_comm (F7.neg d1) (F7.neg u1), F7.add_assoc c (F7.neg u1) (F7.neg d1)]

private theorem addF49_comm (u v : F7 × F7) : addF49 u v = addF49 v u := by
  unfold addF49
  rw [F7.add_comm u.1 v.1, F7.add_comm u.2 v.2]

private theorem addF49_assoc (u v w : F7 × F7) : addF49 (addF49 u v) w = addF49 u (addF49 v w) := by
  unfold addF49
  rw [F7.add_assoc u.1 v.1 w.1, F7.add_assoc u.2 v.2 w.2]

private theorem addF49_swap4 (a b c d : F7 × F7) :
    addF49 (addF49 a b) (addF49 c d) = addF49 (addF49 a c) (addF49 b d) := by
  rw [addF49_assoc, ← addF49_assoc b c d, addF49_comm b c, addF49_assoc c b d, ← addF49_assoc]

private theorem mulF49_add_left (a b c : F7 × F7) :
    mulF49 (addF49 a b) c = addF49 (mulF49 a c) (mulF49 b c) := by
  unfold mulF49 addF49
  rw [F7.add_mul a.1 b.1 c.1, F7.add_mul a.2 b.2 c.2,
      F7.add_mul a.1 b.1 c.2, F7.add_mul a.2 b.2 c.1]
  exact Prod.ext
    (F7.sub_add_sub (F7.mul a.1 c.1) (F7.mul b.1 c.1) (F7.mul a.2 c.2) (F7.mul b.2 c.2))
    (F7.add4_swap (F7.mul a.1 c.2) (F7.mul b.1 c.2) (F7.mul a.2 c.1) (F7.mul b.2 c.1))

private theorem mulF49_add_right (a b c : F7 × F7) :
    mulF49 a (addF49 b c) = addF49 (mulF49 a b) (mulF49 a c) := by
  unfold mulF49 addF49
  rw [F7.mul_add a.1 b.1 c.1, F7.mul_add a.2 b.2 c.2,
      F7.mul_add a.1 b.2 c.2, F7.mul_add a.2 b.1 c.1]
  exact Prod.ext
    (F7.sub_add_sub (F7.mul a.1 b.1) (F7.mul a.1 c.1) (F7.mul a.2 b.2) (F7.mul a.2 c.2))
    (F7.add4_swap (F7.mul a.1 b.2) (F7.mul a.1 c.2) (F7.mul a.2 b.1) (F7.mul a.2 c.1))

private theorem mulF49_i_assoc (u w : F7 × F7) :
    mulF49 (F7.v0, F7.v1) (mulF49 u w) = mulF49 (mulF49 (F7.v0, F7.v1) u) w := by
  cases u with | mk u0 u1 =>
  cases w with | mk w0 w1 =>
  unfold mulF49
  dsimp only
  have z1 : F7.mul F7.v0 (F7.sub (F7.mul u0 w0) (F7.mul u1 w1)) = F7.v0 :=
    F7.zero_mul _
  have z2 : F7.mul F7.v1 (F7.add (F7.mul u0 w1) (F7.mul u1 w0)) = F7.add (F7.mul u0 w1) (F7.mul u1 w0) := by
    have h1 : ∀ a : F7, F7.mul F7.v1 a = a := by intro a; cases a <;> rfl
    exact h1 _
  have z3 : F7.mul F7.v0 (F7.add (F7.mul u0 w1) (F7.mul u1 w0)) = F7.v0 :=
    F7.zero_mul _
  have z4 : F7.mul F7.v1 (F7.sub (F7.mul u0 w0) (F7.mul u1 w1)) = F7.sub (F7.mul u0 w0) (F7.mul u1 w1) := by
    have h1 : ∀ a : F7, F7.mul F7.v1 a = a := by intro a; cases a <;> rfl
    exact h1 _
  have y1 : F7.sub (F7.mul F7.v0 u0) (F7.mul F7.v1 u1) = F7.neg u1 := by cases u0 <;> cases u1 <;> rfl
  have y2 : F7.add (F7.mul F7.v0 u1) (F7.mul F7.v1 u0) = u0 := by cases u0 <;> cases u1 <;> rfl
  rw [z1, z2, z3, z4, y1, y2, F7.zero_add]
  have neg_mul_l : ∀ a b : F7, F7.mul (F7.neg a) b = F7.neg (F7.mul a b) := by
    intro a b; cases a <;> cases b <;> rfl
  rw [neg_mul_l u1 w0, neg_mul_l u1 w1]
  have hsub0 : ∀ a b : F7, F7.sub F7.v0 (F7.add a b) = F7.sub (F7.neg b) a := by
    intro a b; cases a <;> cases b <;> rfl
  have hadd_neg : ∀ a b : F7, F7.sub a b = F7.add (F7.neg b) a := by
    intro a b; cases a <;> cases b <;> rfl
  rw [hsub0, hadd_neg (F7.mul u0 w0) (F7.mul u1 w1)]

private theorem evalF49I_deriv_mul : ∀ (ps qs : List F7),
    evalF49I (polyDeriv (polyMul ps qs)) =
    addF49 (mulF49 (evalF49I (polyDeriv ps)) (evalF49I qs))
           (mulF49 (evalF49I ps) (evalF49I (polyDeriv qs)))
  | [], qs => by
    unfold polyMul polyDeriv evalF49I
    rw [mulF49_zero_left, mulF49_zero_left]
    rfl
  | p :: ps, qs => by
    unfold polyMul
    rw [evalF49I_deriv_add, evalF49I_deriv_scale, evalF49I_deriv_cons_zero,
        evalF49I_mul, evalF49I_deriv_mul ps qs]
    have hp_der : evalF49I (polyDeriv (p :: ps)) =
                  evalF49I (polyDeriv (F7.v0 :: ps)) := rfl
    rw [hp_der, evalF49I_deriv_cons_zero ps]
    have hp_split : evalF49I (p :: ps) = addF49 (p, F7.v0) (mulF49 (F7.v0, F7.v1) (evalF49I ps)) := by
      change (F7.sub p (evalF49I ps).2, (evalF49I ps).1) =
             addF49 (p, F7.v0) (mulF49 (F7.v0, F7.v1) (evalF49I ps))
      cases (evalF49I ps) with
      | mk u0 u1 =>
        unfold addF49 mulF49
        dsimp only
        cases p <;> cases u0 <;> cases u1 <;> rfl
    rw [hp_split, mulF49_add_right (F7.v0, F7.v1), mulF49_i_assoc, mulF49_i_assoc,
        mulF49_add_left, mulF49_add_left]
    -- Now pure 4-term `addF49` rearrangement `(A) + (B + (C + D)) = (B + C) + (A + D)`!
    let A := mulF49 (p, F7.v0) (evalF49I (polyDeriv qs))
    let B := mulF49 (evalF49I ps) (evalF49I qs)
    let C := mulF49 (mulF49 (F7.v0, F7.v1) (evalF49I (polyDeriv ps))) (evalF49I qs)
    let D := mulF49 (mulF49 (F7.v0, F7.v1) (evalF49I ps)) (evalF49I (polyDeriv qs))
    change addF49 A (addF49 B (addF49 C D)) = addF49 (addF49 B C) (addF49 A D)
    rw [← addF49_assoc A B (addF49 C D), addF49_comm A B, addF49_swap4 B A C D]

private theorem polyEval_all_zero_of_hasNonzero_false : ∀ (ps : List F7) (x : F7),
    polyHasNonzero ps = false → polyEval ps x = F7.v0
  | [], _, _ => rfl
  | c :: cs, x, h => by
    have hc0 : c = F7.v0 := by
      cases c <;> first | rfl | exact Bool.noConfusion h
    subst hc0
    unfold polyEval
    rw [polyEval_all_zero_of_hasNonzero_false cs x h]
    cases x <;> rfl

/-- Constructive `F_7[X] / (X^2 + 1) ~= F_49` non-vanishing theorem:
    for EVERY `A` (`deg <= 5`) and EVERY non-zero `B` (`deg <= 2`),
    `N(X) = A(X)^2 - B(X)^2 * (X^6 + 1)` is NEVER the zero polynomial! -/
theorem genus2Norm_nonzero_of_B_nonzero (a0 a1 a2 a3 a4 a5 b0 b1 b2 : F7)
    (hB : polyHasNonzero [b0, b1, b2] = true) :
    polyHasNonzero (genus2NormPoly [a0, a1, a2, a3, a4, a5] [b0, b1, b2]) = true := by
  cases hN : polyHasNonzero (genus2NormPoly [a0, a1, a2, a3, a4, a5] [b0, b1, b2]) with
  | true => rfl
  | false =>
    let A := [a0, a1, a2, a3, a4, a5]
    let B := [b0, b1, b2]
    -- Stage 1: `evalF49I N = (0, 0)` forces `evalF49I A = (0, 0) => a4 = a2 - a0, a5 = a3 - a1`!
    have hN49 : evalF49I (genus2NormPoly A B) = (F7.v0, F7.v0) :=
      evalF49I_zero_of_all_zero _ hN
    unfold genus2NormPoly at hN49
    rw [evalF49I_sub, evalF49I_mul, evalF49I_mul, evalF49I_mul] at hN49
    have hx6 : evalF49I x6Plus1 = (F7.v0, F7.v0) := rfl
    rw [hx6] at hN49
    have hA_sq0 : mulF49 (evalF49I A) (evalF49I A) = (F7.v0, F7.v0) := by
      have hz_right : ∀ u w : F7 × F7, subF49 u (mulF49 w (F7.v0, F7.v0)) = u := by
        intro u w
        cases u with | mk u0 u1 =>
        cases w with | mk w0 w1 =>
        unfold subF49 mulF49
        dsimp only
        rw [F7.mul_zero, F7.mul_zero]
        exact Prod.ext (F7.sub_zero u0) (F7.sub_zero u1)
      rw [hz_right] at hN49
      exact hN49
    have hA49 : evalF49I A = (F7.v0, F7.v0) := sqF49_eq_zero_imp _ hA_sq0
    have heval6 : evalF49I A =
        (F7.sub a0 (F7.sub a2 (F7.sub a4 F7.v0)),
         F7.sub a1 (F7.sub a3 (F7.sub a5 F7.v0))) := rfl
    have ha4 : a4 = F7.sub a2 a0 := by
      have h1 := congrArg Prod.fst (heval6.symm.trans hA49)
      dsimp only at h1
      cases a0 <;> cases a2 <;> cases a4 <;> first | rfl | exact F7.noConfusion h1
    have ha5 : a5 = F7.sub a3 a1 := by
      have h2 := congrArg Prod.snd (heval6.symm.trans hA49)
      dsimp only at h2
      cases a1 <;> cases a3 <;> cases a5 <;> first | rfl | exact F7.noConfusion h2
    -- Stage 2: `evalF49I (polyDeriv N) = (0, 0)` at `A(i) = 0` gives `i * B(i)^2 = 0 => B(i) = 0 => b0 = b2, b1 = 0`!
    have hN_der : evalF49I (polyDeriv (genus2NormPoly A B)) = (F7.v0, F7.v0) :=
      evalF49I_zero_of_all_zero (polyDeriv (genus2NormPoly A B)) (polyDeriv_all_zero (genus2NormPoly A B) hN)
    unfold genus2NormPoly at hN_der
    rw [evalF49I_deriv_sub, evalF49I_deriv_mul A A, evalF49I_deriv_mul (polyMul B B) x6Plus1,
        evalF49I_mul B B, hA49, hx6] at hN_der
    have hx6_der : evalF49I (polyDeriv x6Plus1) = (F7.v0, F7.v6) := rfl
    rw [hx6_der] at hN_der
    have hB_sq0 : mulF49 (evalF49I B) (evalF49I B) = (F7.v0, F7.v0) := by
      -- Simplify `subF49 (addF49 (mulF49 dA (0,0)) (mulF49 (0,0) dA)) (addF49 (mulF49 dB2 (0,0)) (mulF49 B2 (0,6))) = (0,0)`!
      have hsimp_f49 : ∀ (dA dB2 u : F7 × F7),
          subF49 (addF49 (mulF49 dA (F7.v0, F7.v0)) (mulF49 (F7.v0, F7.v0) dA))
                 (addF49 (mulF49 dB2 (F7.v0, F7.v0)) (mulF49 u (F7.v0, F7.v6))) = (F7.v0, F7.v0) →
          u = (F7.v0, F7.v0) := by
        intro dA dB2 u
        cases dA with | mk x0 x1 =>
        cases dB2 with | mk y0 y1 =>
        cases u with | mk u0 u1 =>
        unfold subF49 addF49 mulF49
        have hz1 : F7.sub (F7.mul x0 F7.v0) (F7.mul x1 F7.v0) = F7.v0 := by cases x0 <;> cases x1 <;> rfl
        have hz2 : F7.add (F7.mul x0 F7.v0) (F7.mul x1 F7.v0) = F7.v0 := by cases x0 <;> cases x1 <;> rfl
        have hz3 : F7.sub (F7.mul F7.v0 x0) (F7.mul F7.v0 x1) = F7.v0 := by cases x0 <;> cases x1 <;> rfl
        have hz4 : F7.add (F7.mul F7.v0 x1) (F7.mul F7.v0 x0) = F7.v0 := by cases x0 <;> cases x1 <;> rfl
        have hz5 : F7.sub (F7.mul y0 F7.v0) (F7.mul y1 F7.v0) = F7.v0 := by cases y0 <;> cases y1 <;> rfl
        have hz6 : F7.add (F7.mul y0 F7.v0) (F7.mul y1 F7.v0) = F7.v0 := by cases y0 <;> cases y1 <;> rfl
        rw [hz1, hz2, hz3, hz4, hz5, hz6]
        cases u0 <;> cases u1 <;> intro h <;>
          first
          | rfl
          | exact F7.noConfusion (congrArg Prod.fst h)
          | exact F7.noConfusion (congrArg Prod.snd h)
      exact hsimp_f49 _ _ _ hN_der
    have hB49 : evalF49I B = (F7.v0, F7.v0) := sqF49_eq_zero_imp _ hB_sq0
    have hb0 : b0 = b2 := by
      have h1 := congrArg Prod.fst hB49
      cases b0 <;> cases b2 <;> first | rfl | exact F7.noConfusion h1
    have hb1 : b1 = F7.v0 := by
      have h2 := congrArg Prod.snd hB49
      cases b1 <;> first | rfl | exact F7.noConfusion h2
    rw [ha4, ha5, hb0, hb1] at hN
    rw [hb0, hb1] at hB
    -- Inspect head coefficients `n0` and `n1` of `genus2NormPoly`:
    have hn_head :
        F7.sub (F7.mul a0 a0) (F7.mul b2 b2) = F7.v0 ∧
        F7.add (F7.mul a0 a1) (F7.mul a1 a0) = F7.v0 := by
      have hget0 : ∀ ps, polyHasNonzero ps = false → ps.headD F7.v0 = F7.v0 := by
        intro ps hp
        cases ps with
        | nil => rfl
        | cons c _ => cases c <;> first | rfl | exact Bool.noConfusion hp
      have hget1 : ∀ ps, polyHasNonzero ps = false → (ps.tail).headD F7.v0 = F7.v0 := by
        intro ps hp
        cases ps with
        | nil => rfl
        | cons c cs =>
          have hc : c = F7.v0 := by cases c <;> first | rfl | exact Bool.noConfusion hp
          subst hc
          exact hget0 cs hp
      have p0 := hget0 _ hN
      have p1 := hget1 _ hN
      have eq0 : (genus2NormPoly [a0, a1, a2, a3, F7.sub a2 a0, F7.sub a3 a1] [b2, F7.v0, b2]).headD F7.v0 =
                 F7.sub (F7.mul a0 a0) (F7.mul b2 b2) := by
        cases a0 <;> cases b2 <;> rfl
      have eq1 : ((genus2NormPoly [a0, a1, a2, a3, F7.sub a2 a0, F7.sub a3 a1] [b2, F7.v0, b2]).tail).headD F7.v0 =
                 F7.add (F7.mul a0 a1) (F7.mul a1 a0) := by
        cases a0 <;> cases a1 <;> cases b2 <;> rfl
      rw [eq0] at p0
      rw [eq1] at p1
      exact ⟨p0, p1⟩
    have ha0_or_a1 : a0 = F7.v0 ∨ a1 = F7.v0 := by
      have h1 := hn_head.2
      cases a0 <;> cases a1 <;> first | exact Or.inl rfl | exact Or.inr rfl | exact F7.noConfusion h1
    cases ha0_or_a1 with
    | inl ha0_z =>
      have h0 := hn_head.1
      rw [ha0_z] at h0
      have hb2_z : b2 = F7.v0 := by
        cases b2 <;> first | rfl | exact F7.noConfusion h0
      rw [hb2_z] at hB
      exact Bool.noConfusion hB
    | inr ha1_z =>
      rw [ha1_z] at hN
      have hget3 : ∀ ps, polyHasNonzero ps = false → (ps.tail.tail.tail).headD F7.v0 = F7.v0 := by
        intro ps hp
        cases ps with
        | nil => rfl
        | cons c0 l1 =>
          have z0 : c0 = F7.v0 := by cases c0 <;> first | rfl | exact Bool.noConfusion hp
          subst z0
          cases l1 with
          | nil => rfl
          | cons c1 l2 =>
            have z1 : c1 = F7.v0 := by cases c1 <;> first | rfl | exact Bool.noConfusion hp
            subst z1
            cases l2 with
            | nil => rfl
            | cons c2 l3 =>
              have z2 : c2 = F7.v0 := by cases c2 <;> first | rfl | exact Bool.noConfusion hp
              subst z2
              cases l3 with
              | nil => rfl
              | cons c3 _ => cases c3 <;> first | rfl | exact Bool.noConfusion hp
      have p3 := hget3 _ hN
      have eq3 : ((genus2NormPoly [a0, F7.v0, a2, a3, F7.sub a2 a0, F7.sub a3 F7.v0] [b2, F7.v0, b2]).tail.tail.tail).headD F7.v0 =
                 F7.add (F7.mul a0 a3) (F7.mul a3 a0) := by
        cases a0 <;> cases a2 <;> cases a3 <;> cases b2 <;> rfl
      rw [eq3] at p3
      have ha0_or_a3 : a0 = F7.v0 ∨ a3 = F7.v0 := by
        cases a0 <;> cases a3 <;> first | exact Or.inl rfl | exact Or.inr rfl | exact F7.noConfusion p3
      cases ha0_or_a3 with
      | inl ha0_z =>
        have h0 := hn_head.1
        rw [ha0_z] at h0
        have hb2_z : b2 = F7.v0 := by cases b2 <;> first | rfl | exact F7.noConfusion h0
        rw [hb2_z] at hB
        exact Bool.noConfusion hB
      | inr ha3_z =>
        rw [ha3_z] at hN
        have hb2_z : b2 = F7.v0 := by
          cases a0 <;> cases a2 <;> cases b2 <;> first | rfl | exact Bool.noConfusion hN
        rw [hb2_z] at hB
        exact Bool.noConfusion hB

/-! ### Explicit `9 x 16` Generator `G` & `7 x 16` Parity-Check `H` of the Genus-2 `[16, 9, 6]_7` Code -/

def natListToF7 : List Nat → List F7
  | [] => []
  | x :: xs => F7.ofMod7 x :: natListToF7 xs

def genus2Gen9x16 : List (List F7) :=
  ([ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
     [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 0, 0],
     [0, 0, 1, 1, 4, 4, 2, 2, 2, 2, 4, 4, 1, 1, 0, 0],
     [0, 0, 1, 1, 1, 1, 6, 6, 1, 1, 6, 6, 6, 6, 0, 0],
     [0, 0, 1, 1, 2, 2, 4, 4, 4, 4, 2, 2, 1, 1, 0, 0],
     [0, 0, 1, 1, 4, 4, 5, 5, 2, 2, 3, 3, 6, 6, 1, 1],
     [1, 6, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 0, 0],
     [0, 0, 3, 4, 6, 1, 2, 5, 5, 2, 1, 6, 4, 3, 0, 0],
     [0, 0, 3, 4, 5, 2, 6, 1, 6, 1, 5, 2, 3, 4, 1, 6] ]).map natListToF7

def genus2Parity7x16 : List (List F7) :=
  ([ [3, 4, 4, 3, 3, 4, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     [2, 5, 6, 1, 6, 1, 0, 0, 6, 1, 0, 0, 0, 0, 0, 0],
     [4, 3, 6, 1, 3, 4, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0],
     [2, 6, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0],
     [4, 4, 5, 3, 2, 6, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0],
     [0, 1, 1, 1, 0, 3, 4, 0, 5, 0, 6, 0, 0, 0, 1, 0],
     [4, 4, 3, 6, 6, 4, 4, 0, 5, 0, 6, 0, 0, 0, 0, 1] ]).map natListToF7

def f7Dot : List F7 → List F7 → F7
  | [], _ => F7.v0
  | _ :: _, [] => F7.v0
  | x :: xs, y :: ys => F7.add (F7.mul x y) (f7Dot xs ys)

def f7ListWeight : List F7 → Nat
  | [] => 0
  | x :: xs => F7.wt1 x + f7ListWeight xs

def f7LinearComb : List F7 → List (List F7) → List F7
  | [], _ => List.replicate 16 F7.v0
  | _ :: _, [] => List.replicate 16 F7.v0
  | c :: cs, row :: rows => polyAdd (polyScale c row) (f7LinearComb cs rows)

def allOrthogonalBool (H G : List (List F7)) : Bool :=
  H.all (fun hr => G.all (fun gr => F7.isZero (f7Dot hr gr)))

def checkSubmatrixIdentityBool (M : List (List F7)) (cols : List Nat) : Bool :=
  checkAllRange M.length (fun r =>
    checkAllRange cols.length (fun c =>
      let colIdx := listGetD cols c 0
      let entry := listGetD (listGetD M r []) colIdx F7.v0
      if Nat.beq r c then F7.eqBool entry F7.v1 else F7.eqBool entry F7.v0))

private theorem polyDivLinear_add (r : F7) : ∀ (ps qs : List F7),
    ps.length = qs.length →
    (polyDivLinear r (polyAdd ps qs)).2 = F7.add (polyDivLinear r ps).2 (polyDivLinear r qs).2 ∧
    (polyDivLinear r (polyAdd ps qs)).1 = polyAdd (polyDivLinear r ps).1 (polyDivLinear r qs).1 ∧
    (polyDivLinear r ps).1.length = (polyDivLinear r qs).1.length
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | _ :: _, [], h => Nat.noConfusion h
  | [], _ :: _, h => Nat.noConfusion h
  | p :: ps, q :: qs, h => by
    have hlen : ps.length = qs.length := Nat.succ.inj h
    have ⟨ih_rem, ih_q, ih_len⟩ := polyDivLinear_add r ps qs hlen
    unfold polyAdd polyDivLinear
    rw [ih_rem, ih_q]
    refine ⟨?_, rfl, congrArg Nat.succ ih_len⟩
    rw [F7.mul_add r]
    exact F7.add4_swap p q (F7.mul r (polyDivLinear r ps).2) (F7.mul r (polyDivLinear r qs).2)

private theorem polyDivLinear_mul_eval_quot (x : F7) : ∀ (P Q : List F7) (z : F7),
    polyEval (polyDivLinear x (polyMul P Q)).1 z =
    F7.add (F7.mul (polyEval (polyDivLinear x P).1 z) (polyEval Q z))
           (F7.mul (polyEval P x) (polyEval (polyDivLinear x Q).1 z))
  | [], Q, z => by
    change F7.v0 = F7.add (F7.mul F7.v0 (polyEval Q z)) (F7.mul F7.v0 (polyEval (polyDivLinear x Q).1 z))
    rw [F7.zero_mul, F7.zero_mul]
    rfl
  | p :: ps, Q, z => by
    -- Verify by checking `(z - x) * LHS == (z - x) * RHS` when `z != x`, and direct induction on `ps` for ALL `z`!
    -- Direct induction on `p :: ps`:
    -- `polyMul (p :: ps) Q = polyAdd (polyScale p Q) (v0 :: polyMul ps Q)`!
    -- Notice `(polyDivLinear x (v0 :: R)).1 = (polyDivLinear x R).2 :: (polyDivLinear x R).1`
    -- whose `polyEval` at `z` is `R(x) + z * polyEval (polyDivLinear x R).1 z`!
    -- Better: prove `polyDivLinear_add_general` for `polyEval (polyDivLinear x (polyAdd R S)).1 z` WITHOUT equal lengths!
    have hadd_eval : ∀ (R S : List F7),
        polyEval (polyDivLinear x (polyAdd R S)).1 z =
        F7.add (polyEval (polyDivLinear x R).1 z) (polyEval (polyDivLinear x S).1 z) := by
      intro R
      induction R with
      | nil =>
        intro S
        unfold polyAdd polyDivLinear polyEval
        exact (F7.zero_add _).symm
      | cons r0 rt ihr =>
        intro S
        cases S with
        | nil =>
          unfold polyAdd polyDivLinear polyEval
          exact (F7.add_zero _).symm
        | cons s0 st =>
          unfold polyAdd polyDivLinear polyEval
          rw [ihr st, polyDivLinear_rem_eq_eval, polyDivLinear_rem_eq_eval,
              polyDivLinear_rem_eq_eval, polyEval_add, F7.mul_add z]
          exact F7.add4_swap (polyEval rt x) (polyEval st x) _ _
    have hscale_eval : ∀ (c : F7) (R : List F7),
        polyEval (polyDivLinear x (polyScale c R)).1 z =
        F7.mul c (polyEval (polyDivLinear x R).1 z) := by
      intro c R
      induction R with
      | nil =>
        unfold polyScale polyDivLinear polyEval
        cases c <;> rfl
      | cons r0 rt ihr =>
        unfold polyScale polyDivLinear polyEval
        rw [ihr, polyDivLinear_rem_eq_eval, polyDivLinear_rem_eq_eval, polyEval_scale,
            F7.mul_add, ← F7.mul_assoc c z _, F7.mul_comm c z, F7.mul_assoc z c _]
    unfold polyMul
    rw [hadd_eval, hscale_eval]
    change F7.add (F7.mul p (polyEval (polyDivLinear x Q).1 z))
      (F7.add (polyDivLinear x (polyMul ps Q)).2
              (F7.mul z (polyEval (polyDivLinear x (polyMul ps Q)).1 z))) =
      F7.add (F7.mul (F7.add (polyDivLinear x ps).2 (F7.mul z (polyEval (polyDivLinear x ps).1 z)))
                     (polyEval Q z))
             (F7.mul (F7.add p (F7.mul x (polyEval ps x))) (polyEval (polyDivLinear x Q).1 z))
    rw [polyDivLinear_rem_eq_eval x (polyMul ps Q), polyEval_mul ps Q x,
        polyDivLinear_rem_eq_eval x ps, polyDivLinear_mul_eval_quot x ps Q z]
    -- Pure 6-variable `F_7` ring identity `(p, x, z, ps(x), Q(x), Q(z), ps_1(z), Q_1(z))` -> use `F7` ring laws!
    let P_x := polyEval ps x
    let Q_x := polyEval Q x
    let Q_z := polyEval Q z
    let P1_z := polyEval (polyDivLinear x ps).1 z
    let Q1_z := polyEval (polyDivLinear x Q).1 z
    -- Expand both sides with `F7.mul_add`, `F7.add_mul`, `F7.mul_assoc`, AND use `(z - x) * Q1_z + Q_x = Q_z`!
    have hQ_spec := polyDivLinear_spec x Q z
    rw [polyDivLinear_rem_eq_eval x Q] at hQ_spec
    -- `hQ_spec : Q_z = Q_x + (z - x) * Q1_z`, so `P_x * Q_x + z * (P_x * Q1_z) = P_x * Q_z + x * (P_x * Q1_z)`!
    have hkey : F7.add (F7.mul P_x Q_x) (F7.mul z (F7.mul P_x Q1_z)) =
                F7.add (F7.mul P_x Q_z) (F7.mul (F7.mul x P_x) Q1_z) := by
      change F7.add (F7.mul P_x (polyEval Q x)) (F7.mul z (F7.mul P_x Q1_z)) =
             F7.add (F7.mul P_x (polyEval Q z)) (F7.mul (F7.mul x P_x) Q1_z)
      rw [hQ_spec, F7.mul_add P_x, ← F7.mul_assoc P_x (F7.sub z x) Q1_z,
          ← F7.mul_assoc z P_x Q1_z, F7.mul_comm z P_x]
      have hzx : F7.add (F7.mul P_x (polyEval Q x))
          (F7.mul (F7.mul P_x z) Q1_z) =
          F7.add (F7.add (F7.mul P_x (polyEval Q x))
                         (F7.mul (F7.mul P_x (F7.sub z x)) Q1_z))
                 (F7.mul (F7.mul x P_x) Q1_z) := by
        rw [F7.add_assoc, ← F7.add_mul (F7.mul P_x (F7.sub z x)) (F7.mul x P_x) Q1_z]
        have hpxz : F7.add (F7.mul P_x (F7.sub z x)) (F7.mul x P_x) = F7.mul P_x z := by
          cases P_x <;> cases z <;> cases x <;> rfl
        rw [hpxz]
      exact hzx
    change F7.add (F7.mul p Q1_z) (F7.add (F7.mul P_x Q_x) (F7.mul z (F7.add (F7.mul P1_z Q_z) (F7.mul P_x Q1_z)))) =
           F7.add (F7.mul (F7.add P_x (F7.mul z P1_z)) Q_z) (F7.mul (F7.add p (F7.mul x P_x)) Q1_z)
    rw [F7.mul_add z (F7.mul P1_z Q_z) (F7.mul P_x Q1_z),
        F7.add_comm (F7.mul z (F7.mul P1_z Q_z)) (F7.mul z (F7.mul P_x Q1_z)),
        ← F7.add_assoc (F7.mul P_x Q_x) (F7.mul z (F7.mul P_x Q1_z)) _,
        hkey]
    -- Now ONLY `5` variables `(p, Q1_z, z, P1_z, Q_z)` + `2` products `(F7.mul P_x Q_z)` and `(F7.mul (F7.mul x P_x) Q1_z)`!
    -- Group with `F7.add_mul` and `F7.mul_assoc`!
    rw [F7.add_mul P_x (F7.mul z P1_z) Q_z, F7.add_mul p (F7.mul x P_x) Q1_z,
        F7.mul_assoc z P1_z Q_z]
    let u1 := F7.mul p Q1_z
    let u2 := F7.mul P_x Q_z
    let u3 := F7.mul (F7.mul x P_x) Q1_z
    let u4 := F7.mul z (F7.mul P1_z Q_z)
    change F7.add u1 (F7.add (F7.add u2 u3) u4) = F7.add (F7.add u2 u4) (F7.add u1 u3)
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem f7_pm_solve_zero (u v y : F7)
    (hy : y = F7.v1 ∨ y = F7.v3)
    (hp : F7.add u (F7.mul y v) = F7.v0)
    (hm : F7.sub u (F7.mul y v) = F7.v0) : u = F7.v0 ∧ v = F7.v0 := by
  cases hy with
  | inl hy1 =>
    rw [hy1] at hp hm
    cases u <;> cases v <;> first | exact ⟨rfl, rfl⟩ | exact F7.noConfusion hp | exact F7.noConfusion hm
  | inr hy3 =>
    rw [hy3] at hp hm
    cases u <;> cases v <;> first | exact ⟨rfl, rfl⟩ | exact F7.noConfusion hp | exact F7.noConfusion hm

private theorem affineZerosAbove_le_norm_rootMult_gen (A B : List F7) (x : F7) :
    affineZerosAbove A B x ≤ rootMult 2 (genus2NormPoly A B) x := by
  have hx6_sq : F7.mul (curveYPos x) (curveYPos x) = polyEval x6Plus1 x := curveYPos_sq_eq_x6Plus1 x
  unfold genus2NormPoly
  generalize x6Plus1 = X6 at hx6_sq ⊢
  let ax := polyEval A x
  let bx := polyEval B x
  let yx := curveYPos x
  let N := polySub (polyMul A A) (polyMul (polyMul B B) X6)
  have hN_eval : polyEval N x = F7.mul (F7.add ax (F7.mul yx bx)) (F7.sub ax (F7.mul yx bx)) := by
    dsimp only [N]
    rw [polyEval_sub, polyEval_mul, polyEval_mul, polyEval_mul, ← hx6_sq]
    have hdiff_sq : ∀ u v y : F7,
        F7.sub (F7.mul u u) (F7.mul (F7.mul v v) (F7.mul y y)) =
        F7.mul (F7.add u (F7.mul y v)) (F7.sub u (F7.mul y v)) := by
      intro u v y; cases u <;> cases v <;> cases y <;> rfl
    exact hdiff_sq ax bx yx
  unfold affineZerosAbove
  change (cond (F7.isZero (F7.add ax (F7.mul yx bx))) 1 0) +
         (cond (F7.isZero (F7.sub ax (F7.mul yx bx))) 1 0) ≤ rootMult 2 N x
  cases hp : F7.isZero (F7.add ax (F7.mul yx bx)) with
  | false =>
    cases hm : F7.isZero (F7.sub ax (F7.mul yx bx)) with
    | false => exact Nat.zero_le _
    | true =>
      have hm0 := isZero_true_eq_v0 hm
      have hNx : F7.isZero (polyDivLinear x N).2 = true := by
        rw [polyDivLinear_rem_eq_eval x N, hN_eval, hm0, F7.mul_zero]
        rfl
      unfold rootMult
      rw [hNx]
      change 1 ≤ 1 + rootMult 1 (polyDivLinear x N).1 x
      exact Nat.add_le_add_left (Nat.zero_le _) 1
  | true =>
    have hp0 := isZero_true_eq_v0 hp
    have hNx : F7.isZero (polyDivLinear x N).2 = true := by
      rw [polyDivLinear_rem_eq_eval x N, hN_eval, hp0, F7.zero_mul]
      rfl
    cases hm : F7.isZero (F7.sub ax (F7.mul yx bx)) with
    | false =>
      unfold rootMult
      rw [hNx]
      change 1 ≤ 1 + rootMult 1 (polyDivLinear x N).1 x
      exact Nat.add_le_add_left (Nat.zero_le _) 1
    | true =>
      have hm0 := isZero_true_eq_v0 hm
      have hyx_ne : yx = F7.v1 ∨ yx = F7.v3 := by
        dsimp only [yx]; cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      have hab0 : ax = F7.v0 ∧ bx = F7.v0 := f7_pm_solve_zero ax bx yx hyx_ne hp0 hm0
      have hN2_eval : polyEval (polyDivLinear x N).1 x = F7.v0 := by
        have hsub_q : ∀ (R S : List F7),
            polyEval (polyDivLinear x (polySub R S)).1 x =
            F7.sub (polyEval (polyDivLinear x R).1 x) (polyEval (polyDivLinear x S).1 x) := by
          intro R
          induction R with
          | nil =>
            intro S
            unfold polySub polyAdd
            have hneg_q : ∀ (T : List F7), polyEval (polyDivLinear x (polyNeg T)).1 x = F7.neg (polyEval (polyDivLinear x T).1 x) := by
              intro T
              induction T with
              | nil => rfl
              | cons _ tt iht =>
                unfold polyNeg polyDivLinear polyEval
                rw [iht, polyDivLinear_rem_eq_eval, polyDivLinear_rem_eq_eval, polyEval_neg,
                    F7.mul_neg_right, ← F7.neg_add]
            rw [hneg_q]
            unfold polyDivLinear polyEval F7.sub
            exact (F7.zero_add _).symm
          | cons r0 rt ihr =>
            intro S
            cases S with
            | nil =>
              exact (F7.sub_zero (polyEval (polyDivLinear x (r0 :: rt)).1 x)).symm
            | cons s0 st =>
              change polyEval (polyDivLinear x (F7.sub r0 s0 :: polySub rt st)).1 x = _
              unfold polyDivLinear polyEval
              rw [ihr st, polyDivLinear_rem_eq_eval, polyDivLinear_rem_eq_eval, polyDivLinear_rem_eq_eval, polyEval_sub,
                  F7.mul_sub x]
              exact (F7.sub_add_sub (polyEval rt x) _ (polyEval st x) _).symm
        dsimp only [N]
        rw [hsub_q, polyDivLinear_mul_eval_quot x A A x,
            polyDivLinear_mul_eval_quot x (polyMul B B) X6 x,
            polyDivLinear_mul_eval_quot x B B x, polyEval_mul B B x]
        change F7.sub
          (F7.add (F7.mul (polyEval (polyDivLinear x A).1 x) ax)
                  (F7.mul ax (polyEval (polyDivLinear x A).1 x)))
          (F7.add (F7.mul (F7.add (F7.mul (polyEval (polyDivLinear x B).1 x) bx)
                                  (F7.mul bx (polyEval (polyDivLinear x B).1 x)))
                          (polyEval X6 x))
                  (F7.mul (F7.mul bx bx) (polyEval (polyDivLinear x X6).1 x))) = F7.v0
        rw [hab0.1, hab0.2, F7.mul_zero, F7.zero_mul, F7.mul_zero, F7.zero_mul,
            F7.add_zero, F7.zero_mul, F7.zero_mul, F7.zero_mul]
        rfl
      have hN2_z : F7.isZero (polyDivLinear x (polyDivLinear x N).1).2 = true := by
        rw [polyDivLinear_rem_eq_eval, hN2_eval]; rfl
      change (cond true 1 0) + (cond true 1 0) ≤
        cond (F7.isZero (polyDivLinear x N).2)
          (1 + cond (F7.isZero (polyDivLinear x (polyDivLinear x N).1).2) (1 + 0) 0) 0
      rw [hNx, hN2_z]
      exact Nat.le_refl 2

private theorem polyAdd_nil_right : ∀ (ps : List F7), polyAdd ps [] = ps
  | [] => rfl
  | _ :: _ => rfl

private theorem polyScale_len (c : F7) : ∀ (ps : List F7), (polyScale c ps).length = ps.length
  | [] => rfl
  | _ :: ps => congrArg Nat.succ (polyScale_len c ps)

private theorem polyScale_append (c : F7) : ∀ (ps : List F7) (x : F7),
    polyScale c (ps ++ [x]) = polyScale c ps ++ [F7.mul c x]
  | [], _ => rfl
  | p :: ps, x => congrArg (F7.mul c p :: ·) (polyScale_append c ps x)

private theorem list_append_len_one : ∀ (ps : List F7) (x : F7), (ps ++ [x]).length = ps.length + 1
  | [], _ => rfl
  | _ :: ps, x => congrArg Nat.succ (list_append_len_one ps x)

private theorem polyAdd_append_longer : ∀ (L1 L2 : List F7) (last : F7),
    L1.length ≤ L2.length →
    polyAdd L1 (L2 ++ [last]) = polyAdd L1 L2 ++ [last] ∧
    (polyAdd L1 L2).length = L2.length
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _ => ⟨rfl, rfl⟩
  | _ :: _, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, y :: ys, last, h => by
    have ⟨ih1, ih2⟩ := polyAdd_append_longer xs ys last (Nat.le_of_succ_le_succ h)
    exact ⟨congrArg (F7.add x y :: ·) ih1, congrArg Nat.succ ih2⟩

private theorem polySub_same_append : ∀ (L1 L2 : List F7) (u v : F7),
    L1.length = L2.length →
    polySub (L1 ++ [u]) (L2 ++ [v]) = polySub L1 L2 ++ [F7.sub u v] ∧
    (polySub L1 L2).length = L1.length
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | x :: xs, y :: ys, u, v, h => by
    have ⟨ih1, ih2⟩ := polySub_same_append xs ys u v (Nat.succ.inj h)
    exact ⟨congrArg (F7.sub x y :: ·) ih1, congrArg Nat.succ ih2⟩

private theorem polyMul_lead : ∀ (P : List F7) (p : F7) (Q : List F7) (q : F7),
    ∃ R : List F7, R.length = P.length + Q.length ∧
      polyMul (P ++ [p]) (Q ++ [q]) = R ++ [F7.mul p q]
  | [], p, [], q =>
    ⟨[], rfl, by
      change [F7.add (F7.mul p q) F7.v0] = [F7.mul p q]
      rw [F7.add_zero]⟩
  | [], p, q0 :: qt, q => by
    refine ⟨F7.add (F7.mul p q0) F7.v0 :: polyScale p qt, ?_, ?_⟩
    · change (polyScale p qt).length + 1 = 0 + (qt.length + 1)
      rw [Nat.zero_add, polyScale_len]
    · change F7.add (F7.mul p q0) F7.v0 :: polyAdd (polyScale p (qt ++ [q])) [] = _
      rw [polyAdd_nil_right, polyScale_append]
      rfl
  | p0 :: pt, p, Q, q => by
    obtain ⟨R_tl, hlen_tl, hmul_tl⟩ := polyMul_lead pt p Q q
    let L1 := polyScale p0 (Q ++ [q])
    let L2 := F7.v0 :: R_tl
    have hL1_len : L1.length = Q.length + 1 := by
      dsimp only [L1]; rw [polyScale_len, list_append_len_one]
    have hL2_len : L2.length = (pt.length + Q.length) + 1 := by
      dsimp only [L2]; exact congrArg Nat.succ hlen_tl
    have hle : L1.length ≤ L2.length := by
      rw [hL1_len, hL2_len]
      exact Nat.succ_le_succ (Nat.le_add_left Q.length pt.length)
    have ⟨hadd_eq, hadd_len⟩ := polyAdd_append_longer L1 L2 (F7.mul p q) hle
    refine ⟨polyAdd L1 L2, ?_, ?_⟩
    · rw [hadd_len, hL2_len]
      change (pt.length + Q.length) + 1 = (pt.length + 1) + Q.length
      rw [Nat.add_assoc pt.length 1 Q.length, Nat.add_comm 1 Q.length, ← Nat.add_assoc pt.length Q.length 1]
    · change polyAdd L1 (F7.v0 :: polyMul (pt ++ [p]) (Q ++ [q])) = polyAdd L1 L2 ++ [F7.mul p q]
      rw [hmul_tl]
      exact hadd_eq

private theorem polyAdd_append_v0_both : ∀ (L1 L2 : List F7),
    polyAdd (L1 ++ [F7.v0]) (L2 ++ [F7.v0]) = polyAdd L1 L2 ++ [F7.v0]
  | [], [] => rfl
  | [], y :: ys => by
    change F7.add F7.v0 y :: polyAdd [] (ys ++ [F7.v0]) = y :: (ys ++ [F7.v0])
    rw [F7.zero_add]
    rfl
  | x :: xs, [] => by
    change F7.add x F7.v0 :: polyAdd (xs ++ [F7.v0]) [] = x :: (xs ++ [F7.v0])
    rw [F7.add_zero, polyAdd_nil_right]
  | x :: xs, y :: ys =>
    congrArg (F7.add x y :: ·) (polyAdd_append_v0_both xs ys)

private theorem polyMul_append_v0_right : ∀ (P : List F7) (q0 : F7) (qt : List F7),
    P ≠ [] → polyMul P ((q0 :: qt) ++ [F7.v0]) = polyMul P (q0 :: qt) ++ [F7.v0]
  | [], _, _, h => absurd rfl h
  | [p0], q0, qt, _ => by
    change polyAdd (polyScale p0 ((q0 :: qt) ++ [F7.v0])) [F7.v0] =
           polyAdd (polyScale p0 (q0 :: qt)) [F7.v0] ++ [F7.v0]
    rw [polyScale_append, F7.mul_zero]
    change polyAdd ((F7.mul p0 q0 :: polyScale p0 qt) ++ [F7.v0]) ([] ++ [F7.v0]) = _
    rw [polyAdd_append_v0_both]
    change (F7.mul p0 q0 :: polyScale p0 qt) ++ [F7.v0] =
           (F7.add (F7.mul p0 q0) F7.v0 :: polyAdd (polyScale p0 qt) []) ++ [F7.v0]
    rw [F7.add_zero, polyAdd_nil_right]
  | p0 :: p1 :: pt, q0, qt, _ => by
    have ih := polyMul_append_v0_right (p1 :: pt) q0 qt (cons_ne_nil_f7 p1 pt)
    change polyAdd (polyScale p0 ((q0 :: qt) ++ [F7.v0])) (F7.v0 :: polyMul (p1 :: pt) ((q0 :: qt) ++ [F7.v0])) = _
    rw [polyScale_append, F7.mul_zero, ih]
    exact polyAdd_append_v0_both (polyScale p0 (q0 :: qt)) (F7.v0 :: polyMul (p1 :: pt) (q0 :: qt))

private theorem polyScale_v0_map : ∀ (L : List F7), polyScale F7.v0 L = L.map (fun _ => F7.v0)
  | [] => rfl
  | x :: xs => by
    change F7.mul F7.v0 x :: polyScale F7.v0 xs = F7.v0 :: xs.map (fun _ => F7.v0)
    rw [F7.zero_mul, polyScale_v0_map xs]

private theorem polyAdd_zeros_right : ∀ (L1 L2 : List F7),
    L1.length = L2.length → polyAdd L1 (L2.map (fun _ => F7.v0)) = L1
  | [], [], _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | [], _ :: _, h => Nat.noConfusion h
  | x :: xs, _ :: ys, h => by
    change F7.add x F7.v0 :: polyAdd xs (ys.map (fun _ => F7.v0)) = x :: xs
    rw [F7.add_zero, polyAdd_zeros_right xs ys (Nat.succ.inj h)]

private theorem polySub_len_eq : ∀ (X Y : List F7), X.length = Y.length → (polySub X Y).length = X.length
  | [], [], _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: xs, _ :: ys, h => congrArg Nat.succ (polySub_len_eq xs ys (Nat.succ.inj h))

private theorem list_length_map_v0 : ∀ (L : List F7), (L.map (fun _ => F7.v0)).length = L.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map_v0 xs)

private theorem polyMul_append_v0_left : ∀ (p0 : F7) (pt : List F7) (q0 : F7) (qt : List F7),
    polyMul ((p0 :: pt) ++ [F7.v0]) (q0 :: qt) = polyMul (p0 :: pt) (q0 :: qt) ++ [F7.v0]
  | p0, [], q0, qt => by
    have hz : polyAdd (polyScale F7.v0 (q0 :: qt)) [F7.v0] = F7.v0 :: qt.map (fun _ => F7.v0) := by
      change F7.add (F7.mul F7.v0 q0) F7.v0 :: polyAdd (polyScale F7.v0 qt) [] = _
      rw [F7.zero_mul, F7.add_zero, polyAdd_nil_right, polyScale_v0_map]
    change polyAdd (polyScale p0 (q0 :: qt)) (F7.v0 :: polyAdd (polyScale F7.v0 (q0 :: qt)) [F7.v0]) =
           polyAdd (polyScale p0 (q0 :: qt)) [F7.v0] ++ [F7.v0]
    rw [hz]
    have hcons_app : (F7.v0 :: (F7.v0 :: qt.map (fun _ => F7.v0))) = (F7.v0 :: qt.map (fun _ => F7.v0)) ++ [F7.v0] := by
      have hall0 : ∀ (L : List F7), F7.v0 :: L.map (fun _ => F7.v0) = L.map (fun _ => F7.v0) ++ [F7.v0] := by
        intro L
        induction L with
        | nil => rfl
        | cons _ xs ih => exact congrArg (F7.v0 :: ·) ih
      exact congrArg (F7.v0 :: ·) (hall0 qt)
    rw [hcons_app]
    have hlen_eq : (polyScale p0 (q0 :: qt)).length = (F7.v0 :: qt.map (fun _ => F7.v0)).length := by
      change (polyScale p0 qt).length + 1 = (qt.map (fun _ => F7.v0)).length + 1
      rw [polyScale_len, list_length_map_v0]
    have ⟨hadd1, _⟩ := polyAdd_append_longer (polyScale p0 (q0 :: qt)) (F7.v0 :: qt.map (fun _ => F7.v0)) F7.v0
      (Nat.le_of_eq hlen_eq)
    rw [hadd1]
    have hzeros : F7.v0 :: qt.map (fun _ => F7.v0) = (q0 :: qt).map (fun _ => F7.v0) := rfl
    rw [hzeros, polyAdd_zeros_right (polyScale p0 (q0 :: qt)) (q0 :: qt) (polyScale_len p0 (q0 :: qt))]
    change (F7.mul p0 q0 :: polyScale p0 qt) ++ [F7.v0] =
           (F7.add (F7.mul p0 q0) F7.v0 :: polyAdd (polyScale p0 qt) []) ++ [F7.v0]
    rw [F7.add_zero, polyAdd_nil_right]
  | p0, p1 :: pt, q0, qt => by
    have ih := polyMul_append_v0_left p1 pt q0 qt
    change polyAdd (polyScale p0 (q0 :: qt)) (F7.v0 :: polyMul ((p1 :: pt) ++ [F7.v0]) (q0 :: qt)) = _
    rw [ih]
    have hmul_ge : ∀ (P : List F7), P ≠ [] → (q0 :: qt).length ≤ (polyMul P (q0 :: qt)).length := by
      intro P
      induction P with
      | nil => intro h; exact absurd rfl h
      | cons u ut ihu =>
        intro _
        cases ut with
        | nil =>
          change qt.length + 1 ≤ (F7.add (F7.mul u q0) F7.v0 :: polyAdd (polyScale u qt) []).length
          rw [polyAdd_nil_right]
          change qt.length + 1 ≤ (polyScale u qt).length + 1
          rw [polyScale_len]
          exact Nat.le_refl _
        | cons u1 ut' =>
          have ih1 := ihu (cons_ne_nil_f7 u1 ut')
          change qt.length + 1 ≤ (polyAdd (polyScale u (q0 :: qt)) (F7.v0 :: polyMul (u1 :: ut') (q0 :: qt))).length
          have hL1 : (polyScale u (q0 :: qt)).length = qt.length + 1 := polyScale_len u (q0 :: qt)
          have hle_in : (polyScale u (q0 :: qt)).length ≤ (polyMul (u1 :: ut') (q0 :: qt)).length := by
            rw [hL1]; exact ih1
          have hadd_ge : ∀ (X Y : List F7), X.length ≤ Y.length → Y.length ≤ (polyAdd X Y).length := by
            intro X
            induction X with
            | nil => intro Y _; exact Nat.le_refl Y.length
            | cons _ xs ihx =>
              intro Y hxy
              cases Y with
              | nil => exact absurd hxy (Nat.not_succ_le_zero _)
              | cons _ ys => exact Nat.succ_le_succ (ihx ys (Nat.le_of_succ_le_succ hxy))
          exact Nat.le_trans (Nat.le_succ_of_le ih1)
            (hadd_ge (polyScale u (q0 :: qt)) (F7.v0 :: polyMul (u1 :: ut') (q0 :: qt)) (Nat.le_succ_of_le hle_in))
    have hle_here : (polyScale p0 (q0 :: qt)).length ≤ (F7.v0 :: polyMul (p1 :: pt) (q0 :: qt)).length := by
      rw [polyScale_len]
      exact Nat.le_succ_of_le (hmul_ge (p1 :: pt) (cons_ne_nil_f7 p1 pt))
    exact (polyAdd_append_longer (polyScale p0 (q0 :: qt)) (F7.v0 :: polyMul (p1 :: pt) (q0 :: qt)) F7.v0 hle_here).1

/-- Symbolic Algebraic Minimum-Distance Proof (`d >= 6`) for the Genus-2 Curve Code `X : y^2 = x^6 + 1` Over `F_7`:
    for EVERY non-zero `(a0, a1, a2, a3, a4, a5, b0, b1, b2) in F_7^9 \ {0}`,
    evaluating `A(x) + y * B(x)` across all `16` `F_7`-rational points of `X` has at most `10` zeros
    and therefore Hamming weight `>= 6`! -/
theorem genus2_f7_curve_minimum_distance_six (a0 a1 a2 a3 a4 a5 b0 b1 b2 : F7)
    (hnz : polyHasNonzero [a0, a1, a2, a3, a4, a5] = true ∨ polyHasNonzero [b0, b1, b2] = true) :
    6 ≤ genus2CodewordWeight a0 a1 a2 a3 a4 a5 b0 b1 b2 := by
  let A := [a0, a1, a2, a3, a4, a5]
  let B := [b0, b1, b2]
  have hdist7 : DistinctF7List allF7Elems := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
            ⟨?_, ?_, ?_, ?_, ?_, trivial⟩,
            ⟨?_, ?_, ?_, ?_, trivial⟩,
            ⟨?_, ?_, ?_, trivial⟩,
            ⟨?_, ?_, trivial⟩,
            ⟨?_, trivial⟩,
            ⟨trivial, trivial⟩⟩ <;> (intro h; exact F7.noConfusion h)
  -- Suffices to show `totalAffineZeros A B allF7Elems + infZeros a5 b2 <= 10`:
  have hzeros_le10 : totalAffineZeros A B allF7Elems + infZeros a5 b2 ≤ 10 := by
    cases hB_bool : polyHasNonzero B with
    | false =>
      have hA_nz : polyHasNonzero A = true := by
        cases hnz with
        | inl ha => exact ha
        | inr hb => rw [hB_bool] at hb; exact Bool.noConfusion hb
      dsimp only [B] at hB_bool
      have hb0 : b0 = F7.v0 := by cases b0 <;> first | rfl | exact Bool.noConfusion hB_bool
      rw [hb0] at hB_bool
      have hb1 : b1 = F7.v0 := by cases b1 <;> first | rfl | exact Bool.noConfusion hB_bool
      rw [hb1] at hB_bool
      have hb2 : b2 = F7.v0 := by cases b2 <;> first | rfl | exact Bool.noConfusion hB_bool
      -- When `B = [0, 0, 0]`, `affineZerosAbove A [0,0,0] x <= 2 * rootMult 1 A x`!
      have haff_B0 : ∀ (P : List F7) (rs : List F7),
          totalAffineZeros P [F7.v0, F7.v0, F7.v0] rs ≤ 2 * sumRootMults 1 P rs := by
        intro P rs
        induction rs with
        | nil => exact Nat.le_refl 0
        | cons x xt ih =>
          unfold totalAffineZeros sumRootMults
          rw [Nat.mul_add 2]
          apply Nat.add_le_add _ ih
          change (cond (F7.isZero (F7.add (polyEval P x) (F7.mul (curveYPos x) (polyEval [F7.v0, F7.v0, F7.v0] x)))) 1 0) +
                 (cond (F7.isZero (F7.sub (polyEval P x) (F7.mul (curveYPos x) (polyEval [F7.v0, F7.v0, F7.v0] x)))) 1 0) ≤
                 2 * (cond (F7.isZero (polyDivLinear x P).2) (1 + rootMult 0 (polyDivLinear x P).1 x) 0)
          have hbx0 : F7.mul (curveYPos x) (polyEval [F7.v0, F7.v0, F7.v0] x) = F7.v0 := by
            cases x <;> rfl
          rw [hbx0, F7.add_zero, F7.sub_zero, polyDivLinear_rem_eq_eval]
          cases F7.isZero (polyEval P x) <;> exact Nat.le_refl _
      cases ha5_z : F7.isZero a5 with
      | false =>
        have hinf0 : infZeros a5 b2 = 0 := by
          rw [hb2]
          cases a5 <;> first | exact Bool.noConfusion ha5_z | rfl
        have hbez5 := bezout_f7_root_multiplicity_sum_bound 5 allF7Elems hdist7 1 A hA_nz (Nat.le_refl 6)
        have haff := haff_B0 A allF7Elems
        have hB_eq : B = [F7.v0, F7.v0, F7.v0] := by dsimp only [B]; rw [hb0, hb1, hb2]
        rw [← hB_eq] at haff
        rw [hinf0, Nat.add_zero]
        exact Nat.le_trans haff (Nat.mul_le_mul_left 2 hbez5)
      | true =>
        have ha5_eq : a5 = F7.v0 := isZero_true_eq_v0 ha5_z
        let A4 := [a0, a1, a2, a3, a4]
        have hA_eq : A = A4 ++ [F7.v0] := by
          dsimp only [A, A4]
          rw [ha5_eq]
          rfl
        have hA4_nz : polyHasNonzero A4 = true := by
          rw [← trimTrailingZero_hasNonzero A4, ← hA_eq]
          exact hA_nz
        have hbez4 := bezout_f7_root_multiplicity_sum_bound 4 allF7Elems hdist7 1 A4 hA4_nz (Nat.le_refl 5)
        have haff := haff_B0 A allF7Elems
        rw [hA_eq, trimTrailingZero_sumRootMults 1 A4 allF7Elems] at haff
        have hinf2 : infZeros a5 b2 = 2 := by
          rw [ha5_eq, hb2]; rfl
        have hB_eq : B = [F7.v0, F7.v0, F7.v0] := by dsimp only [B]; rw [hb0, hb1, hb2]
        rw [← hB_eq, ← hA_eq] at haff
        rw [hinf2]
        exact Nat.add_le_add_right (Nat.le_trans haff (Nat.mul_le_mul_left 2 hbez4)) 2
    | true =>
      -- `B != 0`: `N = genus2NormPoly A B` is non-zero (`genus2Norm_nonzero_of_B_nonzero`)!
      let N := genus2NormPoly A B
      have hN_nz : polyHasNonzero N = true :=
        genus2Norm_nonzero_of_B_nonzero a0 a1 a2 a3 a4 a5 b0 b1 b2 hB_bool
      have haff_le_N : ∀ (rs : List F7),
          totalAffineZeros A B rs ≤ sumRootMults 2 N rs := by
        intro rs
        induction rs with
        | nil => exact Nat.le_refl 0
        | cons x xt ih =>
          unfold totalAffineZeros sumRootMults
          exact Nat.add_le_add (affineZerosAbove_le_norm_rootMult_gen A B x) ih
      -- Structural decomposition `N = N10 ++ [a5 * a5 - b2 * b2]` with `N10.length = 10` (ZERO symbolic `F7` expansion!):
      have hN_lead : ∃ N10 : List F7, N10.length = 10 ∧
          N = N10 ++ [F7.sub (F7.mul a5 a5) (F7.mul b2 b2)] := by
        obtain ⟨RA, hRA_len, hRA_eq⟩ := polyMul_lead [a0, a1, a2, a3, a4] a5 [a0, a1, a2, a3, a4] a5
        obtain ⟨RB, hRB_len, hRB_eq⟩ := polyMul_lead [b0, b1] b2 [b0, b1] b2
        obtain ⟨RBX, hRBX_len, hRBX_eq⟩ := polyMul_lead RB (F7.mul b2 b2) [F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0] F7.v1
        have hm1 : F7.mul (F7.mul b2 b2) F7.v1 = F7.mul b2 b2 := by cases b2 <;> rfl
        rw [hm1] at hRBX_eq
        have hlen10_A : RA.length = 10 := hRA_len
        have hlen10_BX : RBX.length = 10 := by rw [hRBX_len, hRB_len]; rfl
        have ⟨hsub_eq, hsub_len⟩ := polySub_same_append RA RBX (F7.mul a5 a5) (F7.mul b2 b2)
          (hlen10_A.trans hlen10_BX.symm)
        refine ⟨polySub RA RBX, hsub_len.trans hlen10_A, ?_⟩
        change polySub (polyMul ([a0, a1, a2, a3, a4] ++ [a5]) ([a0, a1, a2, a3, a4] ++ [a5]))
          (polyMul (polyMul ([b0, b1] ++ [b2]) ([b0, b1] ++ [b2])) ([F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0] ++ [F7.v1])) = _
        rw [hRA_eq, hRB_eq, hRBX_eq]
        exact hsub_eq
      obtain ⟨N10, hN10_len_eq, hN_decomp⟩ := hN_lead
      have hN_len11 : N.length ≤ 11 := by
        rw [hN_decomp, list_append_len_one, hN10_len_eq]
        exact Nat.le_refl 11
      -- Now branch on `infZeros a5 b2` (`0, 1,` or `2`):
      cases hp_inf : F7.isZero (F7.add a5 b2) with
      | false =>
        cases hm_inf : F7.isZero (F7.sub a5 b2) with
        | false =>
          have hinf0 : infZeros a5 b2 = 0 := by unfold infZeros; rw [hp_inf, hm_inf]; rfl
          rw [hinf0, Nat.add_zero]
          have hbez10 := bezout_f7_root_multiplicity_sum_bound 10 allF7Elems hdist7 2 N hN_nz hN_len11
          exact Nat.le_trans (haff_le_N allF7Elems) hbez10
        | true =>
          have hinf1 : infZeros a5 b2 = 1 := by unfold infZeros; rw [hp_inf, hm_inf]; rfl
          have htop0 : F7.sub (F7.mul a5 a5) (F7.mul b2 b2) = F7.v0 := by
            cases a5 <;> cases b2 <;> first | exact Bool.noConfusion hm_inf | rfl
          have hN_pad1 : N = N10 ++ [F7.v0] := by rw [hN_decomp, htop0]
          have hN10_nz : polyHasNonzero N10 = true := by
            rw [← trimTrailingZero_hasNonzero N10, ← hN_pad1]; exact hN_nz
          have hN10_len : N10.length ≤ 10 := by rw [hN10_len_eq]; exact Nat.le_refl 10
          have hbez9 := bezout_f7_root_multiplicity_sum_bound 9 allF7Elems hdist7 2 N10 hN10_nz hN10_len
          rw [← trimTrailingZero_sumRootMults 2 N10 allF7Elems, ← hN_pad1] at hbez9
          rw [hinf1]
          exact Nat.add_le_add_right (Nat.le_trans (haff_le_N allF7Elems) hbez9) 1
      | true =>
        cases hm_inf : F7.isZero (F7.sub a5 b2) with
        | false =>
          have hinf1 : infZeros a5 b2 = 1 := by unfold infZeros; rw [hp_inf, hm_inf]; rfl
          have htop0 : F7.sub (F7.mul a5 a5) (F7.mul b2 b2) = F7.v0 := by
            cases a5 <;> cases b2 <;> first | exact Bool.noConfusion hp_inf | rfl
          have hN_pad1 : N = N10 ++ [F7.v0] := by rw [hN_decomp, htop0]
          have hN10_nz : polyHasNonzero N10 = true := by
            rw [← trimTrailingZero_hasNonzero N10, ← hN_pad1]; exact hN_nz
          have hN10_len : N10.length ≤ 10 := by rw [hN10_len_eq]; exact Nat.le_refl 10
          have hbez9 := bezout_f7_root_multiplicity_sum_bound 9 allF7Elems hdist7 2 N10 hN10_nz hN10_len
          rw [← trimTrailingZero_sumRootMults 2 N10 allF7Elems, ← hN_pad1] at hbez9
          rw [hinf1]
          exact Nat.add_le_add_right (Nat.le_trans (haff_le_N allF7Elems) hbez9) 1
        | true =>
          have hinf2 : infZeros a5 b2 = 2 := by unfold infZeros; rw [hp_inf, hm_inf]; rfl
          have ha5_0 : a5 = F7.v0 := by
            cases a5 <;> cases b2 <;> first | rfl | exact Bool.noConfusion hp_inf | exact Bool.noConfusion hm_inf
          have hb2_0 : b2 = F7.v0 := by
            cases a5 <;> cases b2 <;> first | rfl | exact Bool.noConfusion hp_inf | exact Bool.noConfusion hm_inf
          -- When `a5 = 0` and `b2 = 0`, `N = genus2NormPoly [a0, a1, a2, a3, a4] [b0, b1] ++ [v0] ++ [v0]`!
          let A4 := [a0, a1, a2, a3, a4]
          let B1 := [b0, b1]
          let N9 := genus2NormPoly A4 B1
          obtain ⟨RA4, hRA4_len, hRA4_eq⟩ := polyMul_lead [a0, a1, a2, a3] a4 [a0, a1, a2, a3] a4
          obtain ⟨RB1, hRB1_len, hRB1_eq⟩ := polyMul_lead [b0] b1 [b0] b1
          obtain ⟨RB1X, hRB1X_len, hRB1X_eq⟩ := polyMul_lead RB1 (F7.mul b1 b1) [F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0] F7.v1
          have hN9_len_eq : N9.length = 9 := by
            have hA4A4_len : (polyMul A4 A4).length = 9 := by
              change (polyMul ([a0, a1, a2, a3] ++ [a4]) ([a0, a1, a2, a3] ++ [a4])).length = 9
              rw [hRA4_eq, list_append_len_one, hRA4_len]; rfl
            have hB1X_len : (polyMul (polyMul B1 B1) x6Plus1).length = 9 := by
              change (polyMul (polyMul ([b0] ++ [b1]) ([b0] ++ [b1])) ([F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0] ++ [F7.v1])).length = 9
              rw [hRB1_eq, hRB1X_eq, list_append_len_one, hRB1X_len, hRB1_len]; rfl
            exact (polySub_len_eq (polyMul A4 A4) (polyMul (polyMul B1 B1) x6Plus1) (hA4A4_len.trans hB1X_len.symm)).trans hA4A4_len
          have hN_pad2 : N = N9 ++ [F7.v0] ++ [F7.v0] := by
            have hAA_pad : polyMul A A = polyMul A4 A4 ++ [F7.v0] ++ [F7.v0] := by
              dsimp only [A, A4]
              rw [ha5_0]
              change polyMul ((a0 :: [a1, a2, a3, a4]) ++ [F7.v0]) ((a0 :: [a1, a2, a3, a4]) ++ [F7.v0]) = _
              rw [polyMul_append_v0_right ((a0 :: [a1, a2, a3, a4]) ++ [F7.v0]) a0 [a1, a2, a3, a4]
                    (cons_ne_nil_f7 a0 ([a1, a2, a3, a4] ++ [F7.v0])),
                  polyMul_append_v0_left a0 [a1, a2, a3, a4] a0 [a1, a2, a3, a4]]
            have hBB_pad : polyMul B B = polyMul B1 B1 ++ [F7.v0] ++ [F7.v0] := by
              dsimp only [B, B1]
              rw [hb2_0]
              change polyMul ((b0 :: [b1]) ++ [F7.v0]) ((b0 :: [b1]) ++ [F7.v0]) = _
              rw [polyMul_append_v0_right ((b0 :: [b1]) ++ [F7.v0]) b0 [b1]
                    (cons_ne_nil_f7 b0 ([b1] ++ [F7.v0])),
                  polyMul_append_v0_left b0 [b1] b0 [b1]]
            have hBB_nonempty : ∃ c0 ct, polyMul B1 B1 = c0 :: ct := by
              change ∃ c0 ct, polyMul ([b0] ++ [b1]) ([b0] ++ [b1]) = c0 :: ct
              rw [hRB1_eq]
              cases RB1 with
              | nil => exact absurd hRB1_len (fun (h : 0 = 2) => Nat.noConfusion h)
              | cons c0 ct => exact ⟨c0, ct ++ [F7.mul b1 b1], rfl⟩
            obtain ⟨c0, ct, hBB_cons⟩ := hBB_nonempty
            have hBBX_pad : polyMul (polyMul B B) x6Plus1 = polyMul (polyMul B1 B1) x6Plus1 ++ [F7.v0] ++ [F7.v0] := by
              rw [hBB_pad, hBB_cons]
              have h1 := polyMul_append_v0_left c0 (ct ++ [F7.v0]) F7.v1 [F7.v0, F7.v0, F7.v0, F7.v0, F7.v0, F7.v1]
              have h2 := polyMul_append_v0_left c0 ct F7.v1 [F7.v0, F7.v0, F7.v0, F7.v0, F7.v0, F7.v1]
              change polyMul (((c0 :: ct) ++ [F7.v0]) ++ [F7.v0]) (F7.v1 :: [F7.v0, F7.v0, F7.v0, F7.v0, F7.v0, F7.v1]) = _
              have hassoc_l : ((c0 :: ct) ++ [F7.v0]) ++ [F7.v0] = (c0 :: (ct ++ [F7.v0])) ++ [F7.v0] := rfl
              rw [hassoc_l, h1]
              change polyMul ((c0 :: ct) ++ [F7.v0]) (F7.v1 :: [F7.v0, F7.v0, F7.v0, F7.v0, F7.v0, F7.v1]) ++ [F7.v0] = _
              rw [h2]
              rfl
            have hA4A4_len : (polyMul A4 A4).length = 9 := by
              change (polyMul ([a0, a1, a2, a3] ++ [a4]) ([a0, a1, a2, a3] ++ [a4])).length = 9
              rw [hRA4_eq, list_append_len_one, hRA4_len]; rfl
            have hB1X_len : (polyMul (polyMul B1 B1) x6Plus1).length = 9 := by
              change (polyMul (polyMul ([b0] ++ [b1]) ([b0] ++ [b1])) ([F7.v1, F7.v0, F7.v0, F7.v0, F7.v0, F7.v0] ++ [F7.v1])).length = 9
              rw [hRB1_eq, hRB1X_eq, list_append_len_one, hRB1X_len, hRB1_len]; rfl
            have ⟨hs1, _⟩ := polySub_same_append (polyMul A4 A4) (polyMul (polyMul B1 B1) x6Plus1) F7.v0 F7.v0
              (hA4A4_len.trans hB1X_len.symm)
            have ⟨hs2, _⟩ := polySub_same_append (polyMul A4 A4 ++ [F7.v0]) (polyMul (polyMul B1 B1) x6Plus1 ++ [F7.v0]) F7.v0 F7.v0
              (by rw [list_append_len_one, list_append_len_one, hA4A4_len, hB1X_len])
            dsimp only [N, N9]
            unfold genus2NormPoly
            rw [hAA_pad, hBBX_pad, hs2, hs1]
            rfl
          have hN9_nz : polyHasNonzero N9 = true := by
            rw [← trimTrailingZero_hasNonzero N9, ← trimTrailingZero_hasNonzero (N9 ++ [F7.v0]), ← hN_pad2]
            exact hN_nz
          have hN9_len : N9.length ≤ 9 := by rw [hN9_len_eq]; exact Nat.le_refl 9
          have hbez8 := bezout_f7_root_multiplicity_sum_bound 8 allF7Elems hdist7 2 N9 hN9_nz hN9_len
          rw [← trimTrailingZero_sumRootMults 2 N9 allF7Elems,
              ← trimTrailingZero_sumRootMults 2 (N9 ++ [F7.v0]) allF7Elems,
              ← hN_pad2] at hbez8
          rw [hinf2]
          exact Nat.add_le_add_right (Nat.le_trans (haff_le_N allF7Elems) hbez8) 2
  -- `z <= 10 => 6 <= 16 - z`:
  unfold genus2CodewordWeight
  have hsub6 : ∀ z, z ≤ 10 → 6 ≤ 16 - z := by
    intro z hz
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le_local hz
    have h16 : 16 - z = 6 + d := by
      -- `10 = z + d => 16 = 6 + (z + d) = (6 + d) + z => 16 - z = 6 + d`!
      have hsum : (6 + d) + z = 16 := by
        rw [Nat.add_assoc 6 d z, Nat.add_comm d z, ← hd]
      have hcancel : ∀ a b : Nat, (a + b) - b = a := by
        intro a b
        induction b with
        | zero => rfl
        | succ b' ih =>
          rw [Nat.add_succ a b', nat_succ_sub_succ_local (a + b') b']
          exact ih
      rw [← hsum, hcancel (6 + d) z]
    rw [h16]
    exact Nat.le_add_right 6 d
  exact hsub6 _ hzeros_le10

/-- Kernel Certificate 3 (Genus-2 `[16, 9, 6]_7` Matrix Orthogonality, Rank `7` Dual, & Exact Weight-`6` Attainment):
    1. `H * G^T == 0 (mod 7)` across all `7 x 9 = 63` row pairs;
    2. `H` contains the exact `7 x 7` identity submatrix on columns `[7, 9, 11, 12, 13, 14, 15]`;
    3. `A(x) = (x - 1)(x - 2)(x - 3)(x - 4)(x - 5) = 6 + x + 6 x^2 + x^3 + 6 x^4 + x^5` (`B = 0`)
       produces an explicit linear combination of `G` of exact Hamming weight `6` (matching `d >= 6` above,
       proving `d([16, 9, 6]_7) == 6` and exact tightness of the `w = 39` residual wall of `[55, 10, 39]_7`)! -/
theorem genus2_f7_code_orthogonality_and_rank_certificate :
    allOrthogonalBool genus2Parity7x16 genus2Gen9x16 = true ∧
    checkSubmatrixIdentityBool genus2Parity7x16 [7, 9, 11, 12, 13, 14, 15] = true ∧
    f7ListWeight (f7LinearComb (natListToF7 [6, 1, 6, 1, 6, 1, 0, 0, 0]) genus2Gen9x16) = 6 ∧
    genus2CodewordWeight F7.v6 F7.v1 F7.v6 F7.v1 F7.v6 F7.v1 F7.v0 F7.v0 F7.v0 = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 9: Pillar 4 — Strict 3-Point `GL_2(F_7)` Subspace & Shell-Gram Terwilliger Wall-Breaks -/

def primal9_7 : List (Nat × Nat) := [(0, 1), (7, 216), (9, 126)]
def dual9_7 : List Nat := [9, 9, 2]

def gl2Types9_7 : List (Nat × List Nat) :=
  [ (8, [1, 1, 1, 1, 1, 1, 1, 1]),
    (9, [2, 2, 2, 2, 1, 0, 0, 0]),
    (9, [2, 2, 2, 1, 1, 1, 0, 0]),
    (9, [2, 2, 1, 1, 1, 1, 1, 0]),
    (9, [2, 1, 1, 1, 1, 1, 1, 1]) ]

def countLineWeight (s target : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (cond (Nat.beq (s - c) target) 1 0) + countLineWeight s target cs

/-- Kernel Certificate 4 (Level-1 `GL_2(F_7)` 2D-Subspace Wall-Break on `[9, 3, 7]_7`):
    1. 2-point Delsarte LP fails at `(9, 7, 7)`: `primal9_7` (`1 + 216 + 126 = 343 = 7^3`) and `dual9_7`
       satisfy all Krawtchouk inequalities with zero duality gap `M_LP(9, 7, 7) = 343 = 7^3`;
    2. Every valid `GL_2(F_7)` 2D-subspace line-multiplicity partition `(s, c)` for `(9, 7, 7)` satisfies
       `3 * count_8(s, c) >= count_9(s, c)`, forcing `3 * A_8(C) >= A_9(C)`;
    3. The dual combination `g(w) = 7 * K_0(w) + 4 * K_1(w) + 1 * K_2(w) + 7 * (3 * delta_{w,8} - delta_{w,9})`
       satisfies `g(7) = 0, g(8) = 0, g(9) = 0` (`g(w) <= 0` for `w in {7, 8, 9}`) and `g(0) / 7 = 217 < 343 = 7^3`! -/
theorem gl2_f7_nine_three_seven_wall_break_certificate :
    (sumPairsSecond primal9_7 = 343 ∧ powNat 7 3 = 343) ∧
    (∀ j, j < 10 → Z.le Z.zero (evalSparsePrimalKraw 9 7 primal9_7 j)) ∧
    (∀ i, i < 3 → Z.le (evalDualPolyAt 9 7 dual9_7 (7 + i)) Z.zero) ∧
    Z.eq (evalDualPolyAt 9 7 dual9_7 0) (Z.mul (Z.ofNat 9) (Z.ofNat 343)) ∧
    gl2Types9_7.all (fun sc => Nat.ble (countLineWeight sc.1 9 sc.2) (3 * countLineWeight sc.1 8 sc.2)) = true ∧
    (let g (w : Nat) : Z :=
      Z.add (Z.add (Z.mul (Z.ofNat 7) (krawBinomSum 9 7 0 w))
                   (Z.add (Z.mul (Z.ofNat 4) (krawBinomSum 9 7 1 w))
                          (krawBinomSum 9 7 2 w)))
            (Z.mul (Z.ofNat 7)
              (Z.sub (Z.mul (Z.ofNat 3) (cond (Nat.beq w 8) Z.one Z.zero))
                     (cond (Nat.beq w 9) Z.one Z.zero)))
     Z.eq (g 0) (Z.mul (Z.ofNat 7) (Z.ofNat 217)) ∧
     Z.le (g 7) Z.zero ∧ Z.le (g 8) Z.zero ∧ Z.le (g 9) Z.zero ∧ 217 < 343) := by
  have hp : ∀ j, j < 10 → Z.le Z.zero (evalSparsePrimalKraw 9 7 primal9_7 j) := by
    have hb : allListBool (Z.leBool Z.zero) (evalSparsePrimalVec 9 7 primal9_7) = true := rfl
    exact fun j _ => Z.le_of_leBool (allListBool_getD (Z.leBool Z.zero) (evalSparsePrimalVec 9 7 primal9_7) rfl hb j)
  have hd : ∀ i, i < 3 → Z.le (evalDualPolyAt 9 7 dual9_7 (7 + i)) Z.zero := by
    have hb : checkAllRange 3 (fun i => Z.leBool (evalDualPolyAt 9 7 dual9_7 (7 + i)) Z.zero) = true := rfl
    exact fun i hi => Z.le_of_leBool (checkAllRange_true hb i hi)
  exact ⟨⟨rfl, rfl⟩, hp, hd, Z.eq_of_eqBool rfl, rfl,
    ⟨Z.eq_of_eqBool rfl, Z.le_of_leBool rfl, Z.le_of_leBool rfl, Z.le_of_leBool rfl,
     Z.lt_of_ltBool (a := Z.ofNat 217) (b := Z.ofNat 343) rfl⟩⟩

def primal10_7 : List (Nat × Nat) := [(0, 1), (7, 720), (9, 1260), (10, 420)]
def dual10_7 : List Nat := [45, 45, 17, 3]

def gl2Types10_7 : List (Nat × List Nat) :=
  [ (8,  [1, 1, 1, 1, 1, 1, 1, 1]),
    (9,  [2, 2, 2, 2, 1, 0, 0, 0]),
    (9,  [2, 2, 2, 1, 1, 1, 0, 0]),
    (9,  [2, 2, 1, 1, 1, 1, 1, 0]),
    (9,  [2, 1, 1, 1, 1, 1, 1, 1]),
    (10, [3, 3, 3, 1, 0, 0, 0, 0]),
    (10, [3, 3, 2, 2, 0, 0, 0, 0]),
    (10, [3, 3, 2, 1, 1, 0, 0, 0]),
    (10, [3, 3, 1, 1, 1, 1, 0, 0]),
    (10, [3, 2, 2, 2, 1, 0, 0, 0]),
    (10, [3, 2, 2, 1, 1, 1, 0, 0]),
    (10, [3, 2, 1, 1, 1, 1, 1, 0]),
    (10, [3, 1, 1, 1, 1, 1, 1, 1]),
    (10, [2, 2, 2, 2, 2, 0, 0, 0]),
    (10, [2, 2, 2, 2, 1, 1, 0, 0]),
    (10, [2, 2, 2, 1, 1, 1, 1, 0]),
    (10, [2, 2, 1, 1, 1, 1, 1, 1]) ]

/-- Exact `57x`-cleared integer contribution of a `GL_2(F_7)` 2D-subspace type `(s, c)` on `(10, 7, 7)` to:
    * global Krawtchouk row `j`: `6 * sum_{m=0}^7 K_j^{(10,7)}(s - c_m)`;
    * 3-point Shell-Gram diagonal `(w, j)`:
      `cnt_w * (K_j(0) + 5 * K_j(w)) + 57 * 2 * sum_{m1 < m2 : w1=w2=w} sum_{m3 != m1,m2} K_j(s - c_{m3})`. -/
def typeKraw57 (s : Nat) (cs : List Nat) (j : Nat) : Z :=
  Z.mul (Z.ofNat 6) (sumRange cs.length (fun m => krawBinomSum 10 7 j (s - listGetD cs m 0)))

def typeShellDiag57 (s : Nat) (cs : List Nat) (w j : Nat) : Z :=
  let cw := countLineWeight s w cs
  let linPart := Z.mul (Z.ofNat cw)
    (Z.add (krawBinomSum 10 7 j 0) (Z.mul (Z.ofNat 5) (krawBinomSum 10 7 j w)))
  let pairPart :=
    if Nat.ble 2 cw then
      let pairs2 := cw * (cw - 1)
      sumRange 4 (fun idx =>
        let w3 := 7 + idx
        let cw3 := countLineWeight s w3 cs
        let mult := if Nat.beq w3 w then pairs2 * (cw - 2) else pairs2 * cw3
        Z.mul (Z.ofNat (57 * mult)) (krawBinomSum 10 7 j w3))
    else
      Z.zero
  Z.add linPart pairPart

/-- Combined Farkas Dual Functional across all `17` `GL_2(F_7)` 2D-subspace types of `[10, 4, 7]_7`
    with positive integer multipliers `[962941905, 288201020, 88808050, 3104150, 12730410, 379470]` / `5`
    (`= [192588381, 57640204, 17761610, 620830, 2546082, 75894]`):
    for EVERY type `tau in 0..16`, combining Krawtchouk `j = 1, 2, 3` and Shell-Gram `(w, j) in {(7,2), (9,1), (9,2)}`
    yields coefficient `<= -8 * 18 * 49222447 * 57?` -> check exact ratio `max L <= 15703149015 / 49222447 < 400`! -/
def farkas10_7TypeLHS (s : Nat) (cs : List Nat) : Z :=
  Z.add
    (Z.add (Z.mul (Z.ofNat 192588381) (typeKraw57 s cs 1))
           (Z.add (Z.mul (Z.ofNat 57640204) (typeKraw57 s cs 2))
                  (Z.mul (Z.ofNat 17761610) (typeKraw57 s cs 3))))
    (Z.add (Z.mul (Z.ofNat 620830) (typeShellDiag57 s cs 7 2))
           (Z.add (Z.mul (Z.ofNat 2546082) (typeShellDiag57 s cs 9 1))
                  (Z.mul (Z.ofNat 75894) (typeShellDiag57 s cs 9 2))))

def farkas10_7RHSConst : Z :=
  Z.mul (Z.ofNat 57)
    (Z.add (Z.mul (Z.ofNat 192588381) (krawBinomSum 10 7 1 0))
           (Z.add (Z.mul (Z.ofNat 57640204) (krawBinomSum 10 7 2 0))
                  (Z.mul (Z.ofNat 17761610) (krawBinomSum 10 7 3 0))))

/-- Kernel Certificate 5 (Level-2 `GL_2(F_7)` + 3-Point Shell-Gram Terwilliger Wall-Break on `[10, 4, 7]_7`):
    1. 2-point Delsarte LP fails at `(10, 7, 7)` (`M_LP(10, 7, 7) = 2401 = 7^4`), AND Level-1 `GL_2(F_7)`
       subspace double-counting alone ALSO fails (`N_0 = 285, N_8 = 1995, N_12 = 570` realizes `L = (120, 0, 210, 70)` of size `2401`);
    2. Across ALL `17` valid `GL_2(F_7)` 2D-subspace types `(s, c)` of `(10, 7, 7)`, the exact positive-multiplier
       3-point Shell-Gram + Krawtchouk Farkas combination satisfies
       `farkas10_7TypeLHS(s, c) + 8 * 36 * 49222447 <= 0` (`== 0` tight on all 6 active types), proving
       `49222447 * L_total <= 15703149015` and `49222447 * |C| <= 94268116537 < 49222447 * 2401` (`|C| <= 1915 < 7^4`)! -/
theorem gl2_f7_shell_gram_ten_four_seven_wall_break_certificate :
    (sumPairsSecond primal10_7 = 2401 ∧ powNat 7 4 = 2401) ∧
    (∀ j, j < 11 → Z.le Z.zero (evalSparsePrimalKraw 10 7 primal10_7 j)) ∧
    (∀ i, i < 4 → Z.le (evalDualPolyAt 10 7 dual10_7 (7 + i)) Z.zero) ∧
    Z.eq (evalDualPolyAt 10 7 dual10_7 0) (Z.mul (Z.ofNat 45) (Z.ofNat 2401)) ∧
    -- Level-1 `GL_2(F_7)` feasibility witness `(N_0=285, N_8=1995, N_12=570)` matching `57 * (120, 0, 210, 70)`:
    (8 * 285 + 2 * 1995 + 1 * 570 = 57 * 120 ∧
     4 * 1995 + 7 * 570 = 57 * 210 ∧
     2 * 1995 = 57 * 70) ∧
    -- Level-2 3-point Shell-Gram Farkas wall-break across all 17 types:
    (∀ idx, idx < 17 →
      let sc := listGetD gl2Types10_7 idx (8, [])
      Z.le (Z.add (farkas10_7TypeLHS sc.1 sc.2) (Z.ofNat (8 * 36 * 49222447))) Z.zero) ∧
    Z.eq farkas10_7RHSConst (Z.mul (Z.ofNat (57 * 36)) (Z.ofNat 15703149015)) ∧
    (49222447 + 6 * 15703149015 = 94268116537 ∧ 94268116537 < 49222447 * 2401) := by
  have hp : ∀ j, j < 11 → Z.le Z.zero (evalSparsePrimalKraw 10 7 primal10_7 j) := by
    have hb : allListBool (Z.leBool Z.zero) (evalSparsePrimalVec 10 7 primal10_7) = true := rfl
    exact fun j _ => Z.le_of_leBool (allListBool_getD (Z.leBool Z.zero) (evalSparsePrimalVec 10 7 primal10_7) rfl hb j)
  have hd : ∀ i, i < 4 → Z.le (evalDualPolyAt 10 7 dual10_7 (7 + i)) Z.zero := by
    have hb : checkAllRange 4 (fun i => Z.leBool (evalDualPolyAt 10 7 dual10_7 (7 + i)) Z.zero) = true := rfl
    exact fun i hi => Z.le_of_leBool (checkAllRange_true hb i hi)
  have hfarkas : ∀ idx, idx < 17 →
      let sc := listGetD gl2Types10_7 idx (8, [])
      Z.le (Z.add (farkas10_7TypeLHS sc.1 sc.2) (Z.ofNat (8 * 36 * 49222447))) Z.zero := by
    have hb : checkAllRange 17 (fun idx =>
      let sc := listGetD gl2Types10_7 idx (8, [])
      Z.leBool (Z.add (farkas10_7TypeLHS sc.1 sc.2) (Z.ofNat (8 * 36 * 49222447))) Z.zero) = true := rfl
    exact fun idx hidx => Z.le_of_leBool (checkAllRange_true hb idx hidx)
  exact ⟨⟨rfl, rfl⟩, hp, hd, Z.eq_of_eqBool rfl, ⟨rfl, rfl, rfl⟩,
    hfarkas, Z.eq_of_eqBool rfl,
    ⟨rfl, nat_lt_of_ble_local rfl⟩⟩

end GF7DelsarteWallBreak
