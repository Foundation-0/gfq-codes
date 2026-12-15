/-!
# QEDistFarkasCertificates — exact Farkas / branch-and-bound distance certificates over `F_q`

Pure `Init` (no Mathlib), Lean `v4.36.0`.  Every theorem is axiom-free (`#print axioms` = none):
no `propext`, no `Classical.choice`, no `Quot.sound`, no `sorry`, no `native_decide`.

Core `Nat` lemmas about `%`, `Nat.mul_assoc` and `Nat.add_mul` depend on `propext` in this
toolchain, so residues are taken with the structural counter `rem q` (characterised below by
`rem q (q * k + r) = r` for `r < q`) and the two ring identities are re-proved by induction.

* §3 Theorem A — a satisfied check `h · e ≡ 0` with `h_d ≢ 0` forbids `supp e ∩ N(h) = {d}`;
  hence `[e_d ≠ 0] ≤ Σ_{a ∈ N(h), a ≠ d} [e_a ≠ 0]`, for every modulus without zero divisors.
* §4 a sound Farkas checker over `Nat` rows `N·x + b ≤ P·x + c` with scaled integer multipliers.
* §4 also an algebraic leaf: `L_l ≡ Σ lam_r R_r` off the coordinates forced to vanish, sound
  for every modulus.
* §5 branch-and-bound trees whose leaves are Farkas or algebraic certificates; soundness gives
  `d ≤ wt e` for every `e` with `H e ≡ 0` and `L e ≢ 0`.
* §6 Theorem C — the binary parity cut `x₁ + x₂ + x₃ ≤ 2` fails for `q = 3, 5, 7`.
-/

namespace QEDistFarkasCertificates

/-! ## 1. Dense vectors over `Nat` -/

def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: u, b :: v => a * b + dot u v

def addv : List Nat → List Nat → List Nat
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: addv u v

def scalev (m : Nat) : List Nat → List Nat
  | [] => []
  | a :: u => (m * a) :: scalev m u

def getE : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: u, k + 1 => getE u k

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: R, k + 1 => getRow R k

def zeroAt : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: u, 0 => 0 :: u
  | a :: u, k + 1 => a :: zeroAt u k

def unit : Nat → List Nat
  | 0 => [1]
  | k + 1 => 0 :: unit k

def repl (v : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => v :: repl v k

def lsum : List Nat → Nat
  | [] => 0
  | a :: u => a + lsum u

/-- Structural residue: counts `v` up modulo `q`. -/
def rem (q : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => if rem q v + 1 = q then 0 else rem q v + 1

/-- Indicator of a nonzero residue. -/
def ind (q v : Nat) : Nat := if rem q v = 0 then 0 else 1

def mask (q : Nat) : List Nat → List Nat
  | [] => []
  | a :: u => ind q a :: mask q u

/-- Hamming weight of `e ∈ F_q^n`. -/
def wt (q : Nat) (e : List Nat) : Nat := lsum (mask q e)

/-! ## 2. Axiom-free arithmetic -/

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem add_add_add_comm' (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem le_of_add_le_add_left' {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

theorem lt_of_mul_succ_le {D a s : Nat} (h : D * a + 1 ≤ D * s) : a < s := by
  cases Nat.lt_or_ge a s with
  | inl h1 => exact h1
  | inr h2 => exact absurd (Nat.le_trans h (Nat.mul_le_mul_left D h2)) (Nat.not_succ_le_self _)

theorem eq_zero_of_add_eq_zero_l {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a => rw [Nat.succ_add] at h; exact Nat.noConfusion h

theorem eq_zero_of_add_eq_zero_r {a b : Nat} (h : a + b = 0) : b = 0 := by
  rw [Nat.add_comm] at h; exact eq_zero_of_add_eq_zero_l h

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-! ### Residues -/

theorem rem_congr_add (q a c b : Nat) (h : rem q a = rem q c) : rem q (a + b) = rem q (c + b) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    show (if rem q (a + b) + 1 = q then 0 else rem q (a + b) + 1)
       = (if rem q (c + b) + 1 = q then 0 else rem q (c + b) + 1)
    rw [ih]

theorem rem_add_of_right (q a b : Nat) (hb : rem q b = 0) : rem q (a + b) = rem q a := by
  rw [Nat.add_comm, rem_congr_add q b 0 a hb, Nat.zero_add]

theorem rem_add_zero (q a b : Nat) (ha : rem q a = 0) (hb : rem q b = 0) : rem q (a + b) = 0 := by
  rw [rem_add_of_right q a b hb]; exact ha

theorem rem_mul_zero_right (q a b : Nat) (hb : rem q b = 0) : rem q (a * b) = 0 := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih => rw [Nat.succ_mul]; exact rem_add_zero q _ _ ih hb

theorem rem_mul_zero_left (q a b : Nat) (ha : rem q a = 0) : rem q (a * b) = 0 := by
  rw [Nat.mul_comm]; exact rem_mul_zero_right q b a ha

theorem rem_congr_mul (q a c b : Nat) (h : rem q a = rem q c) : rem q (a * b) = rem q (c * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, Nat.mul_succ, rem_congr_add q _ _ a ih, Nat.add_comm (c * b) a,
        Nat.add_comm (c * b) c, rem_congr_add q a c (c * b) h]

theorem rem_lt (q v : Nat) (hq : 0 < q) : rem q v < q := by
  induction v with
  | zero => exact hq
  | succ v ih =>
    show (if rem q v + 1 = q then 0 else rem q v + 1) < q
    cases Nat.decEq (rem q v + 1) q with
    | isTrue h => rw [ite_eq_left h]; exact hq
    | isFalse h =>
      rw [ite_eq_right h]
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ih) with
      | inl h' => exact absurd h' h
      | inr h' => exact h'

theorem rem_small (q r : Nat) (hr : r < q) : rem q r = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 := ih (Nat.lt_trans (Nat.lt_succ_self r) hr)
    show (if rem q r + 1 = q then 0 else rem q r + 1) = r + 1
    rw [h1, ite_eq_right (Nat.ne_of_lt hr)]

theorem rem_self (q : Nat) (hq : 0 < q) : rem q q = 0 := by
  cases q with
  | zero => exact absurd hq (Nat.lt_irrefl 0)
  | succ p =>
    show (if rem (p + 1) p + 1 = p + 1 then 0 else rem (p + 1) p + 1) = 0
    rw [rem_small (p + 1) p (Nat.lt_succ_self p), ite_eq_left rfl]

/-- `rem q` is the residue: `rem q (q * k + r) = r` whenever `r < q`. -/
theorem rem_spec (q k r : Nat) (hq : 0 < q) (hr : r < q) : rem q (q * k + r) = r := by
  rw [Nat.add_comm, rem_add_of_right q r _ (rem_mul_zero_left q q k (rem_self q hq))]
  exact rem_small q r hr

/-! ### Indicators and dot products -/

theorem ind_le_one (q v : Nat) : ind q v ≤ 1 := by
  unfold ind
  cases Nat.decEq (rem q v) 0 with
  | isTrue h => rw [ite_eq_left h]; exact Nat.zero_le 1
  | isFalse h => rw [ite_eq_right h]; exact Nat.le_refl 1

theorem ind_zero_of (q v : Nat) (h : rem q v = 0) : ind q v = 0 := by
  unfold ind; rw [ite_eq_left h]

theorem ind_one_of (q v : Nat) (h : ¬ rem q v = 0) : ind q v = 1 := by
  unfold ind; rw [ite_eq_right h]

theorem rem_zero_of_ind (q v : Nat) (h : ind q v = 0) : rem q v = 0 := by
  cases Nat.decEq (rem q v) 0 with
  | isTrue h' => exact h'
  | isFalse h' => rw [ind_one_of q v h'] at h; exact Nat.noConfusion h

theorem ind_cases (q v : Nat) : ind q v = 0 ∨ ind q v = 1 := by
  cases Nat.decEq (rem q v) 0 with
  | isTrue h => exact Or.inl (ind_zero_of q v h)
  | isFalse h => exact Or.inr (ind_one_of q v h)

theorem dot_nil_right (u : List Nat) : dot u [] = 0 := by cases u <;> rfl

theorem dot_addv (u v e : List Nat) : dot (addv u v) e = dot u e + dot v e := by
  induction u generalizing v e with
  | nil => show dot v e = 0 + dot v e; rw [Nat.zero_add]
  | cons a u ih =>
    cases v with
    | nil => show dot (a :: u) e = dot (a :: u) e + 0; rfl
    | cons b v =>
      cases e with
      | nil => rfl
      | cons c e =>
        show (a + b) * c + dot (addv u v) e = (a * c + dot u e) + (b * c + dot v e)
        rw [ih, add_mul', add_add_add_comm']

theorem dot_scalev (m : Nat) (u e : List Nat) : dot (scalev m u) e = m * dot u e := by
  induction u generalizing e with
  | nil => show 0 = m * 0; rw [Nat.mul_zero]
  | cons a u ih =>
    cases e with
    | nil => show 0 = m * 0; rw [Nat.mul_zero]
    | cons c e =>
      show m * a * c + dot (scalev m u) e = m * (a * c + dot u e)
      rw [ih, Nat.mul_add, mul_assoc']

theorem dot_repl (D n : Nat) (x : List Nat) : dot (repl D n) x = D * dot (repl 1 n) x := by
  induction n generalizing x with
  | zero => show 0 = D * 0; rw [Nat.mul_zero]
  | succ n ih =>
    cases x with
    | nil => show 0 = D * 0; rw [Nat.mul_zero]
    | cons a x =>
      show D * a + dot (repl D n) x = D * (1 * a + dot (repl 1 n) x)
      rw [ih, Nat.one_mul, Nat.mul_add]

theorem dot_repl_one_le (n : Nat) (x : List Nat) : dot (repl 1 n) x ≤ lsum x := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases x with
    | nil => exact Nat.zero_le _
    | cons a x =>
      show 1 * a + dot (repl 1 n) x ≤ a + lsum x
      rw [Nat.one_mul]; exact Nat.add_le_add_left (ih x) a

theorem dot_mod_zero_of_mask (q : Nat) (w e : List Nat)
    (h : dot (mask q w) (mask q e) = 0) : rem q (dot w e) = 0 := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    cases e with
    | nil => rfl
    | cons c e =>
      have h' : ind q a * ind q c + dot (mask q w) (mask q e) = 0 := h
      have h1 := eq_zero_of_add_eq_zero_l h'
      show rem q (a * c + dot w e) = 0
      apply rem_add_zero q _ _ _ (ih e (eq_zero_of_add_eq_zero_r h'))
      cases ind_cases q a with
      | inl ha => exact rem_mul_zero_left q a c (rem_zero_of_ind q a ha)
      | inr ha =>
        rw [ha, Nat.one_mul] at h1
        exact rem_mul_zero_right q a c (rem_zero_of_ind q c h1)

/-- An unsatisfied check meets the support: `w · e ≢ 0 ⇒ Σ_{j ∈ supp w} [e_j ≠ 0] ≥ 1`. -/
theorem one_le_of_unsat (q : Nat) (w e : List Nat) (h : ¬ rem q (dot w e) = 0) :
    1 ≤ dot (mask q w) (mask q e) := by
  cases hd : dot (mask q w) (mask q e) with
  | zero => exact absurd (dot_mod_zero_of_mask q w e hd) h
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem dot_split (h e : List Nat) (d : Nat) :
    dot h e = getE h d * getE e d + dot (zeroAt h d) e := by
  induction h generalizing e d with
  | nil => show 0 = 0 * getE e d + 0; rw [Nat.zero_mul]
  | cons a h ih =>
    cases e with
    | nil => show 0 = getE (a :: h) d * 0 + dot (zeroAt (a :: h) d) []; rw [dot_nil_right]; rfl
    | cons c e =>
      cases d with
      | zero =>
        show a * c + dot h e = a * c + (0 * c + dot h e)
        rw [Nat.zero_mul, Nat.zero_add]
      | succ d =>
        show a * c + dot h e = getE h d * getE e d + (a * c + dot (zeroAt h d) e)
        rw [ih e d, Nat.add_left_comm]

theorem getE_mask (q : Nat) (e : List Nat) (d : Nat) : getE (mask q e) d = ind q (getE e d) := by
  induction e generalizing d with
  | nil => cases d <;> exact (ind_zero_of q 0 rfl).symm
  | cons a e ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d

theorem dot_unit (d : Nat) (x : List Nat) : dot (unit d) x = getE x d := by
  induction d generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons a x => show 1 * a + 0 = a; rw [Nat.one_mul]; rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a x => show 0 * a + dot (unit d) x = getE x d; rw [Nat.zero_mul, Nat.zero_add, ih]

/-! ## 3. Theorem A: field-independent satisfied-check coupling -/

/-- `q` has no zero divisors among residues (true for every prime `q`). -/
def NoZeroDiv (q : Nat) : Prop := ∀ a b : Nat, rem q (a * b) = 0 → rem q a = 0 ∨ rem q b = 0

theorem no_singleton_scalar (q h e R : Nat) (hq : NoZeroDiv q)
    (hs : rem q (h * e + R) = 0) (hR : rem q R = 0) (hh : ¬ rem q h = 0) : rem q e = 0 := by
  rw [rem_add_of_right q _ _ hR] at hs
  cases hq h e hs with
  | inl h1 => exact absurd h1 hh
  | inr h2 => exact h2

/-- **Theorem A (coupling inequality).** For every satisfied check `h · e ≡ 0` and every `d` with
`h_d ≢ 0`, `[e_d ≠ 0] ≤ Σ_{a ∈ N(h), a ≠ d} [e_a ≠ 0]`; in particular `supp e ∩ N(h) ≠ {d}`. -/
theorem coupling (q : Nat) (hq : NoZeroDiv q) (h e : List Nat) (d : Nat)
    (hs : rem q (dot h e) = 0) (hd : ¬ rem q (getE h d) = 0) :
    ind q (getE e d) ≤ dot (mask q (zeroAt h d)) (mask q e) := by
  cases hS : dot (mask q (zeroAt h d)) (mask q e) with
  | succ k => exact Nat.le_trans (ind_le_one q _) (Nat.succ_le_succ (Nat.zero_le k))
  | zero =>
    have hR := dot_mod_zero_of_mask q _ e hS
    rw [dot_split h e d] at hs
    rw [ind_zero_of q _ (no_singleton_scalar q _ _ _ hq hs hR hd)]
    exact Nat.le_refl 0

theorem noZeroDiv_of_table (q : Nat) (hq : 0 < q)
    (t : ∀ i, i < q → ∀ j, j < q → rem q (i * j) = 0 → i = 0 ∨ j = 0) : NoZeroDiv q := by
  intro a b hab
  rw [rem_congr_mul q a (rem q a) b (rem_small q _ (rem_lt q a hq)).symm, Nat.mul_comm,
      rem_congr_mul q b (rem q b) _ (rem_small q _ (rem_lt q b hq)).symm, Nat.mul_comm] at hab
  exact t _ (rem_lt q a hq) _ (rem_lt q b hq) hab

theorem noZeroDiv_2 : NoZeroDiv 2 := noZeroDiv_of_table 2 (by decide) (by decide)
theorem noZeroDiv_3 : NoZeroDiv 3 := noZeroDiv_of_table 3 (by decide) (by decide)
theorem noZeroDiv_5 : NoZeroDiv 5 := noZeroDiv_of_table 5 (by decide) (by decide)
theorem noZeroDiv_7 : NoZeroDiv 7 := noZeroDiv_of_table 7 (by decide) (by decide)

/-- Over `Z/4` the coupling hypothesis fails: `2 · 2 ≡ 0`, so the field assumption is needed. -/
theorem not_noZeroDiv_4 : ¬ NoZeroDiv 4 := by
  intro h
  cases h 2 2 rfl with
  | inl h1 => exact Nat.noConfusion h1
  | inr h1 => exact Nat.noConfusion h1

/-! ## 4. Farkas certificates over `Nat` rows -/

/-- Row specifications of the support relaxation (see README). -/
inductive Spec where
  | s (r d : Nat)        -- satisfied check `r`, coordinate `d`:  `x_d ≤ Σ_{a ≠ d} x_a`
  | c (mu : List Nat)    -- unsatisfied coset row `L_l + Σ mu_r R_r`:  `Σ_{supp} x ≥ 1`
  | u (j : Nat)          -- `x_j ≤ 1`
  | f1 (j : Nat)         -- branch fixing `x_j = 1`
  | f0 (j : Nat)         -- branch fixing `x_j = 0`
  deriving Repr

inductive Tree where
  | br (j : Nat) (t1 t0 : Tree)
  | leaf (D : Nat) (ys : List (Spec × Nat))
  | alg (lam : List Nat)
  deriving Repr

def comb (w : List Nat) : List (List Nat) → List Nat → List Nat
  | [], _ => w
  | _ :: _, [] => w
  | r :: R, m :: mu => comb (addv w (scalev m r)) R mu

def memb (j : Nat) : List Nat → Bool
  | [] => false
  | k :: t => Nat.beq j k || memb j t

/-- Context of one subtree: modulus `q`, length `n`, target `d = d' + 1`, satisfied rows `R`,
unsatisfied row `Ll`. -/
structure Ctx where
  q : Nat
  n : Nat
  d' : Nat
  R : List (List Nat)
  Ll : List Nat

def Ctx.P (C : Ctx) : Spec → List Nat
  | .s r d => mask C.q (zeroAt (getRow C.R r) d)
  | .c mu => mask C.q (comb C.Ll C.R mu)
  | .u _ => []
  | .f1 j => unit j
  | .f0 _ => []

def Ctx.N (_ : Ctx) : Spec → List Nat
  | .s _ d => unit d
  | .c _ => []
  | .u j => unit j
  | .f1 _ => []
  | .f0 j => unit j

def cst : Spec → Nat
  | .s _ _ => 0
  | .c _ => 0
  | .u _ => 1
  | .f1 _ => 0
  | .f0 _ => 0

def rhs : Spec → Nat
  | .s _ _ => 0
  | .c _ => 1
  | .u _ => 0
  | .f1 _ => 1
  | .f0 _ => 0

def Ctx.valid (C : Ctx) (F1 F0 : List Nat) : Spec → Bool
  | .s r d => !(Nat.beq (rem C.q (getE (getRow C.R r) d)) 0)
  | .c _ => true
  | .u _ => true
  | .f1 j => memb j F1
  | .f0 j => memb j F0

def Ctx.aggP (C : Ctx) : List (Spec × Nat) → List Nat
  | [] => []
  | (s, y) :: t => addv (scalev y (C.P s)) (C.aggP t)

def Ctx.aggN (C : Ctx) : List (Spec × Nat) → List Nat
  | [] => []
  | (s, y) :: t => addv (scalev y (C.N s)) (C.aggN t)

def aggC : List (Spec × Nat) → Nat
  | [] => 0
  | (s, y) :: t => y * cst s + aggC t

def aggB : List (Spec × Nat) → Nat
  | [] => 0
  | (s, y) :: t => y * rhs s + aggB t

def Ctx.allValid (C : Ctx) (F1 F0 : List Nat) : List (Spec × Nat) → Bool
  | [] => true
  | (s, _) :: t => C.valid F1 F0 s && C.allValid F1 F0 t

def dominated : List Nat → List Nat → Bool
  | [], _ => true
  | a :: u, [] => Nat.beq a 0 && dominated u []
  | a :: u, b :: w => Nat.ble a b && dominated u w

/-- Farkas leaf check: `Σ y_r (P_r − N_r) ≤ D·1` columnwise and `Σ y_r (b_r − c_r) > D·d'`. -/
def Ctx.checkLeaf (C : Ctx) (F1 F0 : List Nat) (D : Nat) (ys : List (Spec × Nat)) : Bool :=
  C.allValid F1 F0 ys && dominated (C.aggP ys) (addv (repl D C.n) (C.aggN ys)) &&
    Nat.ble (aggC ys + D * C.d' + 1) (aggB ys)

/-! ### Algebraic leaves

At a node `(F1, F0)` an algebraic leaf supplies `lam` with `L_l ≡ Σ_r lam_r R_r` at every
coordinate `j` where `e_j` is not already forced to vanish.  A coordinate is forced to vanish if
`j ∈ F0`, or if `F1` is duplicate-free with `|F1| = d'` and `j ∉ F1` (then `wt e ≤ d'` leaves no
room for another nonzero entry).  The leaf then gives `L_l · e ≡ Σ lam_r (R_r · e) ≡ 0`,
contradicting `L_l · e ≢ 0`; no assumption on `q` is used. -/

def len : List Nat → Nat
  | [] => 0
  | _ :: t => len t + 1

def nodupb : List Nat → Bool
  | [] => true
  | k :: t => !(memb k t) && nodupb t

/-- Sum of the entries of `x` at the positions listed in `F`. -/
def sumAt (x : List Nat) : List Nat → Nat
  | [] => 0
  | k :: t => getE x k + sumAt x t

/-- `P k = true` certifies that `e_k ≡ 0` on every branch reaching this leaf with `wt e ≤ d'`. -/
def Ctx.forced (C : Ctx) (F1 F0 : List Nat) (k : Nat) : Bool :=
  memb k F0 || (nodupb F1 && Nat.beq (len F1) C.d' && !(memb k F1))

/-- `v ≡ 0` mod `q` except at positions with `P k = true`. -/
def zeroB (q : Nat) (P : Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | k, b :: v => (Nat.beq (rem q b) 0 || P k) && zeroB q P (k + 1) v

/-- Coordinatewise agreement of `u` and `v` mod `q`, except at positions with `P k = true`. -/
def agreeB (q : Nat) (P : Nat → Bool) : Nat → List Nat → List Nat → Bool
  | k, [], v => zeroB q P k v
  | k, a :: u, [] => zeroB q P k (a :: u)
  | k, a :: u, b :: v => (Nat.beq (rem q a) (rem q b) || P k) && agreeB q P (k + 1) u v

def Ctx.checkAlg (C : Ctx) (F1 F0 lam : List Nat) : Bool :=
  agreeB C.q (C.forced F1 F0) 0 C.Ll (comb [] C.R lam)

def Ctx.checkTree (C : Ctx) (F1 F0 : List Nat) : Tree → Bool
  | .br j t1 t0 => C.checkTree (j :: F1) F0 t1 && C.checkTree F1 (j :: F0) t0
  | .leaf D ys => C.checkLeaf F1 F0 D ys
  | .alg lam => C.checkAlg F1 F0 lam

/-! ### Semantics -/

def AllZ (q : Nat) (e : List Nat) : List (List Nat) → Prop
  | [] => True
  | h :: H => rem q (dot h e) = 0 ∧ AllZ q e H

def SomeNZ (q : Nat) (e : List Nat) : List (List Nat) → Prop
  | [] => False
  | h :: H => ¬ rem q (dot h e) = 0 ∨ SomeNZ q e H

def AllOne (q : Nat) (e : List Nat) (F : List Nat) : Prop :=
  ∀ j, memb j F = true → ind q (getE e j) = 1

def AllZero (q : Nat) (e : List Nat) (F : List Nat) : Prop :=
  ∀ j, memb j F = true → ind q (getE e j) = 0

/-- Hypotheses of a subtree: `R e ≡ 0`, `Ll e ≢ 0`, and `q` has no zero divisors. -/
structure Ctx.Good (C : Ctx) (e : List Nat) : Prop where
  nzd : NoZeroDiv C.q
  sat : AllZ C.q e C.R
  unsat : ¬ rem C.q (dot C.Ll e) = 0

theorem allZ_getRow (q : Nat) (e : List Nat) (R : List (List Nat)) (r : Nat) (h : AllZ q e R) :
    rem q (dot (getRow R r) e) = 0 := by
  induction R generalizing r with
  | nil => rfl
  | cons h0 R ih =>
    cases r with
    | zero => exact h.1
    | succ r => exact ih r h.2

theorem rem_comb (q : Nat) (e : List Nat) (R : List (List Nat)) (w mu : List Nat) (h : AllZ q e R) :
    rem q (dot (comb w R mu) e) = rem q (dot w e) := by
  induction R generalizing w mu with
  | nil => cases mu <;> rfl
  | cons r R ih =>
    cases mu with
    | nil => rfl
    | cons m mu =>
      show rem q (dot (comb (addv w (scalev m r)) R mu) e) = rem q (dot w e)
      rw [ih _ _ h.2, dot_addv, dot_scalev]
      exact rem_add_of_right q _ _ (rem_mul_zero_right q m _ h.1)

theorem memb_cons (j k : Nat) (t : List Nat) (h : memb j (k :: t) = true) :
    j = k ∨ memb j t = true := by
  have h' : (Nat.beq j k || memb j t) = true := h
  cases hb : Nat.beq j k with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true hb)
  | false => rw [hb] at h'; exact Or.inr h'

theorem allOne_cons (q : Nat) (e F : List Nat) (j : Nat) (h1 : ind q (getE e j) = 1)
    (h : AllOne q e F) : AllOne q e (j :: F) := by
  intro k hk
  cases memb_cons k j F hk with
  | inl h' => rw [h']; exact h1
  | inr h' => exact h k h'

theorem allZero_cons (q : Nat) (e F : List Nat) (j : Nat) (h1 : ind q (getE e j) = 0)
    (h : AllZero q e F) : AllZero q e (j :: F) := by
  intro k hk
  cases memb_cons k j F hk with
  | inl h' => rw [h']; exact h1
  | inr h' => exact h k h'

/-- Every valid row holds at `x = [e ≠ 0]`. -/
theorem row_holds (C : Ctx) (e : List Nat) (F1 F0 : List Nat) (s : Spec) (hG : C.Good e)
    (h1 : AllOne C.q e F1) (h0 : AllZero C.q e F0) (hv : C.valid F1 F0 s = true) :
    dot (C.N s) (mask C.q e) + rhs s ≤ dot (C.P s) (mask C.q e) + cst s := by
  cases s with
  | s r d =>
    show dot (unit d) (mask C.q e) + 0 ≤ dot (mask C.q (zeroAt (getRow C.R r) d)) (mask C.q e) + 0
    rw [dot_unit, getE_mask]
    have hv' : (!(Nat.beq (rem C.q (getE (getRow C.R r) d)) 0)) = true := hv
    cases hb : Nat.beq (rem C.q (getE (getRow C.R r) d)) 0 with
    | true => rw [hb] at hv'; exact Bool.noConfusion hv'
    | false =>
      exact coupling C.q hG.nzd _ e d (allZ_getRow C.q e C.R r hG.sat) (Nat.ne_of_beq_eq_false hb)
  | c mu =>
    show 0 + 1 ≤ dot (mask C.q (comb C.Ll C.R mu)) (mask C.q e) + 0
    rw [Nat.zero_add]
    apply one_le_of_unsat
    rw [rem_comb C.q e C.R C.Ll mu hG.sat]
    exact hG.unsat
  | u j =>
    show dot (unit j) (mask C.q e) + 0 ≤ 0 + 1
    rw [dot_unit, getE_mask]; exact ind_le_one _ _
  | f1 j =>
    show 0 + 1 ≤ dot (unit j) (mask C.q e) + 0
    rw [dot_unit, getE_mask, h1 j hv]; exact Nat.le_refl _
  | f0 j =>
    show dot (unit j) (mask C.q e) + 0 ≤ 0 + 0
    rw [dot_unit, getE_mask, h0 j hv]; exact Nat.le_refl _

theorem agg_holds (C : Ctx) (e : List Nat) (F1 F0 : List Nat) (hG : C.Good e)
    (h1 : AllOne C.q e F1) (h0 : AllZero C.q e F0) (ys : List (Spec × Nat))
    (hv : C.allValid F1 F0 ys = true) :
    dot (C.aggN ys) (mask C.q e) + aggB ys ≤ dot (C.aggP ys) (mask C.q e) + aggC ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons p t ih =>
    cases p with
    | mk s y =>
      have hv1 := and_left hv
      have hv2 := and_right hv
      show dot (addv (scalev y (C.N s)) (C.aggN t)) (mask C.q e) + (y * rhs s + aggB t)
         ≤ dot (addv (scalev y (C.P s)) (C.aggP t)) (mask C.q e) + (y * cst s + aggC t)
      rw [dot_addv, dot_addv, dot_scalev, dot_scalev, add_add_add_comm', add_add_add_comm' _ _ (y * cst s),
          ← Nat.mul_add, ← Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left y (row_holds C e F1 F0 s hG h1 h0 hv1)) (ih hv2)

theorem dominated_le (u w x : List Nat) (h : dominated u w = true) : dot u x ≤ dot w x := by
  induction u generalizing w x with
  | nil => exact Nat.zero_le _
  | cons a u ih =>
    cases x with
    | nil => rw [dot_nil_right]; exact Nat.zero_le _
    | cons c x =>
      cases w with
      | nil =>
        have ha := Nat.eq_of_beq_eq_true (and_left h)
        have hu := ih [] x (and_right h)
        show a * c + dot u x ≤ 0
        rw [ha, Nat.zero_mul, Nat.zero_add]; exact hu
      | cons b w =>
        have ha := Nat.le_of_ble_eq_true (and_left h)
        show a * c + dot u x ≤ b * c + dot w x
        exact Nat.add_le_add (Nat.mul_le_mul_right c ha) (ih w x (and_right h))

/-- **Farkas soundness.** A checked leaf forces `d' + 1 ≤ wt e`. -/
theorem checkLeaf_sound (C : Ctx) (e : List Nat) (F1 F0 : List Nat) (D : Nat)
    (ys : List (Spec × Nat)) (hc : C.checkLeaf F1 F0 D ys = true) (hG : C.Good e)
    (h1 : AllOne C.q e F1) (h0 : AllZero C.q e F0) : C.d' + 1 ≤ wt C.q e := by
  have hA := and_left hc
  have hv := and_left hA
  have hdom := and_right hA
  have hobj := Nat.le_of_ble_eq_true (and_right hc)
  have hag := agg_holds C e F1 F0 hG h1 h0 ys hv
  have hd := dominated_le _ _ (mask C.q e) hdom
  rw [dot_addv, dot_repl] at hd
  -- N + B ≤ P + C ≤ (D S + N) + C
  have h2 : dot (C.aggN ys) (mask C.q e) + aggB ys ≤
      dot (C.aggN ys) (mask C.q e) + (D * dot (repl 1 C.n) (mask C.q e) + aggC ys) := by
    have := Nat.le_trans hag (Nat.add_le_add_right hd (aggC ys))
    rw [Nat.add_comm (D * _) _, Nat.add_assoc] at this
    exact this
  have h3 := le_of_add_le_add_left' h2
  have h4 : aggC ys + (D * C.d' + 1) ≤ aggC ys + D * dot (repl 1 C.n) (mask C.q e) := by
    rw [← Nat.add_assoc, Nat.add_comm (aggC ys) (D * dot (repl 1 C.n) (mask C.q e))]
    exact Nat.le_trans hobj h3
  exact Nat.le_trans (Nat.succ_le_of_lt (lt_of_mul_succ_le (le_of_add_le_add_left' h4)))
    (dot_repl_one_le C.n (mask C.q e))

/-! ### Algebraic-leaf soundness -/

theorem or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem getE_zeroAt_ne (x : List Nat) (k0 k : Nat) (h : Nat.beq k0 k = false) :
    getE (zeroAt x k0) k = getE x k := by
  induction x generalizing k0 k with
  | nil => rfl
  | cons a x ih =>
    cases k0 with
    | zero =>
      cases k with
      | zero => exact Bool.noConfusion h
      | succ k => rfl
    | succ k0 =>
      cases k with
      | zero => rfl
      | succ k => exact ih k0 k h

theorem lsum_zeroAt (x : List Nat) (k : Nat) : getE x k + lsum (zeroAt x k) = lsum x := by
  induction x generalizing k with
  | nil => rfl
  | cons a x ih =>
    cases k with
    | zero => show a + (0 + lsum x) = a + lsum x; rw [Nat.zero_add]
    | succ k =>
      show getE x k + (a + lsum (zeroAt x k)) = a + lsum x
      rw [Nat.add_left_comm, ih]

theorem sumAt_zeroAt (x : List Nat) (k0 : Nat) (F : List Nat) (h : memb k0 F = false) :
    sumAt (zeroAt x k0) F = sumAt x F := by
  induction F with
  | nil => rfl
  | cons k F ih =>
    have h' : (Nat.beq k0 k || memb k0 F) = false := h
    cases hb : Nat.beq k0 k with
    | true => rw [hb] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hb] at h'
      show getE (zeroAt x k0) k + sumAt (zeroAt x k0) F = getE x k + sumAt x F
      rw [getE_zeroAt_ne x k0 k hb, ih h']

/-- Over distinct positions, a partial sum is bounded by the full sum. -/
theorem sumAt_le (x F : List Nat) (h : nodupb F = true) : sumAt x F ≤ lsum x := by
  induction F generalizing x with
  | nil => exact Nat.zero_le _
  | cons k F ih =>
    have hm : (!(memb k F)) = true := and_left h
    have hk : memb k F = false := by
      cases hb : memb k F with
      | false => rfl
      | true => rw [hb] at hm; exact Bool.noConfusion hm
    show getE x k + sumAt x F ≤ lsum x
    rw [← sumAt_zeroAt x k F hk, ← lsum_zeroAt x k]
    exact Nat.add_le_add_left (ih (zeroAt x k) (and_right h)) _

/-- `Nat.beq_refl` from core uses `propext`; this structural proof does not. -/
theorem beq_refl' (k : Nat) : Nat.beq k k = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem sumAt_allOne (q : Nat) (e F : List Nat) (h : AllOne q e F) : sumAt (mask q e) F = len F := by
  induction F with
  | nil => rfl
  | cons k F ih =>
    show getE (mask q e) k + sumAt (mask q e) F = len F + 1
    rw [getE_mask, h k (by show (Nat.beq k k || memb k F) = true; rw [beq_refl' k]; rfl),
        ih (fun j hj => h j (by show (Nat.beq j k || memb j F) = true; rw [hj, Bool.or_true])),
        Nat.add_comm]

/-- Every forced coordinate vanishes mod `q` when `wt e ≤ d'`. -/
theorem forced_zero (C : Ctx) (e F1 F0 : List Nat) (h1 : AllOne C.q e F1) (h0 : AllZero C.q e F0)
    (hw : wt C.q e ≤ C.d') (k : Nat) (hk : C.forced F1 F0 k = true) : rem C.q (getE e k) = 0 := by
  cases or_cases hk with
  | inl hF0 => exact rem_zero_of_ind _ _ (h0 k hF0)
  | inr hB =>
    have hnd := and_left (and_left hB)
    have hlen := Nat.eq_of_beq_eq_true (and_right (and_left hB))
    have hnk := and_right hB
    have hnd' : nodupb (k :: F1) = true := by
      show (!(memb k F1) && nodupb F1) = true
      rw [hnk, hnd]; rfl
    have hs := sumAt_le (mask C.q e) (k :: F1) hnd'
    have hs' : ind C.q (getE e k) + C.d' ≤ C.d' + 0 := by
      have : getE (mask C.q e) k + sumAt (mask C.q e) F1 ≤ wt C.q e := hs
      rw [getE_mask, sumAt_allOne C.q e F1 h1, hlen] at this
      rw [Nat.add_zero]; exact Nat.le_trans this hw
    rw [Nat.add_comm] at hs'
    have hi : ind C.q (getE e k) = 0 := Nat.eq_zero_of_le_zero (le_of_add_le_add_left' hs')
    exact rem_zero_of_ind _ _ hi

theorem rem_add_congr2 (q a b c d : Nat) (h1 : rem q a = rem q b) (h2 : rem q c = rem q d) :
    rem q (a + c) = rem q (b + d) := by
  rw [rem_congr_add q a b c h1, Nat.add_comm b c, Nat.add_comm b d, rem_congr_add q c d b h2]

theorem zeroB_dot (q : Nat) (P : Nat → Bool) (v : List Nat) :
    ∀ (k : Nat) (e : List Nat), zeroB q P k v = true →
      (∀ j, P (k + j) = true → rem q (getE e j) = 0) → rem q (dot v e) = 0 := by
  induction v with
  | nil => intro _ _ _ _; rfl
  | cons b v ih =>
    intro k e h hz
    cases e with
    | nil => rfl
    | cons c e =>
      have h : ((Nat.beq (rem q b) 0 || P k) && zeroB q P (k + 1) v) = true := h
      show rem q (b * c + dot v e) = 0
      apply rem_add_zero
      · cases or_cases (and_left h) with
        | inl hb => exact rem_mul_zero_left q b c (Nat.eq_of_beq_eq_true hb)
        | inr hp => exact rem_mul_zero_right q b c (hz 0 hp)
      · exact ih (k + 1) e (and_right h)
          (fun j hj => hz (j + 1) (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hj))

/-- Agreement off the forced coordinates gives `u · e ≡ v · e`. -/
theorem agreeB_dot (q : Nat) (P : Nat → Bool) (u : List Nat) :
    ∀ (k : Nat) (v e : List Nat), agreeB q P k u v = true →
      (∀ j, P (k + j) = true → rem q (getE e j) = 0) → rem q (dot u e) = rem q (dot v e) := by
  induction u with
  | nil => intro k v e h hz; exact (zeroB_dot q P v k e h hz).symm
  | cons a u ih =>
    intro k v e h hz
    cases v with
    | nil => rw [zeroB_dot q P (a :: u) k e h hz]; rfl
    | cons b v =>
      have h : ((Nat.beq (rem q a) (rem q b) || P k) && agreeB q P (k + 1) u v) = true := h
      cases e with
      | nil => rfl
      | cons c e =>
        have hhead : rem q (a * c) = rem q (b * c) := by
          cases or_cases (and_left h) with
          | inl he => exact rem_congr_mul q a b c (Nat.eq_of_beq_eq_true he)
          | inr hp => rw [rem_mul_zero_right q a c (hz 0 hp), rem_mul_zero_right q b c (hz 0 hp)]
        show rem q (a * c + dot u e) = rem q (b * c + dot v e)
        exact rem_add_congr2 q _ _ _ _ hhead (ih (k + 1) v e (and_right h)
          (fun j hj => hz (j + 1) (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hj)))

/-- **Algebraic-leaf soundness.** If `L_l` agrees mod `q` with `Σ lam_r R_r` off the forced
coordinates, the branch `(F1, F0)` contains no `e` with `wt e ≤ d'`.  Valid for every `q`. -/
theorem checkAlg_sound (C : Ctx) (e : List Nat) (F1 F0 lam : List Nat)
    (hc : C.checkAlg F1 F0 lam = true) (hsat : AllZ C.q e C.R) (hunsat : ¬ rem C.q (dot C.Ll e) = 0)
    (h1 : AllOne C.q e F1) (h0 : AllZero C.q e F0) : C.d' + 1 ≤ wt C.q e := by
  cases Nat.lt_or_ge C.d' (wt C.q e) with
  | inl h => exact h
  | inr hw =>
    have hz : ∀ j, C.forced F1 F0 (0 + j) = true → rem C.q (getE e j) = 0 := by
      intro j hj
      rw [Nat.zero_add] at hj
      exact forced_zero C e F1 F0 h1 h0 hw j hj
    have heq := agreeB_dot C.q (C.forced F1 F0) C.Ll 0 (comb [] C.R lam) e hc hz
    rw [rem_comb C.q e C.R [] lam hsat] at heq
    exact absurd heq hunsat

/-! ## 5. Branch-and-bound soundness and code distances -/

theorem checkTree_sound (C : Ctx) (e : List Nat) (hG : C.Good e) (t : Tree) :
    ∀ F1 F0, C.checkTree F1 F0 t = true → AllOne C.q e F1 → AllZero C.q e F0 →
      C.d' + 1 ≤ wt C.q e := by
  induction t with
  | leaf D ys => intro F1 F0 hc h1 h0; exact checkLeaf_sound C e F1 F0 D ys hc hG h1 h0
  | alg lam => intro F1 F0 hc h1 h0; exact checkAlg_sound C e F1 F0 lam hc hG.sat hG.unsat h1 h0
  | br j t1 t0 ih1 ih0 =>
    intro F1 F0 hc h1 h0
    cases ind_cases C.q (getE e j) with
    | inl hz => exact ih0 F1 (j :: F0) (and_right hc) h1 (allZero_cons C.q e F0 j hz h0)
    | inr ho => exact ih1 (j :: F1) F0 (and_left hc) (allOne_cons C.q e F1 j ho h1) h0

/-- Subtree `l`: rows `H` and `L_{<l}` satisfied, `L_l` unsatisfied. -/
def checkAll (q n d' : Nat) : List (List Nat) → List (List Nat) → List Tree → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | H, L :: Ls, t :: ts =>
      (Ctx.checkTree ⟨q, n, d', H, L⟩ [] [] t) && checkAll q n d' (H ++ [L]) Ls ts

theorem allZ_snoc (q : Nat) (e : List Nat) (H : List (List Nat)) (L : List Nat)
    (hH : AllZ q e H) (hL : rem q (dot L e) = 0) : AllZ q e (H ++ [L]) := by
  induction H with
  | nil => exact ⟨hL, trivial⟩
  | cons h H ih => exact ⟨hH.1, ih hH.2⟩

/-- **Distance soundness.** If `checkAll` accepts, every `e` with `H e ≡ 0` and some `L_l e ≢ 0`
has Hamming weight at least `d' + 1`. -/
theorem checkAll_sound (q n d' : Nat) (hq : NoZeroDiv q) (e : List Nat) :
    ∀ (H Ls : List (List Nat)) (ts : List Tree), checkAll q n d' H Ls ts = true →
      AllZ q e H → SomeNZ q e Ls → d' + 1 ≤ wt q e := by
  intro H Ls
  induction Ls generalizing H with
  | nil => intro ts _ _ hs; exact hs.elim
  | cons L Ls ih =>
    intro ts hc hH hs
    cases ts with
    | nil => exact Bool.noConfusion hc
    | cons t ts =>
      cases Nat.decEq (rem q (dot L e)) 0 with
      | isFalse hL =>
        exact checkTree_sound ⟨q, n, d', H, L⟩ e ⟨hq, hH, hL⟩ t [] [] (and_left hc)
          (fun _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)
      | isTrue hL =>
        cases hs with
        | inl h' => exact absurd hL h'
        | inr h' => exact ih (H ++ [L]) ts (and_right hc) (allZ_snoc q e H L hH hL) h'

/-- Boolean witness check: `H e ≡ 0`, `L e ≢ 0` for some row, weight `w`. -/
def allZb (q : Nat) (e : List Nat) : List (List Nat) → Bool
  | [] => true
  | h :: H => Nat.beq (rem q (dot h e)) 0 && allZb q e H

def someNZb (q : Nat) (e : List Nat) : List (List Nat) → Bool
  | [] => false
  | h :: H => !(Nat.beq (rem q (dot h e)) 0) || someNZb q e H

theorem allZ_of_b (q : Nat) (e : List Nat) (H : List (List Nat)) (h : allZb q e H = true) :
    AllZ q e H := by
  induction H with
  | nil => trivial
  | cons r H ih => exact ⟨Nat.eq_of_beq_eq_true (and_left h), ih (and_right h)⟩

theorem someNZ_of_b (q : Nat) (e : List Nat) (H : List (List Nat)) (h : someNZb q e H = true) :
    SomeNZ q e H := by
  induction H with
  | nil => exact Bool.noConfusion h
  | cons r H ih =>
    have h' : (!(Nat.beq (rem q (dot r e)) 0) || someNZb q e H) = true := h
    cases hb : Nat.beq (rem q (dot r e)) 0 with
    | false => exact Or.inl (Nat.ne_of_beq_eq_false hb)
    | true => rw [hb] at h'; exact Or.inr (ih h')

/-- An `[[n, k, d]]_q` distance certificate for one error type: checks `H`, logical rows `L`. -/
structure DistCert where
  q : Nat
  n : Nat
  d : Nat
  H : List (List Nat)
  L : List (List Nat)
  trees : List Tree
  witness : List Nat

/-- `d` is the exact distance: the trees prove `≥ d` and the witness attains `d`. -/
def DistCert.check (c : DistCert) : Bool :=
  (checkAll c.q c.n (c.d - 1) c.H c.L c.trees) && allZb c.q c.witness c.H &&
    someNZb c.q c.witness c.L && Nat.beq (wt c.q c.witness) c.d && Nat.blt 0 c.d

theorem DistCert.sound (c : DistCert) (hc : c.check = true) (hq : NoZeroDiv c.q) :
    (∀ e, AllZ c.q e c.H → SomeNZ c.q e c.L → c.d ≤ wt c.q e) ∧
    (AllZ c.q c.witness c.H ∧ SomeNZ c.q c.witness c.L ∧ wt c.q c.witness = c.d) := by
  have h1 := and_left hc
  have h2 := and_left h1
  have h3 := and_left h2
  have hpos : 0 < c.d := Nat.le_of_ble_eq_true (and_right hc)
  have hd : c.d - 1 + 1 = c.d := Nat.succ_pred_eq_of_pos hpos
  refine ⟨fun e hH hL => ?_, allZ_of_b _ _ _ (and_right h3),
    someNZ_of_b _ _ _ (and_right h2), Nat.eq_of_beq_eq_true (and_right h1)⟩
  have := checkAll_sound c.q c.n (c.d - 1) hq e c.H c.L c.trees (and_left h3) hH hL
  rw [hd] at this
  exact this

/-- The conclusion of `DistCert.sound`: `d` is a lower bound attained by the witness. -/
def DistCert.Exact (c : DistCert) : Prop :=
  (∀ e, AllZ c.q e c.H → SomeNZ c.q e c.L → c.d ≤ wt c.q e) ∧
    (AllZ c.q c.witness c.H ∧ SomeNZ c.q c.witness c.L ∧ wt c.q c.witness = c.d)

/-! ## 6. Theorem C: the binary parity cut is sharp for `q = 2` and fails for odd `q` -/

theorem rem_rem (q v : Nat) (hq : 0 < q) : rem q (rem q v) = rem q v :=
  rem_small q _ (rem_lt q v hq)

theorem rem_add3 (q a b c : Nat) (hq : 0 < q) :
    rem q (a + b + c) = rem q (rem q a + rem q b + rem q c) := by
  have h1 : rem q (a + b + c) = rem q (rem q a + b + c) :=
    rem_congr_add q (a + b) (rem q a + b) c (rem_congr_add q a (rem q a) b (rem_rem q a hq).symm)
  have h2 : rem q (rem q a + b + c) = rem q (rem q a + rem q b + c) := by
    rw [Nat.add_comm (rem q a) b, Nat.add_comm (rem q a) (rem q b)]
    exact rem_congr_add q (b + rem q a) (rem q b + rem q a) c
      (rem_congr_add q b (rem q b) (rem q a) (rem_rem q b hq).symm)
  have h3 : rem q (rem q a + rem q b + c) = rem q (rem q a + rem q b + rem q c) := by
    rw [Nat.add_comm (rem q a + rem q b) c, Nat.add_comm (rem q a + rem q b) (rem q c)]
    exact rem_congr_add q c (rem q c) _ (rem_rem q c hq).symm
  exact h1.trans (h2.trans h3)

theorem lt_two_cases (r : Nat) (h : r < 2) : r = 0 ∨ r = 1 :=
  match r, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | n + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 n))

theorem cut2_aux (r0 r1 r2 : Nat) (h0 : r0 < 2) (h1 : r1 < 2) (h2 : r2 < 2) :
    rem 2 (r0 + r1 + r2) = 0 →
      (if r0 = 0 then 0 else 1) + (if r1 = 0 then 0 else 1) + (if r2 = 0 then 0 else 1) ≤ 2 := by
  rcases lt_two_cases r0 h0 with rfl | rfl <;> rcases lt_two_cases r1 h1 with rfl | rfl <;>
    rcases lt_two_cases r2 h2 with rfl | rfl <;> decide

/-- **Binary parity cut, `q = 2`.** A satisfied weight-3 check `e₀ + e₁ + e₂ ≡ 0 (mod 2)` has at
most two nonzero coordinates: `x₀ + x₁ + x₂ ≤ 2`. -/
theorem binary_parity_cut_q2 (e0 e1 e2 : Nat) (h : rem 2 (e0 + e1 + e2) = 0) :
    ind 2 e0 + ind 2 e1 + ind 2 e2 ≤ 2 := by
  have h' := rem_add3 2 e0 e1 e2 (by decide)
  show (if rem 2 e0 = 0 then 0 else 1) + (if rem 2 e1 = 0 then 0 else 1)
    + (if rem 2 e2 = 0 then 0 else 1) ≤ 2
  rw [← rem_rem 2 e0 (by decide), ← rem_rem 2 e1 (by decide), ← rem_rem 2 e2 (by decide)]
    at h'
  exact cut2_aux _ _ _ (rem_lt 2 e0 (by decide)) (rem_lt 2 e1 (by decide))
    (rem_lt 2 e2 (by decide)) (by rw [rem_rem 2 e0 (by decide), rem_rem 2 e1 (by decide),
      rem_rem 2 e2 (by decide)] at h'; exact h'.symm.trans h)

/-- **Odd-`q` obstruction, `q = 3`.** `e = (1,1,1)` satisfies the unit check with full support. -/
theorem binary_parity_cut_fails_q3 :
    rem 3 (1 + 1 + 1) = 0 ∧ ind 3 1 + ind 3 1 + ind 3 1 = 3 ∧
      ¬ (∀ e0 e1 e2, rem 3 (e0 + e1 + e2) = 0 → ind 3 e0 + ind 3 e1 + ind 3 e2 ≤ 2) :=
  ⟨by decide, by decide, fun h => absurd (h 1 1 1 (by decide)) (by decide)⟩

/-- **Odd-`q` obstruction, `q = 5`.** `e = (1,1,3)`. -/
theorem binary_parity_cut_fails_q5 :
    rem 5 (1 + 1 + 3) = 0 ∧ ind 5 1 + ind 5 1 + ind 5 3 = 3 ∧
      ¬ (∀ e0 e1 e2, rem 5 (e0 + e1 + e2) = 0 → ind 5 e0 + ind 5 e1 + ind 5 e2 ≤ 2) :=
  ⟨by decide, by decide, fun h => absurd (h 1 1 3 (by decide)) (by decide)⟩

/-- **Odd-`q` obstruction, `q = 7`.** `e = (1,1,5)`. -/
theorem binary_parity_cut_fails_q7 :
    rem 7 (1 + 1 + 5) = 0 ∧ ind 7 1 + ind 7 1 + ind 7 5 = 3 ∧
      ¬ (∀ e0 e1 e2, rem 7 (e0 + e1 + e2) = 0 → ind 7 e0 + ind 7 e1 + ind 7 e2 ≤ 2) :=
  ⟨by decide, by decide, fun h => absurd (h 1 1 5 (by decide)) (by decide)⟩

/-! ## 7. Certified CSS code distances

Each `DistCert` is checked by kernel evaluation of `DistCert.check` (`decide`, no `native_decide`).
For a `dZ` certificate `H = H_X` and `L` is a basis of logical `X` rows; `dX` swaps the roles.
-/

/-- `steane_q2`: `[[7,1,3]]` over `F_2`, Z distance `3`. -/
def steane_q2_dZ : DistCert where
  q := 2
  n := 7
  d := 3
  H := [[1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1]]
  L := [[1, 1, 1, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.br 1 (Tree.leaf 1 [(Spec.f1 0, 2), (Spec.f1 1, 1), (Spec.s 0 0, 1)]) (Tree.br 2 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 2, 2), (Spec.s 1 2, 1)]) (Tree.leaf 3 [(Spec.f0 2, 3), (Spec.f1 0, 7), (Spec.s 0 0, 4), (Spec.s 1 6, 2), (Spec.s 2 4, 1)]))) (Tree.br 1 (Tree.br 2 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 2, 2), (Spec.s 0 2, 1)]) (Tree.leaf 3 [(Spec.f0 2, 3), (Spec.f1 1, 7), (Spec.s 0 6, 2), (Spec.s 1 1, 4), (Spec.s 2 5, 1)])) (Tree.leaf 3 [(Spec.c [], 7), (Spec.f0 0, 6), (Spec.f0 1, 6), (Spec.s 0 2, 2), (Spec.s 1 2, 2), (Spec.s 2 6, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0]

theorem steane_q2_dZ_distance :
    steane_q2_dZ.q = 2 ∧ steane_q2_dZ.n = 7 ∧ steane_q2_dZ.d = 3 ∧ steane_q2_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound steane_q2_dZ (by decide) noZeroDiv_2⟩

/-- `steane_q2`: `[[7,1,3]]` over `F_2`, X distance `3`. -/
def steane_q2_dX : DistCert where
  q := 2
  n := 7
  d := 3
  H := [[1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1]]
  L := [[1, 1, 1, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.br 1 (Tree.leaf 1 [(Spec.f1 0, 2), (Spec.f1 1, 1), (Spec.s 0 0, 1)]) (Tree.br 2 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 2, 2), (Spec.s 1 2, 1)]) (Tree.leaf 3 [(Spec.f0 2, 3), (Spec.f1 0, 7), (Spec.s 0 0, 4), (Spec.s 1 6, 2), (Spec.s 2 4, 1)]))) (Tree.br 1 (Tree.br 2 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 2, 2), (Spec.s 0 2, 1)]) (Tree.leaf 3 [(Spec.f0 2, 3), (Spec.f1 1, 7), (Spec.s 0 6, 2), (Spec.s 1 1, 4), (Spec.s 2 5, 1)])) (Tree.leaf 3 [(Spec.c [], 7), (Spec.f0 0, 6), (Spec.f0 1, 6), (Spec.s 0 2, 2), (Spec.s 1 2, 2), (Spec.s 2 6, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0]

theorem steane_q2_dX_distance :
    steane_q2_dX.q = 2 ∧ steane_q2_dX.n = 7 ∧ steane_q2_dX.d = 3 ∧ steane_q2_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound steane_q2_dX (by decide) noZeroDiv_2⟩

/-- `shor9_q2`: `[[9,1,3]]` over `F_2`, Z distance `3`. -/
def shor9_q2_dZ : DistCert where
  q := 2
  n := 9
  d := 3
  H := [[1, 1, 1, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1, 1]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.br 1 (Tree.alg [1, 0]) (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 1, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 5, 1)]))))) (Tree.br 1 (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 1, 3), (Spec.s 0 1, 2), (Spec.s 1 5, 1)])))) (Tree.br 2 (Tree.br 3 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 1, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 2, 3), (Spec.s 0 2, 2), (Spec.s 1 5, 1)]))) (Tree.leaf 1 [(Spec.c [], 4), (Spec.f0 0, 3), (Spec.f0 1, 3), (Spec.f0 2, 3)]))))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0]

theorem shor9_q2_dZ_distance :
    shor9_q2_dZ.q = 2 ∧ shor9_q2_dZ.n = 9 ∧ shor9_q2_dZ.d = 3 ∧ shor9_q2_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q2_dZ (by decide) noZeroDiv_2⟩

/-- `shor9_q2`: `[[9,1,3]]` over `F_2`, X distance `3`. -/
def shor9_q2_dX : DistCert where
  q := 2
  n := 9
  d := 3
  H := [[1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.leaf 1 [(Spec.c [], 3), (Spec.s 0 0, 2), (Spec.s 1 1, 1), (Spec.s 2 3, 2), (Spec.s 3 4, 1), (Spec.s 4 6, 2), (Spec.s 5 7, 1)])]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0]

theorem shor9_q2_dX_distance :
    shor9_q2_dX.q = 2 ∧ shor9_q2_dX.n = 9 ∧ shor9_q2_dX.d = 3 ∧ shor9_q2_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q2_dX (by decide) noZeroDiv_2⟩

/-- `shor9_q3`: `[[9,1,3]]` over `F_3`, Z distance `3`. -/
def shor9_q3_dZ : DistCert where
  q := 3
  n := 9
  d := 3
  H := [[1, 1, 1, 2, 2, 2, 0, 0, 0], [0, 0, 0, 1, 1, 1, 2, 2, 2]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.br 1 (Tree.alg [1, 0]) (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 1, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 5, 1)]))))) (Tree.br 1 (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 1, 3), (Spec.s 0 1, 2), (Spec.s 1 5, 1)])))) (Tree.br 2 (Tree.br 3 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 1, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 2, 3), (Spec.s 0 2, 2), (Spec.s 1 5, 1)]))) (Tree.leaf 1 [(Spec.c [], 4), (Spec.f0 0, 3), (Spec.f0 1, 3), (Spec.f0 2, 3)]))))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0]

theorem shor9_q3_dZ_distance :
    shor9_q3_dZ.q = 3 ∧ shor9_q3_dZ.n = 9 ∧ shor9_q3_dZ.d = 3 ∧ shor9_q3_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q3_dZ (by decide) noZeroDiv_3⟩

/-- `shor9_q3`: `[[9,1,3]]` over `F_3`, X distance `3`. -/
def shor9_q3_dX : DistCert where
  q := 3
  n := 9
  d := 3
  H := [[1, 2, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 0], [0, 0, 0, 0, 0, 0, 0, 1, 2]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.leaf 1 [(Spec.c [], 3), (Spec.s 0 0, 2), (Spec.s 1 1, 1), (Spec.s 2 3, 2), (Spec.s 3 4, 1), (Spec.s 4 6, 2), (Spec.s 5 7, 1)])]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0]

theorem shor9_q3_dX_distance :
    shor9_q3_dX.q = 3 ∧ shor9_q3_dX.n = 9 ∧ shor9_q3_dX.d = 3 ∧ shor9_q3_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q3_dX (by decide) noZeroDiv_3⟩

/-- `shor9_q5`: `[[9,1,3]]` over `F_5`, Z distance `3`. -/
def shor9_q5_dZ : DistCert where
  q := 5
  n := 9
  d := 3
  H := [[1, 1, 1, 4, 4, 4, 0, 0, 0], [0, 0, 0, 1, 1, 1, 4, 4, 4]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.br 1 (Tree.alg [1, 0]) (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 0, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 1, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 5, 1)]))))) (Tree.br 1 (Tree.br 2 (Tree.alg [1, 0]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 1, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 2, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 1, 3), (Spec.s 0 1, 2), (Spec.s 1 5, 1)])))) (Tree.br 2 (Tree.br 3 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 3, 2), (Spec.s 1 3, 1)]) (Tree.br 4 (Tree.leaf 1 [(Spec.f1 2, 1), (Spec.f1 4, 2), (Spec.s 1 4, 1)]) (Tree.leaf 1 [(Spec.f0 0, 1), (Spec.f0 1, 1), (Spec.f0 3, 2), (Spec.f0 4, 2), (Spec.f1 2, 3), (Spec.s 0 2, 2), (Spec.s 1 5, 1)]))) (Tree.leaf 1 [(Spec.c [], 4), (Spec.f0 0, 3), (Spec.f0 1, 3), (Spec.f0 2, 3)]))))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0]

theorem shor9_q5_dZ_distance :
    shor9_q5_dZ.q = 5 ∧ shor9_q5_dZ.n = 9 ∧ shor9_q5_dZ.d = 3 ∧ shor9_q5_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q5_dZ (by decide) noZeroDiv_5⟩

/-- `shor9_q5`: `[[9,1,3]]` over `F_5`, X distance `3`. -/
def shor9_q5_dX : DistCert where
  q := 5
  n := 9
  d := 3
  H := [[1, 4, 0, 0, 0, 0, 0, 0, 0], [0, 1, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 4, 0, 0, 0, 0], [0, 0, 0, 0, 1, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 4, 0], [0, 0, 0, 0, 0, 0, 0, 1, 4]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.leaf 1 [(Spec.c [], 3), (Spec.s 0 0, 2), (Spec.s 1 1, 1), (Spec.s 2 3, 2), (Spec.s 3 4, 1), (Spec.s 4 6, 2), (Spec.s 5 7, 1)])]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0]

theorem shor9_q5_dX_distance :
    shor9_q5_dX.q = 5 ∧ shor9_q5_dX.n = 9 ∧ shor9_q5_dX.d = 3 ∧ shor9_q5_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound shor9_q5_dX (by decide) noZeroDiv_5⟩

/-- `toric2_q2`: `[[8,2,2]]` over `F_2`, Z distance `2`. -/
def toric2_q2_dZ : DistCert where
  q := 2
  n := 8
  d := 2
  H := [[1, 1, 0, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 0, 1, 0], [0, 0, 1, 1, 0, 1, 0, 1]]
  L := [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 2 2, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 1 5, 1)])]
  witness := [1, 1, 0, 0, 0, 0, 0, 0]

theorem toric2_q2_dZ_distance :
    toric2_q2_dZ.q = 2 ∧ toric2_q2_dZ.n = 8 ∧ toric2_q2_dZ.d = 2 ∧ toric2_q2_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q2_dZ (by decide) noZeroDiv_2⟩

/-- `toric2_q2`: `[[8,2,2]]` over `F_2`, X distance `2`. -/
def toric2_q2_dX : DistCert where
  q := 2
  n := 8
  d := 2
  H := [[1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1]]
  L := [[1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 1 1, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 2 6, 1)])]
  witness := [1, 0, 1, 0, 0, 0, 0, 0]

theorem toric2_q2_dX_distance :
    toric2_q2_dX.q = 2 ∧ toric2_q2_dX.n = 8 ∧ toric2_q2_dX.d = 2 ∧ toric2_q2_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q2_dX (by decide) noZeroDiv_2⟩

/-- `toric2_q3`: `[[8,2,2]]` over `F_3`, Z distance `2`. -/
def toric2_q3_dZ : DistCert where
  q := 3
  n := 8
  d := 2
  H := [[1, 2, 0, 0, 1, 0, 2, 0], [2, 1, 0, 0, 0, 1, 0, 2], [0, 0, 1, 2, 2, 0, 1, 0], [0, 0, 2, 1, 0, 2, 0, 1]]
  L := [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 2 2, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 1 5, 1)])]
  witness := [1, 1, 0, 0, 0, 0, 0, 0]

theorem toric2_q3_dZ_distance :
    toric2_q3_dZ.q = 3 ∧ toric2_q3_dZ.n = 8 ∧ toric2_q3_dZ.d = 2 ∧ toric2_q3_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q3_dZ (by decide) noZeroDiv_3⟩

/-- `toric2_q3`: `[[8,2,2]]` over `F_3`, X distance `2`. -/
def toric2_q3_dX : DistCert where
  q := 3
  n := 8
  d := 2
  H := [[1, 0, 2, 0, 2, 1, 0, 0], [0, 1, 0, 2, 1, 2, 0, 0], [2, 0, 1, 0, 0, 0, 2, 1], [0, 2, 0, 1, 0, 0, 1, 2]]
  L := [[1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 1 1, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 2 6, 1)])]
  witness := [1, 0, 1, 0, 0, 0, 0, 0]

theorem toric2_q3_dX_distance :
    toric2_q3_dX.q = 3 ∧ toric2_q3_dX.n = 8 ∧ toric2_q3_dX.d = 2 ∧ toric2_q3_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q3_dX (by decide) noZeroDiv_3⟩

/-- `toric2_q5`: `[[8,2,2]]` over `F_5`, Z distance `2`. -/
def toric2_q5_dZ : DistCert where
  q := 5
  n := 8
  d := 2
  H := [[1, 4, 0, 0, 1, 0, 4, 0], [4, 1, 0, 0, 0, 1, 0, 4], [0, 0, 1, 4, 4, 0, 1, 0], [0, 0, 4, 1, 0, 4, 0, 1]]
  L := [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 2 2, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 1 5, 1)])]
  witness := [1, 1, 0, 0, 0, 0, 0, 0]

theorem toric2_q5_dZ_distance :
    toric2_q5_dZ.q = 5 ∧ toric2_q5_dZ.n = 8 ∧ toric2_q5_dZ.d = 2 ∧ toric2_q5_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q5_dZ (by decide) noZeroDiv_5⟩

/-- `toric2_q5`: `[[8,2,2]]` over `F_5`, X distance `2`. -/
def toric2_q5_dX : DistCert where
  q := 5
  n := 8
  d := 2
  H := [[1, 0, 4, 0, 4, 1, 0, 0], [0, 1, 0, 4, 1, 4, 0, 0], [4, 0, 1, 0, 0, 0, 4, 1], [0, 4, 0, 1, 0, 0, 1, 4]]
  L := [[1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]
  trees := [(Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 0, 1), (Spec.s 1 1, 1)]), (Tree.leaf 2 [(Spec.c [], 3), (Spec.s 0 4, 1), (Spec.s 2 6, 1)])]
  witness := [1, 0, 1, 0, 0, 0, 0, 0]

theorem toric2_q5_dX_distance :
    toric2_q5_dX.q = 5 ∧ toric2_q5_dX.n = 8 ∧ toric2_q5_dX.d = 2 ∧ toric2_q5_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric2_q5_dX (by decide) noZeroDiv_5⟩

/-- `toric3_q2`: `[[18,2,3]]` over `F_2`, Z distance `3`. -/
def toric3_q2_dZ : DistCert where
  q := 2
  n := 18
  d := 3
  H := [[1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 1), (Spec.s 1 0, 1)]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 3, 3), (Spec.s 3 3, 1), (Spec.s 4 3, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 3, 2), (Spec.s 6 6, 1), (Spec.s 7 6, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 3 9, 1)]) (Tree.br 10 (Tree.leaf 1 [(Spec.f1 10, 3), (Spec.s 1 10, 1), (Spec.s 4 10, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 10, 2), (Spec.f0 9, 2), (Spec.s 2 11, 1), (Spec.s 5 11, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q2_dZ_distance :
    toric3_q2_dZ.q = 2 ∧ toric3_q2_dZ.n = 18 ∧ toric3_q2_dZ.d = 3 ∧ toric3_q2_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q2_dZ (by decide) noZeroDiv_2⟩

/-- `toric3_q2`: `[[18,2,3]]` over `F_2`, X distance `3`. -/
def toric3_q2_dX : DistCert where
  q := 2
  n := 18
  d := 3
  H := [[1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 2 [(Spec.f1 0, 5), (Spec.s 0 0, 3), (Spec.s 1 10, 1), (Spec.s 2 9, 1), (Spec.s 3 3, 1)]) (Tree.br 1 (Tree.leaf 2 [(Spec.f1 1, 5), (Spec.s 0 10, 1), (Spec.s 1 1, 3), (Spec.s 2 11, 1), (Spec.s 4 4, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 0, 4), (Spec.f0 1, 4), (Spec.s 0 9, 1), (Spec.s 1 11, 1), (Spec.s 2 2, 3), (Spec.s 5 5, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 2 9, 1)]) (Tree.br 12 (Tree.leaf 1 [(Spec.f1 12, 3), (Spec.s 3 12, 1), (Spec.s 5 12, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 12, 4), (Spec.f0 9, 4), (Spec.s 0 0, 1), (Spec.s 3 6, 1), (Spec.s 6 15, 3), (Spec.s 7 16, 1)])))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q2_dX_distance :
    toric3_q2_dX.q = 2 ∧ toric3_q2_dX.n = 18 ∧ toric3_q2_dX.d = 3 ∧ toric3_q2_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q2_dX (by decide) noZeroDiv_2⟩

/-- `toric3_q3`: `[[18,2,3]]` over `F_3`, Z distance `3`. -/
def toric3_q3_dZ : DistCert where
  q := 3
  n := 18
  d := 3
  H := [[1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2], [0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 1), (Spec.s 1 0, 1)]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 3, 3), (Spec.s 3 3, 1), (Spec.s 4 3, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 3, 2), (Spec.s 6 6, 1), (Spec.s 7 6, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 3 9, 1)]) (Tree.br 10 (Tree.leaf 1 [(Spec.f1 10, 3), (Spec.s 1 10, 1), (Spec.s 4 10, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 10, 2), (Spec.f0 9, 2), (Spec.s 2 11, 1), (Spec.s 5 11, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q3_dZ_distance :
    toric3_q3_dZ.q = 3 ∧ toric3_q3_dZ.n = 18 ∧ toric3_q3_dZ.d = 3 ∧ toric3_q3_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q3_dZ (by decide) noZeroDiv_3⟩

/-- `toric3_q3`: `[[18,2,3]]` over `F_3`, X distance `3`. -/
def toric3_q3_dX : DistCert where
  q := 3
  n := 18
  d := 3
  H := [[1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0], [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0], [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 2 [(Spec.f1 0, 5), (Spec.s 0 0, 3), (Spec.s 1 10, 1), (Spec.s 2 9, 1), (Spec.s 3 3, 1)]) (Tree.br 1 (Tree.leaf 2 [(Spec.f1 1, 5), (Spec.s 0 10, 1), (Spec.s 1 1, 3), (Spec.s 2 11, 1), (Spec.s 4 4, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 0, 4), (Spec.f0 1, 4), (Spec.s 0 9, 1), (Spec.s 1 11, 1), (Spec.s 2 2, 3), (Spec.s 5 5, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 2 9, 1)]) (Tree.br 12 (Tree.leaf 1 [(Spec.f1 12, 3), (Spec.s 3 12, 1), (Spec.s 5 12, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 12, 4), (Spec.f0 9, 4), (Spec.s 0 0, 1), (Spec.s 3 6, 1), (Spec.s 6 15, 3), (Spec.s 7 16, 1)])))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q3_dX_distance :
    toric3_q3_dX.q = 3 ∧ toric3_q3_dX.n = 18 ∧ toric3_q3_dX.d = 3 ∧ toric3_q3_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q3_dX (by decide) noZeroDiv_3⟩

/-- `toric3_q5`: `[[18,2,3]]` over `F_5`, Z distance `3`. -/
def toric3_q5_dZ : DistCert where
  q := 5
  n := 18
  d := 3
  H := [[1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0], [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0], [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4], [0, 0, 0, 1, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 1), (Spec.s 1 0, 1)]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 3, 3), (Spec.s 3 3, 1), (Spec.s 4 3, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 3, 2), (Spec.s 6 6, 1), (Spec.s 7 6, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 3 9, 1)]) (Tree.br 10 (Tree.leaf 1 [(Spec.f1 10, 3), (Spec.s 1 10, 1), (Spec.s 4 10, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 10, 2), (Spec.f0 9, 2), (Spec.s 2 11, 1), (Spec.s 5 11, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q5_dZ_distance :
    toric3_q5_dZ.q = 5 ∧ toric3_q5_dZ.n = 18 ∧ toric3_q5_dZ.d = 3 ∧ toric3_q5_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q5_dZ (by decide) noZeroDiv_5⟩

/-- `toric3_q5`: `[[18,2,3]]` over `F_5`, X distance `3`. -/
def toric3_q5_dX : DistCert where
  q := 5
  n := 18
  d := 3
  H := [[1, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 4, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 1, 0, 4, 0, 0, 0], [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0], [0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1], [0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 2 [(Spec.f1 0, 5), (Spec.s 0 0, 3), (Spec.s 1 10, 1), (Spec.s 2 9, 1), (Spec.s 3 3, 1)]) (Tree.br 1 (Tree.leaf 2 [(Spec.f1 1, 5), (Spec.s 0 10, 1), (Spec.s 1 1, 3), (Spec.s 2 11, 1), (Spec.s 4 4, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 0, 4), (Spec.f0 1, 4), (Spec.s 0 9, 1), (Spec.s 1 11, 1), (Spec.s 2 2, 3), (Spec.s 5 5, 1)]))), (Tree.br 9 (Tree.leaf 1 [(Spec.f1 9, 3), (Spec.s 0 9, 1), (Spec.s 2 9, 1)]) (Tree.br 12 (Tree.leaf 1 [(Spec.f1 12, 3), (Spec.s 3 12, 1), (Spec.s 5 12, 1)]) (Tree.leaf 2 [(Spec.c [], 5), (Spec.f0 12, 4), (Spec.f0 9, 4), (Spec.s 0 0, 1), (Spec.s 3 6, 1), (Spec.s 6 15, 3), (Spec.s 7 16, 1)])))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem toric3_q5_dX_distance :
    toric3_q5_dX.q = 5 ∧ toric3_q5_dX.n = 18 ∧ toric3_q5_dX.d = 3 ∧ toric3_q5_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound toric3_q5_dX (by decide) noZeroDiv_5⟩

/-- `hgp_rep3_q3`: `[[13,1,3]]` over `F_3`, Z distance `3`. -/
def hgp_rep3_q3_dZ : DistCert where
  q := 3
  n := 13
  d := 3
  H := [[1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 2]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 9, 1), (Spec.s 3 3, 1)]) (Tree.br 1 (Tree.leaf 1 [(Spec.f1 1, 3), (Spec.s 0 9, 1), (Spec.s 1 1, 2), (Spec.s 2 10, 1), (Spec.s 4 4, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 1, 3), (Spec.s 1 10, 1), (Spec.s 2 2, 2), (Spec.s 5 5, 1)])))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

theorem hgp_rep3_q3_dZ_distance :
    hgp_rep3_q3_dZ.q = 3 ∧ hgp_rep3_q3_dZ.n = 13 ∧ hgp_rep3_q3_dZ.d = 3 ∧ hgp_rep3_q3_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound hgp_rep3_q3_dZ (by decide) noZeroDiv_3⟩

/-- `hgp_rep3_q3`: `[[13,1,3]]` over `F_3`, X distance `3`. -/
def hgp_rep3_q3_dX : DistCert where
  q := 3
  n := 13
  d := 3
  H := [[1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0, 2, 0], [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0, 2], [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 1, 1), (Spec.s 2 9, 1)]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 3, 3), (Spec.s 0 9, 1), (Spec.s 2 3, 2), (Spec.s 3 4, 1), (Spec.s 4 11, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 3, 3), (Spec.s 2 11, 1), (Spec.s 4 6, 2), (Spec.s 5 7, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem hgp_rep3_q3_dX_distance :
    hgp_rep3_q3_dX.q = 3 ∧ hgp_rep3_q3_dX.n = 13 ∧ hgp_rep3_q3_dX.d = 3 ∧ hgp_rep3_q3_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound hgp_rep3_q3_dX (by decide) noZeroDiv_3⟩

/-- `hgp_rep3_q5`: `[[13,1,3]]` over `F_5`, Z distance `3`. -/
def hgp_rep3_q5_dZ : DistCert where
  q := 5
  n := 13
  d := 3
  H := [[1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0], [0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1], [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4]]
  L := [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 9, 1), (Spec.s 3 3, 1)]) (Tree.br 1 (Tree.leaf 1 [(Spec.f1 1, 3), (Spec.s 0 9, 1), (Spec.s 1 1, 2), (Spec.s 2 10, 1), (Spec.s 4 4, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 1, 3), (Spec.s 1 10, 1), (Spec.s 2 2, 2), (Spec.s 5 5, 1)])))]
  witness := [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

theorem hgp_rep3_q5_dZ_distance :
    hgp_rep3_q5_dZ.q = 5 ∧ hgp_rep3_q5_dZ.n = 13 ∧ hgp_rep3_q5_dZ.d = 3 ∧ hgp_rep3_q5_dZ.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound hgp_rep3_q5_dZ (by decide) noZeroDiv_5⟩

/-- `hgp_rep3_q5`: `[[13,1,3]]` over `F_5`, X distance `3`. -/
def hgp_rep3_q5_dX : DistCert where
  q := 5
  n := 13
  d := 3
  H := [[1, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], [0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 0, 4, 0], [0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 0, 4], [0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 1]]
  L := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]]
  trees := [(Tree.br 0 (Tree.leaf 1 [(Spec.f1 0, 3), (Spec.s 0 0, 2), (Spec.s 1 1, 1), (Spec.s 2 9, 1)]) (Tree.br 3 (Tree.leaf 1 [(Spec.f1 3, 3), (Spec.s 0 9, 1), (Spec.s 2 3, 2), (Spec.s 3 4, 1), (Spec.s 4 11, 1)]) (Tree.leaf 1 [(Spec.c [], 3), (Spec.f0 0, 2), (Spec.f0 3, 3), (Spec.s 2 11, 1), (Spec.s 4 6, 2), (Spec.s 5 7, 1)])))]
  witness := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem hgp_rep3_q5_dX_distance :
    hgp_rep3_q5_dX.q = 5 ∧ hgp_rep3_q5_dX.n = 13 ∧ hgp_rep3_q5_dX.d = 3 ∧ hgp_rep3_q5_dX.Exact :=
  ⟨rfl, rfl, rfl, DistCert.sound hgp_rep3_q5_dX (by decide) noZeroDiv_5⟩

end QEDistFarkasCertificates
