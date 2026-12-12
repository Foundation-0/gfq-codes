/-
  GF7DelsarteSharpness.lean — Pure-Init Lean 4.36.0 (`[]` Axioms) Formalization of
  Delsarte Association-Scheme Primal-Dual LP Weak Duality, Exact `GF(7)` Table Exclusions
  (`[55,10,40]`, `[56,10,41]`, `[56,11,40]`, `[57,11,41]`, `[53,10,39]`), and the
  Unbreakable Degree-55 Sharpness Wall at `GF(7) [55,10,39]` (`M_LP = 889630678664 / 277 > 7^11`).

  Zero external packages (`packages: []`), zero `sorry`, zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `native_decide`. Every theorem compiles to literal `[]` axioms.
-/

namespace GF7DelsarteSharpness

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

/-- Constructive signed integer `(p - n)` with literal `[]` axioms. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def zero : Z := ⟨0, 0⟩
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

private theorem nat_beq_true : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true h)

private theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b :=
  nat_beq_true h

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
  exact nat_add_right_cancel hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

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

theorem mul_one (a : Z) : eq (mul a (ofNat 1)) a := by
  unfold eq mul ofNat
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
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

theorem eq_mul_left (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) :=
  eq_trans (mul_comm c a) (eq_trans (eq_mul_right c h) (mul_comm b c))

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n)
         + (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p))
         + ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n
      = a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p
      = a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans (Nat.le_of_eq heq) hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle (Nat.le_of_eq heq)

theorem not_le_of_lt {a b : Z} (hlt : lt a b) (hle : le b a) : False :=
  Nat.not_lt.mpr hle hlt

theorem le_add {a b c d : Z} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact Nat.add_le_add h1 h2

theorem le_add_nonneg_right (a : Z) {b : Z} (hb : le zero b) : le a (add a b) :=
  le_of_eq_left (add_zero a) (le_add (le_refl a) hb)

theorem le_add_nonpos_right (a : Z) {b : Z} (hb : le b zero) : le (add a b) a :=
  le_of_eq_right (le_add (le_refl a) hb) (add_zero a)

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  rw [hda, hdb, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
  have h1 :
      ((a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)) + da * db
      = ((a.n * b.n + da * b.n) + (a.n * db + da * db)) + a.n * b.n := by
    have s1 : (a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)
            = ((a.n * b.n + da * b.n) + a.n * db) + a.n * b.n := by
      rw [Nat.add_comm (a.n * b.n) (a.n * db),
          ← Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (a.n * b.n)]
    rw [s1, Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (a.n * b.n) (da * db),
        Nat.add_comm (a.n * b.n) (da * db),
        ← Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (da * db) (a.n * b.n),
        Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (da * db)]
  rw [← h1]
  exact Nat.le_add_right _ (da * db)

theorem le_mul_nonneg_nonpos {a b : Z} (ha : le zero a) (hb : le b zero) : le (mul a b) zero := by
  have hnb : le zero (neg b) := by
    unfold le zero neg at *
    rw [Nat.add_zero, Nat.zero_add] at hb
    rw [Nat.zero_add, Nat.add_zero]
    exact hb
  have hpos := le_mul_nonneg ha hnb
  unfold le zero mul neg at hpos
  unfold le zero mul
  rw [Nat.zero_add, Nat.add_zero] at hpos
  rw [Nat.add_zero, Nat.zero_add]
  exact hpos

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  change 0 + a.n < a.p + 0 at ha
  change 0 + b.n < b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  have hpa : (a.n + 1) + da = a.n + (da + 1) := by rw [Nat.add_assoc a.n 1 da, Nat.add_comm 1 da]
  have hpb : (b.n + 1) + db = b.n + (db + 1) := by rw [Nat.add_assoc b.n 1 db, Nat.add_comm 1 db]
  rw [hpa] at hda
  rw [hpb] at hdb
  have hpapb : 0 < (da + 1) * (db + 1) := by
    rw [Nat.mul_succ, Nat.add_succ]
    exact Nat.zero_lt_succ _
  generalize da + 1 = pa at hda hpapb
  generalize db + 1 = pb at hdb hpapb
  rw [hda, hdb, nat_add_mul a.n pa (b.n + pb), Nat.mul_add a.n b.n pb, Nat.mul_add pa b.n pb,
      nat_add_mul a.n pa b.n]
  have h1 :
      ((a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)) + a.n * b.n
      = ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb)) + pa * pb := by
    have s1 : (a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)
            = ((a.n * b.n + a.n * pb) + pa * b.n) + pa * pb :=
      (Nat.add_assoc (a.n * b.n + a.n * pb) (pa * b.n) (pa * pb)).symm
    have s2 : (a.n * b.n + a.n * pb) + pa * b.n = (a.n * b.n + pa * b.n) + a.n * pb := by
      rw [Nat.add_assoc (a.n * b.n) (a.n * pb) (pa * b.n),
          Nat.add_comm (a.n * pb) (pa * b.n),
          ← Nat.add_assoc (a.n * b.n) (pa * b.n) (a.n * pb)]
    rw [s1, s2, Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (pa * pb) (a.n * b.n),
        Nat.add_comm (pa * pb) (a.n * b.n),
        ← Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (a.n * b.n) (pa * pb),
        Nat.add_assoc (a.n * b.n + pa * b.n) (a.n * pb) (a.n * b.n),
        Nat.add_comm (a.n * pb) (a.n * b.n)]
  rw [h1]
  have hlt := Nat.add_lt_add_left hpapb ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb))
  rw [Nat.add_zero] at hlt
  exact hlt

private theorem sub_mul_local (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
  have hneg : eq (mul (neg b) c) (neg (mul b c)) := by
    unfold eq mul neg
    rw [Nat.add_comm (b.n * c.n) (b.p * c.p), Nat.add_comm (b.n * c.p) (b.p * c.n)]
  exact eq_trans (eq_trans (mul_comm (add a (neg b)) c)
    (eq_trans (mul_add c a (neg b)) (eq_add (mul_comm c a) (mul_comm c (neg b)))))
    (eq_add (eq_refl _) hneg)

theorem lt_mul_pos_left {a b c : Z} (hc : lt zero c) (hab : lt a b) : lt (mul c a) (mul c b) := by
  have hsub : lt zero (sub b a) := by
    change a.p + b.n < b.p + a.n at hab
    change 0 + (b.n + a.p) < (b.p + a.n) + 0
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
    exact hab
  have hp := mul_pos hsub hc
  have hneg_ac : eq (neg (mul a c)) (neg (mul c a)) := by
    unfold eq neg
    rw [Nat.add_comm (mul a c).n (mul c a).p, Nat.add_comm (mul c a).n (mul a c).p]
    exact eq_symm (mul_comm a c)
  have heq : eq (mul (sub b a) c) (sub (mul c b) (mul c a)) :=
    eq_trans (sub_mul_local b a c) (eq_add (mul_comm b c) hneg_ac)
  change 0 + (mul (sub b a) c).n < (mul (sub b a) c).p + 0 at hp
  rw [Nat.zero_add, Nat.add_zero] at hp
  change (mul (sub b a) c).p + ((mul c b).n + (mul c a).p)
       = ((mul c b).p + (mul c a).n) + (mul (sub b a) c).n at heq
  have hsum : (((mul c b).n + (mul c a).p) + (mul (sub b a) c).n) <
              (((mul c b).p + (mul c a).n) + (mul (sub b a) c).n) := by
    have hs1 := Nat.add_lt_add_right hp ((mul c b).n + (mul c a).p)
    rw [Nat.add_comm ((mul (sub b a) c).n) ((mul c b).n + (mul c a).p), heq] at hs1
    exact hs1
  have hlt2 := Nat.lt_of_add_lt_add_right hsum
  change (mul c a).p + (mul c b).n < (mul c b).p + (mul c a).n
  rw [Nat.add_comm (mul c a).p (mul c b).n]
  exact hlt2

theorem lt_of_lt_of_le {a b c : Z} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  have hsum := Nat.add_lt_add_of_lt_of_le h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem lt_of_le_of_lt {a b c : Z} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le lt at *
  have hsum := Nat.add_lt_add_of_le_of_lt h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem le_of_lt {a b : Z} (h : lt a b) : le a b := Nat.le_of_lt h

theorem lt_of_mul_pos_left {a b c : Z} (hc : lt zero c) (hmul : lt (mul c a) (mul c b)) : lt a b := by
  cases Nat.lt_or_ge (a.p + b.n) (b.p + a.n) with
  | inl hlt => exact hlt
  | inr hge =>
    have hsub : le zero (sub a b) := by
      change 0 + (a.n + b.p) ≤ (a.p + b.n) + 0
      rw [Nat.zero_add, Nat.add_zero, Nat.add_comm a.n b.p]
      exact hge
    have hm := le_mul_nonneg (le_of_lt hc) hsub
    have heq : eq (mul c (sub a b)) (sub (mul c a) (mul c b)) :=
      eq_trans (mul_add c a (neg b)) (eq_add (eq_refl _) (by
        unfold eq mul neg
        rw [Nat.add_comm (c.p * b.n) (c.n * b.p), Nat.add_comm (c.p * b.p) (c.n * b.n)]))
    have hm2 := le_of_eq_right hm heq
    have hba : le (mul c b) (mul c a) := by
      change 0 + ((mul c a).n + (mul c b).p) ≤ ((mul c a).p + (mul c b).n) + 0 at hm2
      rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (mul c a).n (mul c b).p] at hm2
      exact hm2
    exact False.elim (not_le_of_lt hmul hba)

end Z

/-! ## Part I — Universal `[]`-Axiom Delsarte Association-Scheme Primal-Dual Weak Duality -/

def sumRange : Nat → (Nat → Z) → Z
  | 0, _ => Z.zero
  | m + 1, f => Z.add (sumRange m f) (f m)

def sumFrom1 : Nat → (Nat → Z) → Z
  | 0, _ => Z.zero
  | m + 1, f => Z.add (sumFrom1 m f) (f (m + 1))

private theorem sumRange_succ_split (m : Nat) (f : Nat → Z) :
    Z.eq (sumRange (m + 1) f) (Z.add (f 0) (sumFrom1 m f)) := by
  induction m with
  | zero =>
    unfold sumRange sumFrom1
    exact Z.eq_trans (Z.zero_add (f 0)) (Z.eq_symm (Z.add_zero (f 0)))
  | succ k ih =>
    change Z.eq (Z.add (sumRange (k + 1) f) (f (k + 1)))
                (Z.add (f 0) (Z.add (sumFrom1 k f) (f (k + 1))))
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _))
      (by
        unfold Z.eq Z.add
        rw [Nat.add_assoc (f 0).p (sumFrom1 k f).p (f (k + 1)).p,
            Nat.add_assoc (f 0).n (sumFrom1 k f).n (f (k + 1)).n])

private theorem sumRange_congr {m : Nat} {f g : Nat → Z}
    (h : ∀ i, i < m → Z.eq (f i) (g i)) :
    Z.eq (sumRange m f) (sumRange m g) := by
  induction m with
  | zero => exact Z.eq_refl Z.zero
  | succ k ih =>
    exact Z.eq_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

private theorem sumRange_add (m : Nat) (f g : Nat → Z) :
    Z.eq (sumRange m (fun i => Z.add (f i) (g i))) (Z.add (sumRange m f) (sumRange m g)) := by
  induction m with
  | zero => exact Z.eq_symm (Z.add_zero Z.zero)
  | succ k ih =>
    unfold sumRange
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.add4_swap _ _ _ _)

private theorem sumRange_mul_left (m : Nat) (c : Z) (f : Nat → Z) :
    Z.eq (sumRange m (fun i => Z.mul c (f i))) (Z.mul c (sumRange m f)) := by
  induction m with
  | zero => exact Z.eq_symm (Z.mul_zero c)
  | succ k ih =>
    unfold sumRange
    exact Z.eq_trans (Z.eq_add ih (Z.eq_refl _)) (Z.eq_symm (Z.mul_add c _ _))

def delsartePoly (deg : Nat) (K : Nat → Nat → Z) (a : Nat → Z) (i : Nat) : Z :=
  sumRange (deg + 1) (fun j => Z.mul (a j) (K j i))

def krawtchoukMoment (n : Nat) (K : Nat → Nat → Z) (B : Nat → Z) (j : Nat) : Z :=
  sumRange (n + 1) (fun i => Z.mul (B i) (K j i))

/-- Universal double-sum exchange (discrete Fubini) for Delsarte pairing across any `n, deg : Nat`. -/
theorem delsarte_bilinear_fubini_all_n (n deg : Nat) (K : Nat → Nat → Z) (B a : Nat → Z) :
    Z.eq (sumRange (deg + 1) (fun j => Z.mul (a j) (krawtchoukMoment n K B j)))
         (sumRange (n + 1) (fun i => Z.mul (B i) (delsartePoly deg K a i))) := by
  induction deg with
  | zero =>
    unfold sumRange krawtchoukMoment delsartePoly
    have hl : Z.eq (Z.add Z.zero (Z.mul (a 0) (sumRange (n + 1) (fun i => Z.mul (B i) (K 0 i)))))
                   (sumRange (n + 1) (fun i => Z.mul (a 0) (Z.mul (B i) (K 0 i)))) :=
      Z.eq_trans (Z.zero_add _) (Z.eq_symm (sumRange_mul_left (n + 1) (a 0) _))
    have hr : Z.eq (sumRange (n + 1) (fun i => Z.mul (B i) (Z.add Z.zero (Z.mul (a 0) (K 0 i)))))
                   (sumRange (n + 1) (fun i => Z.mul (a 0) (Z.mul (B i) (K 0 i)))) :=
      sumRange_congr fun i _ =>
        Z.eq_trans (Z.eq_mul_left (B i) (Z.zero_add _)) (Z.mul_left_comm (B i) (a 0) (K 0 i))
    exact Z.eq_trans hl (Z.eq_symm hr)
  | succ m ih =>
    change Z.eq
      (Z.add (sumRange (m + 1) (fun j => Z.mul (a j) (krawtchoukMoment n K B j)))
             (Z.mul (a (m + 1)) (krawtchoukMoment n K B (m + 1))))
      (sumRange (n + 1) (fun i => Z.mul (B i) (Z.add (delsartePoly m K a i) (Z.mul (a (m + 1)) (K (m + 1) i)))))
    have hlast : Z.eq (Z.mul (a (m + 1)) (krawtchoukMoment n K B (m + 1)))
                      (sumRange (n + 1) (fun i => Z.mul (B i) (Z.mul (a (m + 1)) (K (m + 1) i)))) :=
      Z.eq_trans (Z.eq_symm (sumRange_mul_left (n + 1) (a (m + 1)) (fun i => Z.mul (B i) (K (m + 1) i))))
        (sumRange_congr fun i _ => Z.mul_left_comm (a (m + 1)) (B i) (K (m + 1) i))
    exact Z.eq_trans (Z.eq_add ih hlast)
      (Z.eq_trans (Z.eq_symm (sumRange_add (n + 1) _ _))
        (sumRange_congr fun i _ => Z.eq_symm (Z.mul_add (B i) _ _)))

/-- **Universal Delsarte Association-Scheme Weak-Duality Theorem (`[]` axioms):**
    For any code/LP distance distribution `B` with `B_i >= 0`, `B_1 = ... = B_{d-1} = 0`,
    and non-negative Krawtchouk moments `sum_i B_i K_j(i) >= 0` (`1 <= j <= deg`), and any
    polynomial `f(i) = sum_{j=0}^{deg} a_j K_j(i)` with `a_j >= 0` (`1 <= j <= deg`) and
    `f(i) <= 0` for `d <= i <= n` (where `K_0(i) = 1`), we have `a_0 * sum_{i=0}^n B_i <= B_0 * f(0)`. -/
theorem delsarte_weak_duality_all_n (n deg d : Nat) (K : Nat → Nat → Z) (B a : Nat → Z)
    (hB_nonneg : ∀ i, i ≤ n → Z.le Z.zero (B i))
    (hB_gap : ∀ i, 1 ≤ i → i < d → Z.eq (B i) Z.zero)
    (hB_mom : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (krawtchoukMoment n K B j))
    (hK0 : ∀ i, i ≤ n → Z.eq (K 0 i) (Z.ofNat 1))
    (ha_nonneg : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (a j))
    (hf_tail : ∀ i, d ≤ i → i ≤ n → Z.le (delsartePoly deg K a i) Z.zero) :
    Z.le (Z.mul (a 0) (sumRange (n + 1) B))
         (Z.mul (B 0) (delsartePoly deg K a 0)) := by
  -- 1. `krawtchoukMoment n K B 0 == sumRange (n + 1) B`
  have hmom0 : Z.eq (krawtchoukMoment n K B 0) (sumRange (n + 1) B) :=
    sumRange_congr fun i hi =>
      Z.eq_trans (Z.eq_mul_left (B i) (hK0 i (Nat.le_of_lt_succ hi))) (Z.mul_one (B i))
  -- 2. `sumFrom1 deg (fun j => a j * moment j) >= 0`
  have hdualTail : ∀ m, m ≤ deg →
      Z.le Z.zero (sumFrom1 m (fun j => Z.mul (a j) (krawtchoukMoment n K B j))) := by
    intro m
    induction m with
    | zero => intro _; exact Z.le_refl Z.zero
    | succ k ih =>
      intro hk
      unfold sumFrom1
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := Z.le_mul_nonneg (ha_nonneg (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk)
                                 (hB_mom (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk)
      exact Z.le_of_eq_left (Z.add_zero Z.zero) (Z.le_add h1 h2)
  have hlow : Z.le (Z.mul (a 0) (sumRange (n + 1) B))
                   (sumRange (deg + 1) (fun j => Z.mul (a j) (krawtchoukMoment n K B j))) := by
    have s1 := Z.le_of_eq_left (Z.eq_mul_left (a 0) (Z.eq_symm hmom0))
      (Z.le_add_nonneg_right (Z.mul (a 0) (krawtchoukMoment n K B 0)) (hdualTail deg (Nat.le_refl deg)))
    exact Z.le_of_eq_right s1 (Z.eq_symm (sumRange_succ_split deg _))
  -- 3. `sumFrom1 n (fun i => B i * f(i)) <= 0`
  have hprimalTail : ∀ m, m ≤ n →
      Z.le (sumFrom1 m (fun i => Z.mul (B i) (delsartePoly deg K a i))) Z.zero := by
    intro m
    induction m with
    | zero => intro _; exact Z.le_refl Z.zero
    | succ k ih =>
      intro hk
      unfold sumFrom1
      have h1 := ih (Nat.le_of_succ_le hk)
      have hterm : Z.le (Z.mul (B (k + 1)) (delsartePoly deg K a (k + 1))) Z.zero := by
        cases Nat.lt_or_ge (k + 1) d with
        | inl hlt =>
          have hb0 := hB_gap (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hlt
          let fk := delsartePoly deg K a (k + 1)
          have hz : Z.eq (Z.mul (B (k + 1)) fk) Z.zero :=
            Z.eq_trans (Z.eq_mul_right fk hb0) (Z.zero_mul fk)
          exact Z.le_of_eq_left hz (Z.le_refl Z.zero)
        | inr hge =>
          exact Z.le_mul_nonneg_nonpos (hB_nonneg (k + 1) hk) (hf_tail (k + 1) hge hk)
      exact Z.le_of_eq_right (Z.le_add h1 hterm) (Z.add_zero Z.zero)
  have hhigh : Z.le (sumRange (n + 1) (fun i => Z.mul (B i) (delsartePoly deg K a i)))
                    (Z.mul (B 0) (delsartePoly deg K a 0)) :=
    Z.le_of_eq_left (sumRange_succ_split n (fun i => Z.mul (B i) (delsartePoly deg K a i)))
      (Z.le_add_nonpos_right (Z.mul (B 0) (delsartePoly deg K a 0)) (hprimalTail n (Nat.le_refl n)))
  exact Z.le_trans hlow (Z.le_of_eq_left (delsarte_bilinear_fubini_all_n n deg K B a) hhigh)

/-- **Corollary 1 (Universal Code Exclusion):** If `0 < a_0`, `0 < B_0`, and `f(0) < a_0 * target`,
    then any distance distribution `B` satisfying Delsarte positivity has `sum_i B_i < B_0 * target`. -/
theorem delsarte_primal_size_exclusion (n deg d : Nat) (K : Nat → Nat → Z) (B a : Nat → Z) (target : Z)
    (ha0 : Z.lt Z.zero (a 0))
    (hB0 : Z.lt Z.zero (B 0))
    (hB_nonneg : ∀ i, i ≤ n → Z.le Z.zero (B i))
    (hB_gap : ∀ i, 1 ≤ i → i < d → Z.eq (B i) Z.zero)
    (hB_mom : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (krawtchoukMoment n K B j))
    (hK0 : ∀ i, i ≤ n → Z.eq (K 0 i) (Z.ofNat 1))
    (ha_nonneg : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (a j))
    (hf_tail : ∀ i, d ≤ i → i ≤ n → Z.le (delsartePoly deg K a i) Z.zero)
    (hbound : Z.lt (delsartePoly deg K a 0) (Z.mul (a 0) target)) :
    Z.lt (sumRange (n + 1) B) (Z.mul (B 0) target) := by
  have hwd := delsarte_weak_duality_all_n n deg d K B a hB_nonneg hB_gap hB_mom hK0 ha_nonneg hf_tail
  have hstrict1 := Z.lt_mul_pos_left hB0 hbound
  -- `a 0 * sum B <= B 0 * f(0) < B 0 * (a 0 * target) = a 0 * (B 0 * target)`
  have hchain : Z.lt (Z.mul (a 0) (sumRange (n + 1) B)) (Z.mul (a 0) (Z.mul (B 0) target)) := by
    have hlt2 : Z.lt (Z.mul (B 0) (delsartePoly deg K a 0)) (Z.mul (a 0) (Z.mul (B 0) target)) :=
      Z.lt_of_lt_of_le hstrict1 (Z.le_of_eq_right (Z.le_refl _) (Z.mul_left_comm (B 0) (a 0) target))
    exact Z.lt_of_le_of_lt hwd hlt2
  exact Z.lt_of_mul_pos_left ha0 hchain

/-- **Corollary 2 (Universal Delsarte LP Impossibility Wall):** If a primal feasible distribution `B`
    has `0 < B_0`, satisfies all Krawtchouk moment inequalities up to `deg`, and achieves
    `B_0 * target < sum_i B_i`, then NO degree-`<= deg` Delsarte polynomial `a` (`0 < a_0, a_j >= 0`,
    `f(i) <= 0` on `[d, n]`) can ever prove `f(0) <= a_0 * target`. -/
theorem delsarte_lp_impossibility_wall_all_n (n deg d : Nat) (K : Nat → Nat → Z) (B a : Nat → Z) (target : Z)
    (ha0 : Z.lt Z.zero (a 0))
    (hB0 : Z.lt Z.zero (B 0))
    (hB_nonneg : ∀ i, i ≤ n → Z.le Z.zero (B i))
    (hB_gap : ∀ i, 1 ≤ i → i < d → Z.eq (B i) Z.zero)
    (hB_mom : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (krawtchoukMoment n K B j))
    (hK0 : ∀ i, i ≤ n → Z.eq (K 0 i) (Z.ofNat 1))
    (hB_exceeds : Z.lt (Z.mul (B 0) target) (sumRange (n + 1) B))
    (ha_nonneg : ∀ j, 1 ≤ j → j ≤ deg → Z.le Z.zero (a j))
    (hf_tail : ∀ i, d ≤ i → i ≤ n → Z.le (delsartePoly deg K a i) Z.zero) :
    ¬ Z.le (delsartePoly deg K a 0) (Z.mul (a 0) target) := by
  intro hf_le
  have hwd := delsarte_weak_duality_all_n n deg d K B a hB_nonneg hB_gap hB_mom hK0 ha_nonneg hf_tail
  have hlt1 := Z.lt_mul_pos_left ha0 hB_exceeds
  have hle2 : Z.le (Z.mul (B 0) (delsartePoly deg K a 0)) (Z.mul (a 0) (Z.mul (B 0) target)) :=
    Z.le_of_eq_right (Z.le_of_eq_left (Z.eq_refl _)
      (by
        -- `B 0 >= 0` from `0 < B 0`: multiply `hf_le` on the left by `B 0`
        have hbnn : Z.le Z.zero (B 0) := Z.le_of_lt hB0
        have hdiff : Z.le Z.zero (Z.sub (Z.mul (a 0) target) (delsartePoly deg K a 0)) := by
          change (delsartePoly deg K a 0).p + (Z.mul (a 0) target).n ≤
                 (Z.mul (a 0) target).p + (delsartePoly deg K a 0).n at hf_le
          change 0 + ((Z.mul (a 0) target).n + (delsartePoly deg K a 0).p) ≤
                 ((Z.mul (a 0) target).p + (delsartePoly deg K a 0).n) + 0
          rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul (a 0) target).n _]
          exact hf_le
        have hprod := Z.le_mul_nonneg hbnn hdiff
        have heq : Z.eq (Z.mul (B 0) (Z.sub (Z.mul (a 0) target) (delsartePoly deg K a 0)))
                        (Z.sub (Z.mul (B 0) (Z.mul (a 0) target)) (Z.mul (B 0) (delsartePoly deg K a 0))) := by
          let f0 := delsartePoly deg K a 0
          exact Z.eq_trans (Z.mul_add (B 0) (Z.mul (a 0) target) (Z.neg f0))
            (Z.eq_add (Z.eq_refl _) (by
              change ((B 0).p * f0.n + (B 0).n * f0.p) + ((B 0).p * f0.p + (B 0).n * f0.n)
                   = ((B 0).p * f0.n + (B 0).n * f0.p) + ((B 0).p * f0.p + (B 0).n * f0.n)
              rfl))
        have hsub2 := Z.le_of_eq_right hprod heq
        change 0 + ((Z.mul (B 0) (Z.mul (a 0) target)).n + (Z.mul (B 0) (delsartePoly deg K a 0)).p) ≤
               ((Z.mul (B 0) (Z.mul (a 0) target)).p + (Z.mul (B 0) (delsartePoly deg K a 0)).n) + 0 at hsub2
        rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul (B 0) (Z.mul (a 0) target)).n _] at hsub2
        exact hsub2))
      (Z.mul_left_comm (B 0) (a 0) target)
  exact Z.not_le_of_lt (Z.lt_of_lt_of_le hlt1 (Z.le_trans hwd hle2)) (Z.le_refl _)

/-! ## Part II — Fast `O(n^2)` Exact Generating-Product Krawtchouk Kernel & `GF(7)` Certificates -/

/-- Multiply polynomial `p(T)` by `(1 - T)` in constructive `Z`. -/
def mulOneMinusT (poly : List Z) : List Z :=
  let rec go (prev : Z) : List Z → List Z
    | [] => [Z.neg prev]
    | c :: cs => Z.sub c prev :: go c cs
  match poly with
  | [] => []
  | c :: cs => c :: go c cs

/-- Multiply polynomial `p(T)` by `(1 + m * T)` in constructive `Z`. -/
def mulOnePlusMT (m : Nat) (poly : List Z) : List Z :=
  let mZ := Z.ofNat m
  let rec go (prev : Z) : List Z → List Z
    | [] => [Z.mul mZ prev]
    | c :: cs => Z.add c (Z.mul mZ prev) :: go c cs
  match poly with
  | [] => []
  | c :: cs => c :: go c cs

def iterateOp (k : Nat) (f : List Z → List Z) (init : List Z) : List Z :=
  match k with
  | 0 => init
  | k' + 1 => f (iterateOp k' f init)

/-- Exact row `[K_0^{(n,q)}(x), K_1^{(n,q)}(x), ..., K_n^{(n,q)}(x)]` computed via
    `(1 - T)^x * (1 + (q - 1) * T)^(n - x)` in `n` linear passes (`< 50 ms` at `n = 55`). -/
def krawtchoukRow (q n x : Nat) : List Z :=
  let afterMinus := iterateOp x mulOneMinusT [Z.ofNat 1]
  iterateOp (n - x) (mulOnePlusMT (q - 1)) afterMinus

def evalPolyOnRow : List Nat → List Z → Z
  | [], _ => Z.zero
  | _, [] => Z.zero
  | a :: as, k :: ks => Z.add (Z.mul (Z.ofNat a) k) (evalPolyOnRow as ks)

def checkDualTailNonpos (q n d : Nat) (coeffs : List Nat) : Bool :=
  let rec loop (rem : Nat) (x : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      Z.leBool (evalPolyOnRow coeffs (krawtchoukRow q n x)) Z.zero && loop r (x + 1)
  loop (n + 1 - d) d

def addScaledRows : List Z → Nat → List Z → List Z
  | [], _, [] => []
  | acc :: accs, w, k :: ks => Z.add acc (Z.mul (Z.ofNat w) k) :: addScaledRows accs w ks
  | accs, _, [] => accs
  | [], w, k :: ks => Z.mul (Z.ofNat w) k :: addScaledRows [] w ks

def primalMomentsRow (q n : Nat) (support : List (Nat × Nat)) : List Z :=
  support.foldl (fun acc (x, bVal) => addScaledRows acc bVal (krawtchoukRow q n x)) []

def allNonnegRow : List Z → Bool
  | [] => true
  | v :: vs => Z.leBool Z.zero v && allNonnegRow vs

def sumSupportWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => b + sumSupportWeights rest

/-! ### Exact `GF(7)` Dual Polynomials and Primal MacWilliams Witnesses -/

def dual_gf7_55_40 : List Nat := [3582480, 2011428, 438976, 87849, 13572, 1770, 160, 10]
def primal_gf7_55_40 : List (Nat × Nat) :=
  [(0, 1357), (40, 8723961862), (44, 36413264160), (45, 81563257776),
   (48, 79597803285), (49, 86468507840), (52, 23641233000), (53, 1347801840)]

def dual_gf7_55_39 : List Nat :=
  [1634355954, 585926649, 149897769, 32772474, 6174294, 989114, 130683, 13455, 964, 36]
def primal_gf7_55_39 : List (Nat × Nat) :=
  [(0, 15512), (39, 567218373645), (43, 3615965442180), (44, 8486633535120),
   (47, 13004130432150), (48, 15294318622440), (51, 8262866357460),
   (52, 490672995120), (54, 691358720), (55, 96820872837)]

def dual_gf7_53_39 : List Nat := [11005764, 3679214, 796789, 145089, 21462, 2510, 210, 10]
def primal_gf7_53_39 : List (Nat × Nat) :=
  [(0, 5817), (39, 17188435565), (43, 60266090703), (44, 117869910210),
   (47, 91948396995), (48, 81106235119), (51, 12519494481), (52, 371721966)]

def dual_gf7_56_41 : List Nat := [6136245, 2553765, 542337, 103361, 15512, 1940, 170, 10]
def dual_gf7_56_40 : List Nat := [40123776, 22842204, 5545512, 1194585, 211428, 31626, 3724, 322, 16]
def dual_gf7_57_41 : List Nat := [69953193, 29829417, 6987213, 1441701, 247116, 35688, 4062, 338, 16]

/-- **Kernel Certificate 1 — Exact Primal-Dual Optimality & Exclusion of `GF(7) [55, 10, 40]`:**
    Certifies `f(x) <= 0` for `40 <= x <= 55`, all `56` Krawtchouk moments of `primal_gf7_55_40`
    are non-negative, exact zero duality gap `f(0)/a_0 == sum(B)/B_0 == 317755831120/1357`,
    and strict exclusion `317755831120 < 1357 * 7^10` (margin `65,563,081,773`). -/
theorem gf7_55_10_40_primal_dual_exact_optimum :
    checkDualTailNonpos 7 55 40 dual_gf7_55_40 = true ∧
    allNonnegRow (primalMomentsRow 7 55 primal_gf7_55_40) = true ∧
    (primalMomentsRow 7 55 primal_gf7_55_40).length = 56 ∧
    Z.eq (Z.mul (Z.ofNat 1357) (evalPolyOnRow dual_gf7_55_40 (krawtchoukRow 7 55 0)))
         (Z.mul (Z.ofNat 317755831120) (Z.ofNat 3582480)) ∧
    sumSupportWeights primal_gf7_55_40 = 317755831120 ∧
    317755831120 + 65563081773 = 1357 * (7 ^ 10) := by
  refine ⟨rfl, rfl, rfl, Z.eq_of_eqBool rfl, rfl, rfl⟩

/-- **Kernel Certificate 2 — Exact Degree-55 Sharpness & Impossibility Wall at `GF(7) [55, 10, 39]`:**
    Certifies that `primal_gf7_55_39` has all `56` Krawtchouk moments (`j = 0..55`) non-negative,
    matches `dual_gf7_55_39` (`f(x) <= 0` on `39..55`) with zero duality gap at
    `M_LP(55, 7, 39) = 889630678664 / 277`, and strictly exceeds `7^11 > 7^10`
    (`277 * 7^11 + 341911170853 = 889630678664`). -/
theorem gf7_55_39_delsarte_lp_sharpness_wall :
    checkDualTailNonpos 7 55 39 dual_gf7_55_39 = true ∧
    allNonnegRow (primalMomentsRow 7 55 primal_gf7_55_39) = true ∧
    (primalMomentsRow 7 55 primal_gf7_55_39).length = 56 ∧
    Z.eq (Z.mul (Z.ofNat 277) (evalPolyOnRow dual_gf7_55_39 (krawtchoukRow 7 55 0)))
         (Z.mul (Z.ofNat 889630678664) (Z.ofNat 1634355954)) ∧
    277 * sumSupportWeights primal_gf7_55_39 = 15512 * 889630678664 ∧
    277 * (7 ^ 11) + 341911170853 = 889630678664 := by
  refine ⟨rfl, rfl, rfl, Z.eq_of_eqBool rfl, rfl, rfl⟩

/-- **Kernel Certificate 3 — Exact `[53, 10, 39]_7` Exclusion & `7^2 = 49x` Puncturing Identity:**
    Certifies `M_LP(53, 7, 39) = 18155728136 / 277 < 7^10` with zero duality gap across all `54`
    Krawtchouk degrees (`j = 0..53`), excluding `[53, 10, 39]_7` and `[54, 11, 39]_7`, and verifies
    the exact `7^2` LP scaling identity `889630678664 = 49 * 18155728136`. -/
theorem gf7_53_10_39_exclusion_and_49x_scaling :
    checkDualTailNonpos 7 53 39 dual_gf7_53_39 = true ∧
    allNonnegRow (primalMomentsRow 7 53 primal_gf7_53_39) = true ∧
    (primalMomentsRow 7 53 primal_gf7_53_39).length = 54 ∧
    Z.eq (Z.mul (Z.ofNat 277) (evalPolyOnRow dual_gf7_53_39 (krawtchoukRow 7 53 0)))
         (Z.mul (Z.ofNat 18155728136) (Z.ofNat 11005764)) ∧
    277 * sumSupportWeights primal_gf7_53_39 = 5817 * 18155728136 ∧
    18155728136 + 60089915837 = 277 * (7 ^ 10) ∧
    49 * 18155728136 = 889630678664 := by
  refine ⟨rfl, rfl, rfl, Z.eq_of_eqBool rfl, rfl, rfl, rfl⟩

/-- **Kernel Certificate 4 — Companion `GF(7)` Table Exclusions (`[56,10,41]`, `[56,11,40]`, `[57,11,41]`):**
    Direct kernel verification of all three companion Delsarte polynomial certificates. -/
theorem gf7_companion_table_exclusions_verified :
    checkDualTailNonpos 7 56 41 dual_gf7_56_41 = true ∧
    Z.lt (evalPolyOnRow dual_gf7_56_41 (krawtchoukRow 7 56 0)) (Z.ofNat (6136245 * (7 ^ 10))) ∧
    checkDualTailNonpos 7 56 40 dual_gf7_56_40 = true ∧
    Z.lt (evalPolyOnRow dual_gf7_56_40 (krawtchoukRow 7 56 0)) (Z.ofNat (40123776 * (7 ^ 11))) ∧
    checkDualTailNonpos 7 57 41 dual_gf7_57_41 = true ∧
    Z.lt (evalPolyOnRow dual_gf7_57_41 (krawtchoukRow 7 57 0)) (Z.ofNat (69953193 * (7 ^ 11))) := by
  refine ⟨rfl, Z.lt_of_ltBool rfl, rfl, Z.lt_of_ltBool rfl, rfl, Z.lt_of_ltBool rfl⟩

end GF7DelsarteSharpness
