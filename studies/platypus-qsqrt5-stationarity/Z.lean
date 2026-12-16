import Base
namespace Platypus
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def diff : Nat → Nat → Int
  | a, 0 => .ofNat a
  | 0, b+1 => .negSucc b
  | a+1,b+1 => diff a b

def p : Int → Nat | .ofNat a => a | .negSucc _ => 0
def m : Int → Nat | .ofNat _ => 0 | .negSucc b => b+1

theorem balance (a b : Nat) : p (diff a b)+b = m (diff a b)+a := by
  induction a generalizing b with
  | zero => cases b <;> dsimp [diff,p,m] <;> rw [Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact (Nat.zero_add _).symm
    | succ b => exact congrArg Nat.succ (ih b)

theorem unique (a b : Int) (h : p a+m b = m a+p b) : a=b := by
  cases a <;> cases b <;> dsimp [p,m] at h
  · rw [Nat.zero_add] at h; exact congrArg Int.ofNat h
  · exact absurd h (Nat.ne_of_gt (Nat.succ_pos _))
  · exact absurd h.symm (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)))
  · rw [Nat.zero_add] at h; exact congrArg Int.negSucc (Nat.succ.inj h.symm)

theorem diffEq {a b c d : Nat} (h : a+d=b+c) : diff a b = diff c d := by
  apply unique
  apply cancel (c := b+c)
  calc
    _ = p (diff a b)+b+(m (diff c d)+c) := by poly
    _ = m (diff a b)+a+(p (diff c d)+d) := by rw [balance, ← balance c d]
    _ = m (diff a b)+p (diff c d)+(a+d) := by poly
    _ = _ := by rw [h]

def add (a b : Int) := diff (p a+p b) (m a+m b)
def mul (a b : Int) := diff (p a*p b+m a*m b) (p a*m b+m a*p b)
def neg (a : Int) := diff (m a) (p a)
infixl:65 " ⊞ " => add
infixl:70 " ⊠ " => mul

theorem addDiff (a b c d : Nat) : diff a b ⊞ diff c d = diff (a+c) (b+d) := by
  apply diffEq
  calc
    _ = p (diff a b)+b+(p (diff c d)+d) := by poly
    _ = _ := by rw [balance, balance]; poly

theorem rep (a : Int) : diff (p a) (m a) = a := by cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem mulComm (a b : Int) : a ⊠ b = b ⊠ a := by apply diffEq; poly

theorem mulDiffL (a b : Nat) (z : Int) :
    diff a b ⊠ z = diff (a*p z+b*m z) (a*m z+b*p z) := by
  apply diffEq
  calc
    _ = (p (diff a b)+b)*p z+(m (diff a b)+a)*m z := by poly
    _ = (m (diff a b)+a)*p z+(p (diff a b)+b)*m z :=
      congr (congrArg Nat.add (congrArg (· * p z) (balance a b))) (congrArg (· * m z) (balance a b).symm)
    _ = _ := by poly

theorem mulDiff (a b c d : Nat) :
    diff a b ⊠ diff c d = diff (a*c+b*d) (a*d+b*c) := by
  rw [mulDiffL]
  apply diffEq
  calc
    _ = (p (diff c d)+d)*a+(m (diff c d)+c)*b := by poly
    _ = (m (diff c d)+c)*a+(p (diff c d)+d)*b :=
      congr (congrArg Nat.add (congrArg (· * a) (balance c d))) (congrArg (· * b) (balance c d).symm)
    _ = _ := by poly

theorem negDiff (a b : Nat) : neg (diff a b) = diff b a := by
  apply diffEq
  exact (balance a b).symm

macro "signed" : tactic => `(tactic|
  (repeat first | rw [addDiff] | rw [mulDiff] | rw [negDiff]
   apply diffEq
   poly))

theorem za (a b c : Int) : a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by
  rw [← rep a, ← rep b, ← rep c]; signed
theorem zc (a b : Int) : a ⊞ b = b ⊞ a := by apply diffEq; poly
theorem zm (a b c : Int) : a ⊠ b ⊠ c = a ⊠ (b ⊠ c) := by
  rw [← rep a, ← rep b, ← rep c]; signed
theorem zd (a b c : Int) : a ⊠ (b ⊞ c) = a ⊠ b ⊞ a ⊠ c := by
  rw [← rep a, ← rep b, ← rep c]; signed
theorem zn (a : Int) : a ⊞ neg a = 0 := by
  change _ = diff 0 0
  rw [← rep a]; signed
theorem zz (a : Int) : a ⊞ 0 = a := rep a
theorem zo (a : Int) : a ⊠ 1 = a := by
  change a ⊠ diff 1 0 = a
  rw [← rep a]; signed

theorem zr (a b c : Int) : (a ⊞ b) ⊠ c = a ⊠ c ⊞ b ⊠ c := by
  rw [mulComm, zd, mulComm c, mulComm c]
theorem zs (a b c : Int) : a ⊞ (b ⊞ c) = b ⊞ (a ⊞ c) := by
  rw [← za, zc a b, za]
theorem zt (a b c : Int) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by
  rw [← zm, mulComm a b, zm]
theorem zzero (a : Int) : a ⊠ 0 = 0 := by
  change a ⊠ diff 0 0 = diff 0 0
  rw [← rep a]; signed
theorem zneg (a b : Int) : a ⊠ neg b = neg (a ⊠ b) := by
  rw [← rep a, ← rep b]; rw [negDiff, mulDiff, mulDiff, negDiff]
theorem negAdd (a b : Int) : neg (a ⊞ b) = neg a ⊞ neg b := by
  rw [← rep a, ← rep b]; rw [addDiff, negDiff, negDiff, negDiff, addDiff]
theorem negNeg (a : Int) : neg (neg a) = a := by
  rw [← rep a, negDiff, negDiff]
theorem zsub (a b : Int) : a ⊞ neg b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [← zz a, ← zn b, zc b, ← za, h, zc, zz]
  · intro h; rw [h, zn]

def mag : Int → Nat | .ofNat a => a | .negSucc n => n+1
theorem natMul (a b : Nat) : Int.ofNat a ⊠ Int.ofNat b = Int.ofNat (a*b) := by
  change diff (a*b+0*0) (a*0+0*b) = _
  rw [Nat.zero_mul b, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
  exact rep (.ofNat _)
theorem square (a : Int) : a ⊠ a = .ofNat (mag a * mag a) := by
  cases a with
  | ofNat n => exact natMul n n
  | negSucc n =>
    change diff (0*0+(n+1)*(n+1)) (0*(n+1)+(n+1)*0) = _
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    exact rep (.ofNat _)
theorem magZero (a : Int) (h : mag a = 0) : a = 0 := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc n => exact absurd h (Nat.ne_of_gt (Nat.succ_pos n))

theorem regular (a b : Int) (h : a ⊠ b = 0) : a = 0 ∨ b = 0 := by
  have e : (a ⊠ a) ⊠ (b ⊠ b) = 0 := by rw [zm, ← zm a b, h, mulComm 0, zzero, zzero]
  rw [square, square, natMul] at e
  have sq {n : Nat} (k : n*n = 0) : n = 0 := (Nat.mul_eq_zero.mp k).elim id id
  exact (Nat.mul_eq_zero.mp (Int.ofNat_inj.mp e)).imp
    (fun k => magZero a (sq k)) (fun k => magZero b (sq k))

theorem gap {a b : Nat} (h : a ≤ b) : ∃ c, b = a+c := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨c,e⟩ := ih
    exact ⟨c+1,congrArg Nat.succ e⟩

theorem rootLt {a b : Nat} (h : a*a < b*b) : a < b := by
  apply Nat.lt_of_not_ge
  intro e
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul e e))

-- Subtract k times the denominator when d = k²+1.
theorem descent (k a b : Nat) (hk : 0 < k) (hb : 0 < b)
    (h : a*a = (k*k+1)*(b*b)) : False := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    rw [dist, Nat.one_mul, assoc k k, ← assoc k b, ← assoc] at h
    have e : a*a = k*b*(k*b)+b*b := by
      rw [h]; poly
    have lo : k*b < a := rootLt (e ▸ Nat.lt_add_of_pos_right (Nat.mul_pos hb hb))
    obtain ⟨x,hx⟩ := gap (Nat.le_of_lt lo)
    subst a
    have xp := Nat.lt_of_add_lt_add_left (show k*b+0 < k*b+x from lo)
    have f : k*b*x+k*b*x+x*x = b*b := by
      apply cancel (c := k*b*(k*b))
      rw [Nat.add_comm (b*b), ← e]; poly
    have xb : x < b := by
      apply rootLt
      rw [← f]
      exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hk hb) xp) (Nat.le_add_right _ _))
    have kb : k*x < b := by
      apply Nat.lt_of_not_ge
      intro g
      have t : b*b ≤ k*b*x := by
        rw [Nat.mul_comm k b, assoc]
        exact Nat.mul_le_mul_left _ g
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt t
        (f ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hk hb) xp))
          (Nat.le_add_right _ _)))
    obtain ⟨y,hy⟩ := gap (Nat.le_of_lt kb)
    apply ih x xb y xp
    apply cancel (c := k*x*(k*x)+k*x*y+k*x*y)
    rw [dist, Nat.one_mul]
    rw [hy] at f
    calc
      _ = (k*x+y)*(k*x+y) := by poly
      _ = _ := by rw [← f]; poly

theorem irrational {d a b : Nat} (hd : d = 2 ∨ d = 5) (h : a*a = d*(b*b)) :
    a = 0 ∧ b = 0 := by
  cases Nat.eq_zero_or_pos b with
  | inl e =>
    rw [e, Nat.mul_zero] at h
    exact ⟨(Nat.mul_eq_zero.mp h).elim id id,e⟩
  | inr e =>
    cases hd with
    | inl t => subst d; exact False.elim (descent 1 a b (by decide) e h)
    | inr t => subst d; exact False.elim (descent 2 a b (by decide) e h)
