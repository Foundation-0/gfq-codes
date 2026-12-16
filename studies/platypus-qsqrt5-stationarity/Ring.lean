import Z
namespace Platypus
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

theorem negMul (x y : Int) : neg x ⊠ y = neg (x ⊠ y) := by
  rw [mulComm, zneg, mulComm]
theorem zeroZ (x : Int) : 0 ⊠ x = 0 := by rw [mulComm, zzero]
theorem zeroA (x : Int) : 0 ⊞ x = x := by rw [zc, zz]
theorem oneZ (x : Int) : 1 ⊠ x = x := by rw [mulComm, zo]

macro "zsort" : conv => `(conv| simp only [zd,zr,zneg,negMul,negAdd,negNeg,zzero,
  zeroZ,zeroA,zz,zo,oneZ,zm,zt,mulComm,za,zs,zc])
macro "zpoly" : tactic => `(tactic|
  (conv => lhs; zsort
   all_goals conv => rhs; zsort))

structure A (d : Nat) where
  x : Int
  y : Int
variable {d : Nat}
def n (k : Nat) : A d := ⟨.ofNat k,0⟩
def root : A d := ⟨0,1⟩
def bar (a : A d) : A d := ⟨a.x,neg a.y⟩
def minus (a : A d) : A d := ⟨neg a.x,neg a.y⟩
def plus (a b : A d) : A d := ⟨a.x ⊞ b.x,a.y ⊞ b.y⟩
def times (a b : A d) : A d :=
  ⟨a.x ⊠ b.x ⊞ Int.ofNat d ⊠ (a.y ⊠ b.y),a.x ⊠ b.y ⊞ a.y ⊠ b.x⟩
infixl:65 " +ₐ " => plus
infixl:70 " *ₐ " => times

theorem ext {a b : A d} (x : a.x=b.x) (y : a.y=b.y) : a=b := by
  cases a; cases b; cases x; cases y; rfl
macro "pair" : tactic => `(tactic|
  (apply ext <;> dsimp only [plus,times,bar,minus] <;> zpoly))
theorem ac (a b : A d) : a +ₐ b = b +ₐ a := by pair
theorem aa (a b c : A d) : a +ₐ b +ₐ c = a +ₐ (b +ₐ c) := by pair
theorem mc (a b : A d) : a *ₐ b = b *ₐ a := by pair
theorem ma (a b c : A d) : a *ₐ b *ₐ c = a *ₐ (b *ₐ c) := by pair
theorem md (a b c : A d) : a *ₐ (b +ₐ c) = a *ₐ b +ₐ a *ₐ c := by pair
theorem mn (a b : A d) : a *ₐ minus b = minus (a *ₐ b) := by pair
theorem bm (a b : A d) : bar (a *ₐ b) = bar a *ₐ bar b := by pair
theorem ba (a b : A d) : bar (a +ₐ b) = bar a +ₐ bar b := by pair
theorem bb (a : A d) : bar (bar a) = a := ext rfl (negNeg _)
theorem az (a : A d) : a +ₐ n 0 = a := ext (zz _) (zz _)
theorem an (a : A d) : a +ₐ minus a = n 0 := ext (zn _) (zn _)
theorem mz (a : A d) : a *ₐ n 0 = n 0 := by
  change a *ₐ ⟨0,0⟩ = ⟨0,0⟩
  pair
theorem mo (a : A d) : a *ₐ n 1 = a := by
  change a *ₐ ⟨1,0⟩ = a
  pair

theorem rd (a b c : A d) : (a +ₐ b) *ₐ c = a *ₐ c +ₐ b *ₐ c := by
  rw [mc, md, mc c, mc c]
theorem ms (a b c : A d) : a *ₐ (b *ₐ c) = b *ₐ (a *ₐ c) := by
  rw [← ma, mc a b, ma]
theorem aswap (a b c : A d) : a +ₐ (b +ₐ c) = b +ₐ (a +ₐ c) := by
  rw [← aa, ac a b, aa]
theorem subZero (a b : A d) : a +ₐ minus b = n 0 ↔ a=b := by
  constructor
  · intro h; rw [← az a, ← an b, ac b, ← aa, h, ac, az]
  · intro h; rw [h, an]
theorem cancelAdd {a b c : A d} (h : a +ₐ c = b +ₐ c) : a=b := by
  have e := congrArg (· +ₐ minus c) h
  rw [aa, aa, an, az, az] at e
  exact e

def emb (i : Int) : A d := ⟨i,0⟩
def norm (a : A d) := a.x ⊠ a.x ⊞ neg (Int.ofNat d ⊠ (a.y ⊠ a.y))
theorem normBar (a : A d) : a *ₐ bar a = emb (norm a) := by
  apply ext
  · dsimp only [times,bar,emb,norm]; rw [zneg,zneg]
  · dsimp only [times,bar,emb]; rw [zneg,mulComm a.y,zc,zn]
theorem embMul (i j : Int) : (emb i : A d) *ₐ emb j = emb (i ⊠ j) := by
  unfold emb; pair
theorem normMul (a b : A d) : norm (a *ₐ b) = norm a ⊠ norm b := by
  have h : emb (norm (a *ₐ b)) = (emb (norm a) : A d) *ₐ emb (norm b) := by
    rw [← normBar, ← normBar, ← normBar, bm, ma, ms b, ← ma]
  rw [embMul] at h
  exact congrArg A.x h

def Good (d : Nat) := d=2 ∨ d=5
theorem normZero (hd : Good d) (a : A d) (h : norm a = 0) : a = n 0 := by
  have e := (zsub _ _).mp h
  rw [square,square,natMul] at e
  obtain ⟨x,y⟩ := irrational hd (Int.ofNat_inj.mp e)
  exact ext (magZero _ x) (magZero _ y)

theorem domain (hd : Good d) (a b : A d) (h : a *ₐ b = n 0) : a=n 0 ∨ b=n 0 := by
  have e := normMul a b
  rw [h] at e
  have z : norm (n 0 : A d) = 0 := by
    change (0 : Int) ⊠ 0 ⊞ neg (Int.ofNat d ⊠ (0 ⊠ 0)) = 0
    rw [zzero, zzero]; rfl
  exact (regular _ _ (e.symm.trans z)).imp (normZero hd _) (normZero hd _)

theorem cancelMul (hd : Good d) {a b c : A d} (hc : c ≠ n 0)
    (h : a *ₐ c = b *ₐ c) : a=b := by
  apply (subZero _ _).mp
  have e : c *ₐ (a +ₐ minus b) = n 0 := by
    rw [md,mn,mc c,mc c,h,an]
  exact (domain hd _ _ e).elim (fun z => False.elim (hc z)) id
