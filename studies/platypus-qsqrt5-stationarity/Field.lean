import Ring
namespace Platypus
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

variable {d : Nat}
macro "sortA" : conv => `(conv| simp only [md,rd,mo,mz,az,ma,ms,mc,aa,aswap,ac])
macro "ringA" : tactic => `(tactic|
  (conv => lhs; sortA
   all_goals conv => rhs; sortA))

-- Fraction arithmetic. Validity is separate so closed division computes directly.
structure Q (d : Nat) where
  top : A d
  bot : A d

def valid (a : Q d) := a.bot ≠ n 0
def eqv (a b : Q d) := a.top *ₐ b.bot = b.top *ₐ a.bot
def rat (k : Nat) : Q d := ⟨n k,n 1⟩
def surd : Q d := ⟨root,n 1⟩
def inv (a : Q d) : Q d := ⟨a.bot,a.top⟩
def opp (a : Q d) : Q d := ⟨minus a.top,a.bot⟩
def conjQ (a : Q d) : Q d := ⟨bar a.top,bar a.bot⟩
def sum (a b : Q d) : Q d := ⟨a.top *ₐ b.bot +ₐ b.top *ₐ a.bot,a.bot *ₐ b.bot⟩
def prodQ (a b : Q d) : Q d := ⟨a.top *ₐ b.top,a.bot *ₐ b.bot⟩
infixl:65 " +ₖ " => sum
infixl:70 " *ₖ " => prodQ
infix:50 " ≈ₖ " => eqv
def normQ (a : Q d) := a *ₖ conjQ a

theorem validProduct (hd : Good d) {a b : Q d} (ha : valid a) (hb : valid b) :
    valid (a *ₖ b) := fun h => (domain hd _ _ h).elim ha hb
theorem validSum (hd : Good d) {a b : Q d} (ha : valid a) (hb : valid b) :
    valid (a +ₖ b) := validProduct hd ha hb
theorem validRat (k : Nat) : valid (rat k : Q d) := by
  intro h; exact Nat.ne_of_gt (Nat.succ_pos 0) (Int.ofNat_inj.mp (congrArg A.x h))

theorem eqRefl (a : Q d) : a ≈ₖ a := rfl
theorem eqSym {a b : Q d} (h : a ≈ₖ b) : b ≈ₖ a := Eq.symm h
theorem eqTrans (hd : Good d) {a b c : Q d} (hb : valid b)
    (h : a ≈ₖ b) (g : b ≈ₖ c) : a ≈ₖ c := by
  apply cancelMul hd hb
  unfold eqv at *
  rw [ma,mc c.bot,← ma,h,ma,mc a.bot,← ma,g]; ringA

theorem productCongr {a b c e : Q d} (h : a ≈ₖ b) (g : c ≈ₖ e) :
    a *ₖ c ≈ₖ b *ₖ e := by
  unfold eqv at *
  dsimp only [prodQ]
  calc
    _ = a.top *ₐ b.bot *ₐ (c.top *ₐ e.bot) := by ringA
    _ = _ := by rw [h,g]; ringA

theorem sumCongr {a b c e : Q d} (h : a ≈ₖ b) (g : c ≈ₖ e) :
    a +ₖ c ≈ₖ b +ₖ e := by
  unfold eqv at *
  dsimp only [sum]
  calc
    _ = a.top *ₐ b.bot *ₐ (c.bot *ₐ e.bot) +ₐ c.top *ₐ e.bot *ₐ (a.bot *ₐ b.bot) := by ringA
    _ = _ := by rw [h,g]; ringA

macro "frac" : tactic => `(tactic|
  (unfold eqv
   dsimp only [sum,prodQ,rat,inv,opp,conjQ,normQ]
   ringA))

theorem plusAssoc (a b c : Q d) : a +ₖ b +ₖ c ≈ₖ a +ₖ (b +ₖ c) := by frac
theorem plusComm (a b : Q d) : a +ₖ b ≈ₖ b +ₖ a := by frac
theorem timesAssoc (a b c : Q d) : a *ₖ b *ₖ c ≈ₖ a *ₖ (b *ₖ c) := by frac
theorem timesComm (a b : Q d) : a *ₖ b ≈ₖ b *ₖ a := by frac
theorem distribute (a b c : Q d) : a *ₖ (b +ₖ c) ≈ₖ a *ₖ b +ₖ a *ₖ c := by frac
theorem oneTimes (a : Q d) : a *ₖ rat 1 ≈ₖ a := by
  unfold eqv; dsimp only [prodQ,rat]; rw [mo,mo]
theorem plusZero (a : Q d) : a +ₖ rat 0 ≈ₖ a := by
  unfold eqv; dsimp only [sum,rat]; rw [mo,mc (n 0),mz,az,mo]
theorem plusOpp (a : Q d) : a +ₖ opp a ≈ₖ rat 0 := by
  unfold eqv; dsimp only [sum,opp,rat]
  rw [mo,mc (minus _),mn,mc a.bot,an,mc (n 0),mz]
theorem validInv {a : Q d} (h : ¬ a ≈ₖ rat 0) : valid (inv a) := by
  intro e; apply h
  unfold eqv; dsimp only [rat]; rw [show a.top = n 0 from e,mc (n 0),mz,mc (n 0),mz]
theorem inverse (a : Q d) (h : ¬ a ≈ₖ rat 0) :
    valid (inv a) ∧ a *ₖ inv a ≈ₖ rat 1 := by
  refine ⟨validInv h, ?_⟩
  unfold eqv; dsimp only [prodQ,inv,rat]; rw [mo,mc (n 1),mo,mc]
theorem normProduct (a b : Q d) : normQ (a *ₖ b) ≈ₖ normQ a *ₖ normQ b := by
  unfold eqv; dsimp only [normQ,prodQ,conjQ]; rw [bm,bm]; ringA
theorem rationalize (a : Q d) :
    a ≈ₖ ⟨a.top *ₐ bar a.bot, emb (norm a.bot)⟩ := by
  unfold eqv; dsimp; rw [← normBar]; ringA
theorem coordinates (x y : A d) (i j : Int) :
    (Q.mk x (emb i) ≈ₖ Q.mk y (emb j)) ↔
    x.x ⊠ j = y.x ⊠ i ∧ x.y ⊠ j = y.y ⊠ i := by
  have f (a : A d) (k : Int) : a *ₐ emb k = ⟨a.x ⊠ k,a.y ⊠ k⟩ := by
    unfold emb; pair
  unfold eqv; dsimp; rw [f,f]
  exact ⟨fun h => ⟨congrArg A.x h,congrArg A.y h⟩,fun h => ext h.1 h.2⟩
