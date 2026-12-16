import Field
namespace Platypus
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 20000
set_option maxHeartbeats 3000000

abbrev G := Q 5
def phi : G := ⟨⟨1,1⟩,n 2⟩
theorem phiSquare : phi *ₖ phi ≈ₖ phi +ₖ rat 1 := rfl
theorem phiInv : inv phi ≈ₖ phi +ₖ opp (rat 1) := rfl
theorem phiNorm : normQ phi ≈ₖ opp (rat 1) := rfl

-- (x,y) represents x+yφ. At exponent zero this uses F_{-1}=1.
abbrev P := Nat × Nat
def step (a : P) : P := (a.2,a.1+a.2)
def cross (a b : P) : P :=
  (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1+a.2*b.2)
def fibPair : Nat → P
  | 0 => (1,0)
  | k+1 => step (fibPair k)
def fib (k : Nat) := (fibPair k).2
def lucas (k : Nat) := (fibPair k).1+(fibPair k).1+(fibPair k).2
def evalP (a : P) : G := ⟨⟨.ofNat (a.1+a.1+a.2),.ofNat a.2⟩,n 2⟩
def phiPow : Nat → G
  | 0 => rat 1
  | k+1 => phiPow k *ₖ phi

theorem fibRec (k : Nat) : fib (k+2) = fib k + fib (k+1) := rfl
theorem crossStep (a b : P) : cross a (step b) = step (cross a b) := by
  apply Prod.ext <;> dsimp only [cross,step] <;> poly
theorem powerAdd (i j : Nat) : fibPair (i+j) = cross (fibPair i) (fibPair j) := by
  induction j with
  | zero =>
    change fibPair i = cross (fibPair i) (1,0)
    apply Prod.ext <;> dsimp only [cross] <;> rw [Nat.mul_zero,Nat.mul_one] <;>
      first | rfl | rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero]
  | succ j ih => rw [Nat.add_succ,fibPair,ih]; exact (crossStep _ _).symm

theorem natAdd (a b : Nat) : Int.ofNat a ⊞ Int.ofNat b = Int.ofNat (a+b) :=
  rep (.ofNat (a+b))
theorem natBar (a : Nat) : neg (.ofNat a) ⊞ .ofNat a = 0 := by rw [zc,zn]

macro "natural" : tactic => `(tactic|
  (apply ext <;> dsimp only [times,plus,n,phi,evalP,step] <;>
   simp only [show (0:Int) = Int.ofNat 0 from rfl,show (1:Int) = Int.ofNat 1 from rfl,
     natAdd,natMul] <;> apply congrArg Int.ofNat <;>
   (simp only [show (2:Nat) = 1+1 from rfl, show (5:Nat) = 1+1+1+1+1 from rfl] <;> poly)))

theorem evalStep (a : P) : evalP a *ₖ phi ≈ₖ evalP (step a) := by
  unfold eqv; dsimp only [prodQ,evalP,phi]; natural
theorem powerPair (k : Nat) : phiPow k ≈ₖ evalP (fibPair k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply eqTrans (Or.inr rfl) (b := evalP (fibPair k) *ₖ phi)
    · intro h; exact Nat.ne_of_gt (Nat.succ_pos 3)
        (Int.ofNat_inj.mp (show Int.ofNat 4 = Int.ofNat 0 from congrArg A.x h))
    · exact productCongr ih (eqRefl phi)
    · exact evalStep _
theorem fibonacciPower (k : Nat) :
    phiPow k ≈ₖ rat (fib k) *ₖ phi +ₖ rat (fibPair k).1 := by
  apply eqTrans (Or.inr rfl) _ (powerPair k)
  · unfold eqv; dsimp only [fib,rat,prodQ,sum,evalP,phi]; natural
  · intro h; exact Nat.ne_of_gt (Nat.succ_pos 1)
      (Int.ofNat_inj.mp (show Int.ofNat 2 = Int.ofNat 0 from congrArg A.x h))

theorem lucasTrace (k : Nat) : evalP (fibPair k) +ₖ conjQ (evalP (fibPair k)) ≈ₖ rat (lucas k) := by
  unfold eqv
  dsimp only [sum,conjQ,evalP,rat,lucas]
  rw [mo,show bar (n 2 : A 5) = n 2 from rfl,← rd]
  generalize (fibPair k).1+(fibPair k).1+(fibPair k).2 = a
  generalize (fibPair k).2 = b
  have h : (A.mk (.ofNat a) (.ofNat b) : A 5) +ₐ bar ⟨.ofNat a,.ofNat b⟩ = n (a+a) :=
    ext (natAdd _ _) (zn _)
  rw [h]; natural

def parity : Nat → Int
  | 0 => 1
  | k+1 => neg (parity k)
def determinant (a : P) := diff ((a.1+a.2)*a.1) (a.2*a.2)
theorem detStep (a : P) : determinant (step a) = neg (determinant a) := by
  unfold determinant; rw [negDiff]; apply diffEq; dsimp only [step]; poly
theorem cassini (k : Nat) : diff (fib (k+1)*(fibPair k).1) (fib k*fib k) = parity k := by
  change determinant (fibPair k) = parity k
  induction k with
  | zero => rfl
  | succ k ih => rw [fibPair,detStep,ih,parity]

-- Compare 2L and L_k+F_k√5 by squaring only nonnegative differences.
def bracket (a : P) (l h : Nat) :=
  let t := a.1+a.1+a.2
  let s := 5*a.2*a.2
  (2*l < t ∨ (2*l-t)*(2*l-t) < s) ∧ t < 2*h ∧ s < (2*h-t)*(2*h-t)
instance (a : P) (l h : Nat) : Decidable (bracket a l h) := by unfold bracket; infer_instance
theorem smallBound : bracket (fibPair 13) (2^9) (2^10) := by decide
theorem largeBound : bracket (fibPair 10000) (2^6942) (2^6943) := by
  rw [powerAdd 5000 5000,powerAdd 2500 2500,powerAdd 1250 1250,
    powerAdd 625 625,powerAdd 624 1,powerAdd 312 312,powerAdd 156 156,
    powerAdd 78 78,powerAdd 39 39,powerAdd 38 1,powerAdd 19 19,
    powerAdd 18 1,powerAdd 9 9]
  decide
