import Field
namespace Platypus
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

abbrev B := Fin 3
abbrev E := Fin 2
abbrev S := A 2
local instance (priority := high) : OfNat B 0 := ⟨⟨0,by decide⟩⟩
local instance (priority := high) : OfNat B 1 := ⟨⟨1,by decide⟩⟩
local instance (priority := high) : OfNat B 2 := ⟨⟨2,by decide⟩⟩
local instance (priority := high) : OfNat E 0 := ⟨⟨0,by decide⟩⟩
local instance (priority := high) : OfNat E 1 := ⟨⟨1,by decide⟩⟩

-- Store √2 V so the entries are integral. All amplitudes are real.
def w (i : B) (e : E) (j : B) : S :=
  if j.val == 0 && i.val == e.val then n 1
  else if i.val == 2 && j.val == e.val+1 then root
  else n 0
def kraus (e : E) (i j : B) : Q 2 := ⟨w i e j,root⟩
def sumB (f : B → S) := f 0 +ₐ f 1 +ₐ f 2
def sumE (f : E → S) := f 0 +ₐ f 1
def rows (f : B → E → S) := sumB fun i => sumE (f i)
def delta (i j : B) : S := if i=j then n 1 else n 0
def gram (i j : B) := rows fun b e => w b e i *ₐ w b e j
def block (e : E) (i j : B) := sumB fun b => w b e i *ₐ w b e j

theorem three (P : B → Prop) (a : P 0) (b : P 1) (c : P 2) (i : B) : P i := by
  obtain ⟨k,h⟩ := i
  cases k with
  | zero => exact a
  | succ k =>
  cases k with
  | zero => exact b
  | succ k =>
  cases k with
  | zero => exact c
  | succ k =>
  exact False.elim (Nat.lt_irrefl 3
      (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))
theorem two (P : E → Prop) (a : P 0) (b : P 1) (i : E) : P i := by
  obtain ⟨k,h⟩ := i
  cases k with
  | zero => exact a
  | succ k =>
  cases k with
  | zero => exact b
  | succ k =>
  exact False.elim (Nat.lt_irrefl 2
      (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) h))

theorem stinespring : ∀ i j, gram i j = n 2 *ₐ delta i j := by
  apply three <;> apply three <;> rfl
theorem completeness : ∀ i j, block 0 i j +ₐ block 1 i j = n 2 *ₐ delta i j := by
  apply three <;> apply three <;> rfl
theorem scaleSquare : (root : S) *ₐ root = n 2 := rfl

def tensorGram (i j k l : B) := rows fun b e => rows fun c f =>
  (w b e i *ₐ w c f k) *ₐ (w b e j *ₐ w c f l)
theorem rowsLeft (a : S) (f : B → E → S) :
    rows (fun i e => a *ₐ f i e) = a *ₐ rows f := by
  unfold rows sumB sumE; rw [md,md,md,md,md]
theorem rowsCongr {f g : B → E → S} (h : ∀ i e, f i e = g i e) : rows f = rows g := by
  dsimp only [rows,sumB,sumE]
  rw [h,h,h,h,h,h]
theorem tensorFactor (i j k l : B) : tensorGram i j k l = gram i j *ₐ gram k l := by
  have inner (b : B) (e : E) : rows (fun c f =>
      (w b e i *ₐ w c f k) *ₐ (w b e j *ₐ w c f l)) =
      gram k l *ₐ (w b e i *ₐ w b e j) := by
    rw [mc (gram _ _)]
    unfold gram
    rw [← rowsLeft]
    have h (a b c d : S) : a *ₐ b *ₐ (c *ₐ d) = a *ₐ c *ₐ (b *ₐ d) := by ringA
    apply rowsCongr; intro c f; exact h _ _ _ _
  unfold tensorGram
  rw [mc (gram i j)]
  unfold gram
  rw [← rowsLeft]
  exact rowsCongr inner
theorem tensorIsometry (i j k l : B) :
    tensorGram i j k l = n 4 *ₐ (delta i j *ₐ delta k l) := by
  rw [tensorFactor,stinespring,stinespring,show (n 4:S) = n 2 *ₐ n 2 from rfl]; ringA

-- Input weights have a common denominator D. Output denominators are 2D.
def contract (p q r : S) (b c : B) (e f : E) :=
  (w b e 0 *ₐ w c f 0) *ₐ p +ₐ (w b e 1 *ₐ w c f 1) *ₐ q +ₐ
    (w b e 2 *ₐ w c f 2) *ₐ r
def out (p q r : S) (i j : B) := sumE fun e => contract p q r i j e e
def env (p q r : S) (i j : E) := sumB fun b => contract p q r b b i j
def diagB (p q r : S) (i j : B) : S :=
  match i.val,j.val with
  | 0,0 => p
  | 1,1 => q
  | 2,2 => r
  | _,_ => n 0
def diagE (p q : S) (i j : E) : S :=
  match i.val,j.val with
  | 0,0 => p
  | 1,1 => q
  | _,_ => n 0
theorem leftZero (x : S) : n 0 *ₐ x = n 0 := by rw [mc,mz]
theorem leftOne (x : S) : n 1 *ₐ x = x := by rw [mc,mo]
theorem leftAdd (x : S) : n 0 +ₐ x = x := by rw [ac,az]
theorem w000 : w 0 0 0 = n 1 := rfl
theorem w001 : w 0 0 1 = n 0 := rfl
theorem w002 : w 0 0 2 = n 0 := rfl
theorem w010 : w 0 1 0 = n 0 := rfl
theorem w011 : w 0 1 1 = n 0 := rfl
theorem w012 : w 0 1 2 = n 0 := rfl
theorem w100 : w 1 0 0 = n 0 := rfl
theorem w101 : w 1 0 1 = n 0 := rfl
theorem w102 : w 1 0 2 = n 0 := rfl
theorem w110 : w 1 1 0 = n 1 := rfl
theorem w111 : w 1 1 1 = n 0 := rfl
theorem w112 : w 1 1 2 = n 0 := rfl
theorem w200 : w 2 0 0 = n 0 := rfl
theorem w201 : w 2 0 1 = root := rfl
theorem w202 : w 2 0 2 = n 0 := rfl
theorem w210 : w 2 1 0 = n 0 := rfl
theorem w211 : w 2 1 1 = n 0 := rfl
theorem w212 : w 2 1 2 = root := rfl
macro "reduceChannel" : tactic => `(tactic|
  (dsimp only [out,env,sumE,sumB,contract,diagB,diagE,w000,w001,w002,w010,w011,w012,w100,w101,w102,w110,w111,w112,w200,w201,w202,w210,w211,w212]
   conv => lhs; simp only [scaleSquare,mz,mo,leftZero,leftOne,az,leftAdd]
   all_goals try rw [md]
   all_goals rfl))
theorem output (p q r : S) : ∀ i j, out p q r i j = diagB p p (n 2 *ₐ (q +ₐ r)) i j := by
  apply three <;> apply three <;> reduceChannel
theorem complement (p q r : S) : ∀ i j,
    env p q r i j = diagE (p +ₐ n 2 *ₐ q) (p +ₐ n 2 *ₐ r) i j := by
  apply two <;> apply two <;> reduceChannel

theorem twice (p : S) : n 2 *ₐ p = p +ₐ p := by
  rw [show (n 2:S) = n 1 +ₐ n 1 from rfl,rd,leftOne]
theorem normalizedOutput (p q r D : S) (h : p +ₐ q +ₐ r = D) (i j : B) :
    out p q r i j = diagB p p (n 2 *ₐ (D +ₐ minus p)) i j := by
  rw [output,← h,aa p q,ac p (q +ₐ r),aa (q +ₐ r),an,az]
theorem traceOutput (p q r D : S) (h : p +ₐ q +ₐ r = D) :
    sumB (fun i => out p q r i i) = n 2 *ₐ D := by
  dsimp only [sumB]; rw [output,output,output,← h,aa p q,md (n 2) p,twice p]; rfl
theorem traceComplement (p q r D : S) (h : p +ₐ q +ₐ r = D) :
    sumE (fun i => env p q r i i) = n 2 *ₐ D := by
  dsimp only [sumE]; rw [complement,complement,← h,twice (p +ₐ q +ₐ r)]
  change p +ₐ n 2 *ₐ q +ₐ (p +ₐ n 2 *ₐ r) = _
  rw [twice,twice]; ringA
