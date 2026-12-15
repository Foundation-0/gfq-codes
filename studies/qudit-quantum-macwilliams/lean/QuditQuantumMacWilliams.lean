import Init

/- Integer arithmetic from natural differences. Keep the dependency audit
   independent of extensionality, including in the normaliser below. -/
namespace Qudit
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

abbrev P := Int.ofNat
abbrev N := Int.negOfNat
abbrev F := Int.subNatNat

theorem fp (a : Nat) : F a 0 = P a := by
  unfold F Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem fn (a : Nat) : F 0 a = N a := by cases a <;> rfl

theorem fs (a b : Nat) : F (a+1) (b+1) = F a b := by
  unfold F Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem fc (a b c : Nat) : F (a+c) (b+c) = F a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (fs _ _).trans ih

theorem ac (a b : Int) : a+b = b+a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg P (Nat.add_comm x y)
    | negSucc => rfl
  | negSucc x =>
    cases b with
    | ofNat => rfl
    | negSucc y => exact congrArg (fun t => Int.negSucc t.succ) (Nat.add_comm x y)

theorem za (a : Int) : 0+a = a := (ac _ _).trans (Int.add_zero _)

theorem pn (a b : Nat) : P a + N b = F a b := by
  cases b with
  | zero => exact (Int.add_zero _).trans (fp a).symm
  | succ => rfl

theorem nn (a b : Nat) : N a + N b = N (a+b) := by
  cases a with
  | zero => rw [Nat.zero_add]; exact za _
  | succ a =>
    cases b with
    | zero => exact Int.add_zero _
    | succ b => change Int.negSucc (a+b).succ = Int.negSucc (a.succ+b)
                rw [Nat.succ_add]

theorem pf (a b c : Nat) : P a + F b c = F (a+b) c := by
  induction b generalizing c with
  | zero => rw [fn]; exact pn _ _
  | succ b ih =>
    cases c with
    | zero => rw [fp, fp]; rfl
    | succ c => rw [fs, ih]; exact (fs _ _).symm

theorem nf (a b c : Nat) : N a + F b c = F b (a+c) := by
  induction c generalizing b with
  | zero => rw [fp, ac, pn]; rfl
  | succ c ih =>
    cases b with
    | zero => rw [fn, fn, nn]
    | succ b => rw [fs, ih]; exact (fs _ _).symm

theorem ff (a b c d : Nat) : F a b + F c d = F (a+c) (b+d) := by
  induction a generalizing b with
  | zero => rw [fn, nf, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => rw [fp, pf, Nat.zero_add]
    | succ b => rw [fs, ih, Nat.succ_add, Nat.succ_add, fs]

theorem rep (a : Int) : ∃ x y, a = F x y := by
  cases a with
  | ofNat x => exact ⟨x,0,(fp x).symm⟩
  | negSucc x => exact ⟨0,x+1,(fn (x+1)).symm⟩

theorem aa (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := rep x
  obtain ⟨c,d,rfl⟩ := rep y
  obtain ⟨e,f,rfl⟩ := rep z
  rw [ff, ff, ff, ff, Nat.add_assoc, Nat.add_assoc]

theorem an (x : Int) : x + -x = 0 := by
  have h (a : Nat) : P a + N a = 0 := (pn a a).trans (by
    have t := fc 0 0 a
    rw [Nat.zero_add] at t
    exact t)
  cases x with
  | ofNat a => exact h a
  | negSucc a => exact (ac _ _).trans (h (a+1))

theorem mc (a b : Int) : a*b = b*a := by
  cases a <;> cases b
  · exact congrArg P (Nat.mul_comm _ _)
  · exact congrArg N (Nat.mul_comm _ _)
  · exact congrArg N (Nat.mul_comm _ _)
  · exact congrArg P (Nat.mul_comm _ _)

theorem pmn (a b : Nat) : P a * N b = N (a*b) := by cases b <;> rfl
theorem nmn (a b : Nat) : N a * N b = P (a*b) := by
  cases a with
  | zero => rw [Nat.zero_mul, mc]; exact Int.mul_zero _
  | succ a => cases b <;> rfl

theorem pmf (a b c : Nat) : P a * F b c = F (a*b) (a*c) := by
  induction b generalizing c with
  | zero => rw [fn, pmn]; exact (fn _).symm
  | succ b ih =>
    cases c with
    | zero => rw [fp]; exact (fp _).symm
    | succ c => rw [fs, ih, Nat.mul_succ, Nat.mul_succ, fc]

theorem nmf (a b c : Nat) : N a * F b c = F (a*c) (a*b) := by
  induction b generalizing c with
  | zero => rw [fn, nmn]; exact (fp _).symm
  | succ b ih =>
    cases c with
    | zero => rw [fp, mc, pmn, Nat.mul_comm]; exact (fn _).symm
    | succ c => rw [fs, ih, Nat.mul_succ, Nat.mul_succ, fc]

theorem ma (x y z : Int) : x*(y+z) = x*y+x*z := by
  obtain ⟨c,d,rfl⟩ := rep y
  obtain ⟨e,f,rfl⟩ := rep z
  rw [ff]
  cases x with
  | ofNat a => rw [pmf, pmf, pmf, ff, Nat.mul_add, Nat.mul_add]
  | negSucc a =>
    change N (a+1) * _ = N (a+1) * _ + N (a+1) * _
    rw [nmf, nmf, nmf, ff, Nat.mul_add, Nat.mul_add]

theorem am (x y z : Int) : (x+y)*z = x*z+y*z := by
  rw [mc, ma, mc z x, mc z y]

theorem na (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem mm (x y z : Int) : x*y*z = x*(y*z) := by
  have p (a b : Nat) : P a * P b = P (a*b) := rfl
  have m (a b : Nat) : N a * P b = N (a*b) := by rw [mc, pmn, Nat.mul_comm]
  have r (a : Int) : ∃ i, a = P i ∨ a = N i := by
    cases a with
    | ofNat a => exact ⟨a,.inl rfl⟩
    | negSucc a => exact ⟨a+1,.inr rfl⟩
  obtain ⟨a,ha⟩ := r x
  obtain ⟨b,hb⟩ := r y
  obtain ⟨c,hc⟩ := r z
  cases ha <;> cases hb <;> cases hc <;> subst x y z <;>
    repeat first | rw [p] | rw [m] | rw [pmn] | rw [nmn] | rw [na]
theorem evenGo (n fuel : Nat) (h : 2*n < fuel) : Nat.modCore.go 2 (by decide) fuel (2*n) h = 0 := by
  induction n generalizing fuel with
  | zero => cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ => rfl
  | succ n ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ f =>
      have h' : 2*n < f := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) h)
      exact ih f h'
theorem even (n : Nat) : (2*n)%2=0 := by
  cases n with
  | zero => rfl
  | succ n => with_unfolding_all exact evenGo (n+1) _ (Nat.le_refl _)

theorem square (D : Int) : D^2 = D*D := by
  cases D with
  | ofNat n => exact congrArg P (by change 1*n*n = n*n; rw [Nat.one_mul])
  | negSucc n => exact congrArg P (by change 1*n.succ*n.succ = n.succ*n.succ; rw [Nat.one_mul])

theorem evenStep (D : Int) (n : Nat) : D^(2*(n+1)) = D^(2*n)*(D*D) := by
  have h (a : Nat) : a^(2*(n+1)) = a^(2*n)*(a*a) := na _ _ _
  cases D with
  | ofNat a => exact congrArg P (h a)
  | negSucc a =>
    have t (m : Nat) : (Int.negSucc a)^(2*m) = P (a.succ^(2*m)) := by
      change (if 2*m%2=0 then P (a.succ^(2*m)) else -P (a.succ^(2*m))) = _
      rw [ite_eq_left (even m)]
    rw [t, t]
    exact congrArg P (h a.succ)

theorem minus (x : Int) : (-1)*x = -x := by
  have h : (-1)*x+x = 0 := by
    calc
      _ = (-1)*x+1*x := congrArg ((-1)*x+·) (Int.one_mul x).symm
      _ = _ := by rw [← am, show (-1:Int)+1 = 0 from rfl, mc, Int.mul_zero]
  exact (Int.add_zero _).symm.trans ((congrArg ((-1)*x+·) (an x).symm).trans
    (by rw [← aa, h, za]))

/- Sparse polynomial evaluator. A key lists variable indices with repetition.
   Matching keys are collected during addition. -/
abbrev Key := List Nat
abbrev Poly := List (Key × Int)
abbrev Env := Nat → Int

def prod (v : Env) : Key → Int
  | [] => 1
  | i::r => v i * prod v r

def ins (i : Nat) : Key → Key
  | [] => [i]
  | j::r => if i ≤ j then i::j::r else j::ins i r

theorem insertProd (v : Env) (i : Nat) (r : Key) :
    prod v (ins i r) = v i * prod v r := by
  induction r with
  | nil => rfl
  | cons j r ih =>
    rw [ins]
    by_cases h : i ≤ j
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, prod, ih, prod, ← mm, mc (v j), mm]

def join : Key → Key → Key
  | [], r => r
  | i::t, r => ins i (join t r)

theorem joinProd (v : Env) (s r : Key) :
    prod v (join s r) = prod v s * prod v r := by
  induction s with
  | nil => exact (Int.one_mul _).symm
  | cons i t ih => rw [join, insertProd, ih, prod, mm]

def val (v : Env) : Poly → Int
  | [] => 0
  | (s,c)::t => c * prod v s + val v t

def put (s : Key) (c : Int) : Poly → Poly
  | [] => [(s,c)]
  | (r,b)::t => if s = r then (r,c+b)::t else (r,b)::put s c t

theorem putVal (v : Env) (s : Key) (c : Int) (p : Poly) :
    val v (put s c p) = c * prod v s + val v p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨r,b⟩ := a
    rw [put]
    by_cases h : s = r
    · rw [ite_eq_left h, h, val, am, aa]; rfl
    · rw [ite_eq_right h, val, ih, ← aa, ac (b * _), aa]; rfl

def plus : Poly → Poly → Poly
  | [], q => q
  | (s,c)::t, q => put s c (plus t q)

theorem plusVal (v : Env) (p q : Poly) :
    val v (plus p q) = val v p + val v q := by
  induction p with
  | nil => exact (za _).symm
  | cons a t ih =>
    obtain ⟨s,c⟩ := a
    rw [plus, putVal, ih, val, aa]

def timesTerm (s : Key) (c : Int) : Poly → Poly
  | [] => []
  | (r,b)::t => (join s r,c*b)::timesTerm s c t

theorem termVal (v : Env) (s : Key) (c : Int) (p : Poly) :
    val v (timesTerm s c p) = c * prod v s * val v p := by
  induction p with
  | nil => exact (Int.mul_zero _).symm
  | cons a t ih =>
    obtain ⟨r,b⟩ := a
    rw [timesTerm, val, joinProd, ih, val, ma, mm c b, ← mm b, mc b (prod v s),
        mm (prod v s), mm c (prod v s), mm c (prod v s)]

def times : Poly → Poly → Poly
  | [], _ => []
  | (s,c)::t, q => plus (timesTerm s c q) (times t q)

theorem timesVal (v : Env) (p q : Poly) :
    val v (times p q) = val v p * val v q := by
  induction p with
  | nil => change 0 = 0 * _
           rw [mc, Int.mul_zero]
  | cons a t ih =>
    obtain ⟨s,c⟩ := a
    rw [times, plusVal, termVal, ih, val, am]

def zeros : Poly → Bool
  | [] => true
  | (_,c)::t => if c = 0 then zeros t else false

theorem zeroVal (v : Env) (p : Poly) (h : zeros p = true) : val v p = 0 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨s,c⟩ := a
    rw [zeros] at h
    by_cases e : c = 0
    · rw [ite_eq_left e] at h
      rw [val, e, mc, Int.mul_zero, za, ih h]
    · rw [ite_eq_right e] at h
      cases h


inductive E where
  | num (c : Int)
  | var (i : Nat)
  | add (a b : E)
  | mul (a b : E)
  | sub (a b : E)

instance (n : Nat) : OfNat E n := ⟨.num (P n)⟩
instance : Add E := ⟨.add⟩
instance : Mul E := ⟨.mul⟩
instance : Sub E := ⟨.sub⟩

def eval (v : Env) : E → Int
  | .num c => c
  | .var i => v i
  | .add a b => eval v a + eval v b
  | .mul a b => eval v a * eval v b
  | .sub a b => eval v a - eval v b

def norm : E → Poly
  | .num c => [([],c)]
  | .var i => [([i],1)]
  | .add a b => plus (norm a) (norm b)
  | .mul a b => times (norm a) (norm b)
  | .sub a b => plus (norm a) (times [([],-1)] (norm b))

theorem sound (v : Env) (e : E) : val v (norm e) = eval v e := by
  induction e with
  | num c => change c*1+0 = c
             rw [Int.add_zero, mc, Int.one_mul]
  | var i => change 1*(v i*1)+0 = v i
             rw [Int.add_zero, Int.one_mul, mc, Int.one_mul]
  | add a b ha hb => rw [norm, plusVal, ha, hb]; rfl
  | mul a b ha hb => rw [norm, timesVal, ha, hb]; rfl
  | sub a b ha hb =>
    rw [norm, plusVal, timesVal, ha, hb, show val v [([],-1)] = -1 from rfl, minus]
    rfl

theorem certify (v : Env) (a b : E) (h : zeros (norm (a-b)) = true) :
    eval v a = eval v b := by
  have t := (sound v (a-b)).symm.trans (zeroVal v _ h)
  change eval v a + -eval v b = 0 at t
  have u := congrArg (· + eval v b) t
  rw [aa, ac (-_), an, Int.add_zero, za] at u
  exact u

def env : List Int → Env
  | [], _ => 0
  | a::_, 0 => a
  | _::t, n+1 => env t n

/- Transform and homogeneous forms of any degree. The two branches of a
   successor form supply the factors x and y respectively. -/
def T (D : Int) (p : Int × Int) : Int × Int := (p.1 + (D^2-1)*p.2, p.1-p.2)

theorem linear (D x y : Int) : T D (T D (x,y)) = (D^2*x,D^2*y) := by
  rw [square]
  unfold T
  rw [square]
  let q := E.var 0 * E.var 0
  let X := E.var 1
  let Y := E.var 2
  let u := X+(q-1)*Y
  let v := X-Y
  have pair {a b c d : Int} (h : a = c) (k : b = d) : (a,b) = (c,d) := by rw [h,k]
  exact pair (certify (env [D,x,y]) (u+(q-1)*v) (q*X) (by decide +kernel))
    (certify (env [D,x,y]) (u-v) (q*Y) (by decide +kernel))

inductive Form : Nat → Type where
  | const (c : Int) : Form 0
  | step {n : Nat} (a b : Form n) : Form (n+1)

def formEval {n : Nat} (f : Form n) (p : Int × Int) : Int :=
  match f with
  | .const c => c
  | .step a b => p.1 * formEval a p + p.2 * formEval b p

theorem scaleForm {n : Nat} (f : Form n) (D x y : Int) :
    formEval f (D^2*x,D^2*y) = D^(2*n)*formEval f (x,y) := by
  induction f with
  | const c =>
    have z : D^(2*0) = 1 := by cases D <;> rfl
    rw [z, Int.one_mul]; rfl
  | @step n a b ha hb =>
    rw [formEval, formEval, ha, hb, evenStep, square]
    have aux (r s t u : Int) : r*s*(t*u) = t*r*(s*u) := by
      rw [mm, ← mm s t, mc s t, mm t, ← mm r t, mc r t]
    rw [ma (D^(2*n)*(D*D)), aux (D*D) x, aux (D*D) y]

theorem involution {n : Nat} (f : Form n) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*n)*formEval f (x,y) := by
  rw [linear, scaleForm]


theorem degree1 (f : Form 1) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*1)*formEval f (x,y) := involution f D x y

theorem degree2 (f : Form 2) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*2)*formEval f (x,y) := involution f D x y

theorem degree3 (f : Form 3) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*3)*formEval f (x,y) := involution f D x y

theorem degree4 (f : Form 4) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*4)*formEval f (x,y) := involution f D x y

theorem degree5 (f : Form 5) (D x y : Int) :
    formEval f (T D (T D (x,y))) = D^(2*5)*formEval f (x,y) := involution f D x y

/- Nonnegative differences and positive normalisations. -/
theorem offset {x y : Int} (h : x ≤ y) : ∃ n, y = x + P n := by
  have e : ∃ n, y-x = P n := by
    have aux {z : Int} (r : z.NonNeg) : ∃ n, z = P n := by
      cases r with | mk a => exact ⟨a,rfl⟩
    exact aux h
  obtain ⟨n,r⟩ := e
  refine ⟨n, ?_⟩
  rw [← r, ac x, Int.sub_eq_add_neg, aa, ac (-x), an, Int.add_zero]

theorem grow {x y : Int} (h : 0 ≤ y) : x ≤ x+y := by
  change (x+y + -x).NonNeg
  rw [ac x, aa, an]
  exact h

theorem nonneg {x : Int} (h : 0 ≤ x) : ∃ n, x = P n := by
  obtain ⟨n,e⟩ := offset h
  exact ⟨n,e.trans (za _)⟩

theorem mulN {x y : Int} (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ x*y := by
  obtain ⟨n,rfl⟩ := nonneg h
  obtain ⟨m,rfl⟩ := nonneg k
  exact Int.natCast_nonneg (n*m)

theorem addN {x y : Int} (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ x+y := by
  obtain ⟨n,rfl⟩ := nonneg h
  obtain ⟨m,rfl⟩ := nonneg k
  exact Int.natCast_nonneg (n+m)

theorem subN {x y : Int} (h : x ≤ y) : 0 ≤ y-x := by
  change (y-x + 0).NonNeg
  rw [Int.add_zero]
  exact h

theorem positive {x : Int} (h : 0 < x) : ∃ n, x = P (n+1) := by
  obtain ⟨n,e⟩ := offset h
  exact ⟨n,e.trans (ac _ _)⟩

theorem posNat (n : Nat) : 0 < P (n+1) := by
  change (F (n+1) 1).NonNeg
  rw [fs, fp]
  exact .mk _

theorem mulP {x y : Int} (h : 0 < x) (k : 0 < y) : 0 < x*y := by
  obtain ⟨n,rfl⟩ := positive h
  obtain ⟨m,rfl⟩ := positive k
  exact posNat (n.succ*m+n)

theorem addP {x y : Int} (h : 0 < x) (k : 0 ≤ y) : 0 < x+y := by
  obtain ⟨n,rfl⟩ := positive h
  obtain ⟨m,rfl⟩ := nonneg k
  rw [ac]
  exact posNat (m+n)

theorem impossible {x : Int} (h : 0 < x) (e : x = 0) : False := by
  obtain ⟨n,r⟩ := positive h
  rw [r] at e
  cases e

theorem posN {x : Int} (h : 0 < x) : 0 ≤ x := by
  obtain ⟨n,rfl⟩ := positive h
  exact Int.natCast_nonneg _

theorem dimPos {D : Int} (h : 2 ≤ D) : 0 < D ∧ 0 < D-1 := by
  obtain ⟨n,rfl⟩ := offset h
  rw [ac (2:Int)]
  refine ⟨posNat (n+1), ?_⟩
  change 0 < F (n+1+1) 1
  rw [fs, fp]
  exact posNat n

theorem gaps {D : Int} (h : 2 ≤ D) : 0 ≤ D*D-1 ∧ 0 ≤ D*D-4 := by
  have p := (dimPos h).1
  refine ⟨subN (mulP p p), subN ?_⟩
  obtain ⟨n,rfl⟩ := offset h
  rw [am, ma (2:Int), aa]
  exact grow (addN (mulN (by decide) (Int.natCast_nonneg n))
    (mulN (Int.natCast_nonneg n) (posN p)))

/- Weight coefficients for the length-five family, with q = D². -/
def a4 (q : Int) := 5*(q-1)
def a5 (q : Int) := (q-1)*(q-4)
def b3 (q : Int) := 10*(q-1)
def b4 (q : Int) := a4 q + 5*a5 q
def b5 (q : Int) := a5 q + (q-1)*(a5 q+6)

def mdsA (q x y : Int) := x*x*x*x*x + a4 q*x*y*y*y*y + a5 q*y*y*y*y*y
def mdsB (q x y : Int) := x*x*x*x*x + b3 q*x*x*y*y*y + b4 q*x*y*y*y*y + b5 q*y*y*y*y*y

theorem mdsProjector (D : Int) (h : 2 ≤ D) :
    let q := D*D
    (0 ≤ a4 q ∧ a4 q ≤ b4 q) ∧ (0 ≤ a5 q ∧ a5 q ≤ b5 q) ∧ 0 ≤ b3 q := by
  obtain ⟨u,v⟩ := gaps h
  have w : 0 ≤ a5 (D*D) := mulN u v
  exact ⟨⟨mulN (by decide) u, grow (mulN (by decide) w)⟩,
    ⟨w,grow (mulN u (addN w (by decide)))⟩,mulN (by decide) u⟩

theorem mdsIdentity (D x y : Int) :
    D^4 * mdsB (D^2) x y = mdsA (D^2) (x+(D^2-1)*y) (x-y) := by
  have four : D^4 = (D*D)*(D*D) := by
    have e := evenStep D 1
    change D^4 = D^2*(D*D) at e
    rw [square] at e
    exact e
  rw [four, square]
  let q := E.var 0
  let X := E.var 1
  let Y := E.var 2
  let u := X+(q-1)*Y
  let v := X-Y
  let a := 5*(q-1)
  let b := (q-1)*(q-4)
  let lhs := q*q*(X*X*X*X*X + 10*(q-1)*X*X*Y*Y*Y + (a+5*b)*X*Y*Y*Y*Y +
    (b+(q-1)*(b+6))*Y*Y*Y*Y*Y)
  let rhs := u*u*u*u*u + a*u*v*v*v*v + b*v*v*v*v*v
  exact certify (env [D*D,x,y]) lhs rhs (by decide +kernel)

def coeffA (q : Int) : List Int := [1,0,0,0,a4 q,a5 q]
def coeffB (q : Int) : List Int := [1,0,0,b3 q,b4 q,b5 q]

theorem lowWeights (D : Int) :
    (coeffA (D^2)).take 3 = [1,0,0] ∧ (coeffB (D^2)).take 3 = [1,0,0] := ⟨rfl,rfl⟩

/- A feasible point for length three, even though a code need not realise
   the point at every dimension. The two enumerators have zero linear term. -/
theorem feasible312 (D x y : Int) (h : 2 ≤ D) :
    let q := D^2
    let u := x+(q-1)*y
    let v := x-y
    0 ≤ 3*(q-1) ∧ 0 ≤ q-1 ∧ q-1 ≤ (q-1)*(q-2) ∧
    q*(x*x*x + 3*(q-1)*x*y*y + (q-1)*(q-2)*y*y*y) =
      u*u*u + (q-1)*v*v*v := by
  rw [square]
  obtain ⟨p,r⟩ := gaps h
  let q := E.var 0
  let X := E.var 1
  let Y := E.var 2
  let u := X+(q-1)*Y
  let v := X-Y
  have gap : (D*D-1)*(D*D-2) = (D*D-1)+(D*D-1)*((D*D-4)+1) :=
    certify (env [D*D]) ((q-1)*(q-2)) ((q-1)+(q-1)*((q-4)+1)) (by decide +kernel)
  refine ⟨mulN (by decide) p,p,?_,?_⟩
  · change D*D-1 ≤ (D*D-1)*(D*D-2)
    rw [gap]
    exact grow (mulN p (addN r (by decide)))
  · exact certify (env [D*D,x,y]) (q*(X*X*X+3*(q-1)*X*Y*Y+(q-1)*(q-2)*Y*Y*Y))
      (u*u*u+(q-1)*v*v*v) (by decide +kernel)

/- Low MacWilliams rows after using b_j = a_j below distance.
   a0 may be any positive common denominator. The definitions work
   over both integers and syntax so the same rows enter the proof. -/
section Rows
variable {R : Type} [Add R] [Mul R] [Sub R] [∀ n : Nat, OfNat R n]

def row40 (D a0 a1 a2 a3 a4 : R) : R :=
  a0 + a1 + a2 + a3 + a4 - D*D*D*a0

def row41 (D a0 a1 a2 a3 a4 : R) : R :=
  let s := D*D-1
  4*s*a0 + (3*s - 1)*a1 + (2*s - 2)*a2 + (1*s - 3)*a3 - 4*a4 - D*D*D*a1

def row42 (D a0 a1 a2 a3 a4 : R) : R :=
  let s := D*D-1
  6*s*s*a0 + (3*s*s - 3*s)*a1 + (1*s*s - 4*s + 1)*a2 + (3 - 3*s)*a3 + 6*a4 - D*D*D*a2

def row50 (D a0 a1 a2 a3 a4 a5 : R) : R :=
  a0 + a1 + a2 + a3 + a4 + a5 - D*D*D*a0

def row51 (D a0 a1 a2 a3 a4 a5 : R) : R :=
  let s := D*D-1
  5*s*a0 + (4*s - 1)*a1 + (3*s - 2)*a2 + (2*s - 3)*a3 + (1*s - 4)*a4 - 5*a5 - D*D*D*a1

def row52 (D a0 a1 a2 a3 a4 a5 : R) : R :=
  let s := D*D-1
  10*s*s*a0 + (6*s*s - 4*s)*a1 + (3*s*s - 6*s + 1)*a2 + (1*s*s - 6*s + 3)*a3 + (6 - 4*s)*a4 + 10*a5 - D*D*D*a2

def row70 (a0 a1 a2 a3 a4 a5 a6 a7 : R) : R :=
  1*a0 + 1*a1 + 1*a2 + 1*a3 + 1*a4 + 1*a5 + 1*a6 + 1*a7 - 64*a0

def row71 (a0 a1 a2 a3 a4 a5 a6 a7 : R) : R :=
  21*a0 + 17*a1 + 13*a2 + 9*a3 + 5*a4 + 1*a5 - 3*a6 - 7*a7 - 64*a1

def row72 (a0 a1 a2 a3 a4 a5 a6 a7 : R) : R :=
  189*a0 + 117*a1 + 61*a2 + 21*a3 - 3*a4 - 11*a5 - 3*a6 + 21*a7 - 64*a2

def row73 (a0 a1 a2 a3 a4 a5 a6 a7 : R) : R :=
  945*a0 + 405*a1 + 105*a2 - 19*a3 - 31*a4 + 5*a5 + 25*a6 - 35*a7 - 64*a3

end Rows

theorem exclude413 (D a0 a1 a2 a3 a4 : Int)
    (h : 2 ≤ D)
    (p : 0 < a0) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2)
    (h0 : row40 D a0 a1 a2 a3 a4 = 0)
    (h1 : row41 D a0 a1 a2 a3 a4 = 0)
    (h2 : row42 D a0 a1 a2 a3 a4 = 0)
    : False := by
  have e : D*D*D*(D-1)*(6*a0 + 3*a1 + a2) =
      6*row40 D a0 a1 a2 a3 a4 +
      3*row41 D a0 a1 a2 a3 a4 +
      1*row42 D a0 a1 a2 a3 a4 := by
    let v := env [D,a0,a1,a2,a3,a4]
    let D := E.var 0
    let a0 := E.var 1
    let a1 := E.var 2
    let a2 := E.var 3
    let a3 := E.var 4
    let a4 := E.var 5
    exact certify v (D*D*D*(D-1)*(6*a0 + 3*a1 + a2))
      (6*row40 D a0 a1 a2 a3 a4 +
      3*row41 D a0 a1 a2 a3 a4 +
      1*row42 D a0 a1 a2 a3 a4) (by decide +kernel)
  rw [h0, h1, h2] at e
  refine impossible ?_ e
  obtain ⟨d,u⟩ := dimPos h
  rw [mm (D*D*D)]
  apply mulP (mulP (mulP d d) d)
  exact mulP u (addP (addP (mulP (by decide) p) (mulN (by decide) p1)) p2)

theorem exclude523 (D a0 a1 a2 a3 a4 a5 : Int)
    (h : 2 ≤ D)
    (p : 0 < a0) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3)
    (h0 : row50 D a0 a1 a2 a3 a4 a5 = 0)
    (h1 : row51 D a0 a1 a2 a3 a4 a5 = 0)
    (h2 : row52 D a0 a1 a2 a3 a4 a5 = 0)
    : False := by
  have e : D*D*D*((D-1)*(10*a0 + 4*a1 + a2) + D*(2*a1 + 2*a2 + a3)) =
      10*row50 D a0 a1 a2 a3 a4 a5 +
      4*row51 D a0 a1 a2 a3 a4 a5 +
      1*row52 D a0 a1 a2 a3 a4 a5 := by
    let v := env [D,a0,a1,a2,a3,a4,a5]
    let D := E.var 0
    let a0 := E.var 1
    let a1 := E.var 2
    let a2 := E.var 3
    let a3 := E.var 4
    let a4 := E.var 5
    let a5 := E.var 6
    exact certify v (D*D*D*((D-1)*(10*a0 + 4*a1 + a2) + D*(2*a1 + 2*a2 + a3)))
      (10*row50 D a0 a1 a2 a3 a4 a5 +
      4*row51 D a0 a1 a2 a3 a4 a5 +
      1*row52 D a0 a1 a2 a3 a4 a5) (by decide +kernel)
  rw [h0, h1, h2] at e
  refine impossible ?_ e
  obtain ⟨d,u⟩ := dimPos h
  apply mulP (mulP (mulP d d) d)
  exact addP (mulP u (addP (addP (mulP (by decide) p) (mulN (by decide) p1)) p2))
    (mulN (posN d) (addN (addN (mulN (by decide) p1) (mulN (by decide) p2)) p3))

theorem exclude714 (a0 a1 a2 a3 a4 a5 a6 a7 : Int)
    (p : 0 < a0) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3) (p6 : 0 ≤ a6)
    (h0 : row70 a0 a1 a2 a3 a4 a5 a6 a7 = 0)
    (h1 : row71 a0 a1 a2 a3 a4 a5 a6 a7 = 0)
    (h2 : row72 a0 a1 a2 a3 a4 a5 a6 a7 = 0)
    (h3 : row73 a0 a1 a2 a3 a4 a5 a6 a7 = 0)
    : False := by
  have e : 1344*a0 + 1472*a1 + 512*a2 + 64*a3 + 64*a6 =
      49*row70 a0 a1 a2 a3 a4 a5 a6 a7 +
      13*row71 a0 a1 a2 a3 a4 a5 a6 a7 +
      7*row72 a0 a1 a2 a3 a4 a5 a6 a7 +
      3*row73 a0 a1 a2 a3 a4 a5 a6 a7 := by
    let v := env [a0,a1,a2,a3,a4,a5,a6,a7]
    let a0 := E.var 0
    let a1 := E.var 1
    let a2 := E.var 2
    let a3 := E.var 3
    let a4 := E.var 4
    let a5 := E.var 5
    let a6 := E.var 6
    let a7 := E.var 7
    exact certify v (1344*a0 + 1472*a1 + 512*a2 + 64*a3 + 64*a6)
      (49*row70 a0 a1 a2 a3 a4 a5 a6 a7 +
      13*row71 a0 a1 a2 a3 a4 a5 a6 a7 +
      7*row72 a0 a1 a2 a3 a4 a5 a6 a7 +
      3*row73 a0 a1 a2 a3 a4 a5 a6 a7) (by decide +kernel)
  rw [h0, h1, h2, h3] at e
  refine impossible ?_ e
  exact addP (addP (addP (addP (mulP (by decide) p) (mulN (by decide) p1))
    (mulN (by decide) p2)) (mulN (by decide) p3)) (mulN (by decide) p6)

/- Finite replay. Pascal recursion and the signed binomial sum supply
   every entry independently of the enumerated stabiliser subgroups. -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => binom n j + binom n (j+1)

def sigma : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def kra (s : Int) (n i j : Nat) :=
  sigma (i+1) fun r => (-1 : Int)^r * s^(i-r) * binom j r * binom (n-j) (i-r)

def transform (s : Int) (n : Nat) (a : List Int) :=
  (List.range (n+1)).map fun i =>
    sigma (n+1) fun j => kra s n i j * env a j

def replay (D : Int) (n k d : Nat) (a b : List Int) : Bool :=
  a.length == n+1 && b.length == n+1 && decide (env a 0 = 1 ∧ env b 0 = 1) &&
  decide (a.take d = b.take d) && decide (env a d < env b d) &&
  (List.range (n+1)).all (fun i => decide (0 ≤ env a i ∧ env a i ≤ env b i)) &&
  decide (transform (D*D-1) n a = b.map (D^(n-k)*·)) &&
  decide (transform (D-1) n a ≠ b.map (D^(n-k)*·))

theorem five_qubit_5_1_3_D2 :
    replay 2 5 1 3 [1, 0, 0, 0, 15, 0] [1, 0, 0, 30, 15, 18] = true := by decide +kernel

theorem formulaD2 : coeffA (2^2) = [1, 0, 0, 0, 15, 0] ∧
    coeffB (2^2) = [1, 0, 0, 30, 15, 18] := ⟨rfl,rfl⟩

theorem five_qudit_5_1_3_D3 :
    replay 3 5 1 3 [1, 0, 0, 0, 40, 40] [1, 0, 0, 80, 240, 408] = true := by decide +kernel

theorem formulaD3 : coeffA (3^2) = [1, 0, 0, 0, 40, 40] ∧
    coeffB (3^2) = [1, 0, 0, 80, 240, 408] := ⟨rfl,rfl⟩

theorem five_qudit_5_1_3_D5 :
    replay 5 5 1 3 [1, 0, 0, 0, 120, 504] [1, 0, 0, 240, 2640, 12744] = true := by decide +kernel

theorem formulaD5 : coeffA (5^2) = [1, 0, 0, 0, 120, 504] ∧
    coeffB (5^2) = [1, 0, 0, 240, 2640, 12744] := ⟨rfl,rfl⟩

theorem qmds_4_2_2_D2 :
    replay 2 4 2 2 [1, 0, 0, 0, 3] [1, 0, 18, 24, 21] = true := by decide +kernel

theorem qmds_4_2_2_D3 :
    replay 3 4 2 2 [1, 0, 0, 0, 8] [1, 0, 48, 224, 456] = true := by decide +kernel

theorem qmds_4_2_2_D5 :
    replay 5 4 2 2 [1, 0, 0, 0, 24] [1, 0, 144, 2208, 13272] = true := by decide +kernel

theorem qutrit_3_1_2_D3 :
    replay 3 3 1 2 [1, 0, 0, 8] [1, 0, 24, 56] = true := by decide +kernel

theorem shor_9_1_3_D2 :
    replay 2 9 1 3 [1, 0, 9, 0, 27, 0, 75, 0, 144, 0] [1, 0, 9, 39, 27, 207, 75, 333, 144, 189] = true := by decide +kernel

theorem shorDegenerate :
    let a : List Int := [1, 0, 9, 0, 27, 0, 75, 0, 144, 0]
    let b : List Int := [1, 0, 9, 39, 27, 207, 75, 333, 144, 189]
    0 < env a 2 ∧ env a 2 = env b 2 := by decide +kernel

theorem steane_7_1_3_D2 :
    replay 2 7 1 3 [1, 0, 0, 0, 21, 0, 42, 0] [1, 0, 0, 21, 21, 126, 42, 45] = true := by decide +kernel

theorem nonIsotropicControl :
    let a : List Int := [1,3,1,3]
    let b : List Int := [1,2,5,0]
    transform 3 3 a = b.map (8*·) ∧ env a 3 > env b 3 := by decide +kernel

theorem singletonAllows714 : 7-1 ≥ 2*(4-1) := by decide +kernel

end Qudit
