prelude
import Init.Data.List.Basic

namespace Fibres

/-- Attach a single edge or a triangle to the root of the first argument.
    Each argument uses fresh vertex labels. -/
inductive Cactus where
  | vertex (label : Nat)
  | bridge (base child : Cactus)
  | triangle (base left right : Cactus)

open Cactus

def g2 := triangle
  (triangle (bridge (vertex 9) (vertex 3)) (vertex 5) (vertex 6))
  (bridge (vertex 7) (bridge (vertex 4) (vertex 0)))
  (bridge (bridge (vertex 8) (vertex 1)) (vertex 2))

def h2 := triangle
  (triangle (bridge (vertex 9) (bridge (vertex 4) (vertex 0)))
    (vertex 5) (bridge (vertex 7) (vertex 1)))
  (vertex 6) (bridge (bridge (vertex 8) (vertex 2)) (vertex 3))

def g3 := triangle
  (bridge (bridge (vertex 0) (vertex 1)) (vertex 2))
  (triangle (bridge (vertex 3) (vertex 5)) (vertex 6)
    (triangle (bridge (vertex 7) (vertex 8)) (vertex 9) (vertex 10)))
  (bridge (vertex 4) (bridge (vertex 11) (vertex 12)))

def h3 := triangle
  (bridge (bridge (vertex 0) (vertex 1)) (vertex 2)) (vertex 3)
  (triangle (bridge (vertex 4) (bridge (vertex 11) (vertex 12))) (vertex 5)
    (triangle (bridge (vertex 6) (vertex 7)) (vertex 8)
      (bridge (vertex 9) (vertex 10))))

def g4 := triangle
  (bridge (vertex 0) (vertex 1)) (vertex 2)
  (triangle (vertex 3) (vertex 4)
    (bridge (bridge (vertex 5) (triangle (vertex 6) (vertex 7) (vertex 8)))
      (triangle (vertex 9) (vertex 10) (vertex 11))))

def h4 := triangle
  (bridge (bridge (vertex 0) (vertex 1))
    (triangle (vertex 2) (vertex 3) (vertex 4)))
  (triangle (vertex 5) (vertex 7) (vertex 8))
  (bridge (vertex 6) (triangle (vertex 9) (vertex 10) (vertex 11)))

/- Let a,b,c mark root–left, left–right and right–root respectively.
   Replace a,c by the left and right boundary bits, keeping the free
   middle bit. Flipping that bit exchanges the two representatives. -/
def xorBit (x y : Bool) : Bool := if x then !y else y

abbrev Bits := Bool × Bool × Bool

def change (e : Bits) : Bits :=
  (xorBit e.1 e.2.1, e.2.1, xorBit e.2.2 e.2.1)

theorem triangleInvolution (a b c : Bool) :
    change (change (a,b,c)) = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem triangleRoot (a b c : Bool) :
    xorBit (xorBit a b) (xorBit c b) = xorBit a c := by
  cases a <;> cases b <;> cases c <;> rfl

def bit (x : Bool) : Nat := if x then 1 else 0

def size (e : Bits) : Nat := bit e.1 + bit e.2.1 + bit e.2.2

theorem triangleRow (j l : Bool) (r : Nat) :
    r^size (change (j,false,l)) + r^size (change (j,true,l)) =
    (if j || l then r + r^2 else 1 + r^3) := by
  have h : r^1 + r^2 = r + r^2 := congrArg (fun n => n + r^2) (Nat.one_mul r)
  cases j with
  | false => cases l with
    | false => rfl
    | true => exact h
  | true => cases l with
    | false => exact h
    | true => exact (Nat.add_comm (r^2) (r^1)).trans h

#print axioms triangleInvolution
#print axioms triangleRoot
#print axioms triangleRow

/- Each entry counts local boundary assignments, split by root parity.
   The product combines the root bits by XOR. At a child, finish returns
   the two possible weights according to whether its parent toggles it.
   z marks boundary weight, u selected bridges, v active triangles. -/
abbrev Pair := Nat × Nat

def combine (a b : Pair) : Pair :=
  (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)

def finish (z : Nat) (a : Pair) : Pair := combine a (1,z)

def branch (z u v : Nat) : Cactus → Pair
  | vertex _ => (1,0)
  | bridge a b =>
    let p := finish z (branch z u v b)
    combine (branch z u v a) (p.1, u*p.2)
  | triangle a b c =>
    let p := finish z (branch z u v b)
    let q := finish z (branch z u v c)
    combine (branch z u v a) (p.1*q.1 + v*(p.2*q.2), v*(p.1*q.2 + p.2*q.1))

def polynomial (g : Cactus) (z u v : Nat) : Nat :=
  (finish z (branch z u v g)).1

def pack (n bridges : Nat) (g : Cactus) : Nat :=
  let z := 2^n
  let u := z^(n+1)
  polynomial g z u (u^(bridges+1))

theorem sectors2 : pack 10 5 g2 = pack 10 5 h2 := rfl
theorem sectors3 : pack 13 6 g3 = pack 13 6 h3 := rfl
theorem sectors4 : pack 12 3 g4 = pack 12 3 h4 := rfl

#print axioms sectors2
#print axioms sectors3
#print axioms sectors4

/- In base 2^n a digit counts at most 2^(n-1) reachable boundaries.
   Powers of z, u and v occupy separate mixed-radix places for the
   output weight, selected bridges and active triangles. -/
def multiplicity (n bridges p w b t : Nat) : Nat :=
  if n < w then 0 else
    (p / (2^n)^(w + (n+1)*(b + (bridges+1)*t))) % (2^n)

def row (k b t r : Nat) : Nat := r^b * (1+r^3)^(k-t) * (r+r^2)^t

def total (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range (n+1)).foldl (fun a i => a + f i) 0

/-- For any test on the row polynomial, sum it over all reachable
    boundaries of weight w. An indicator test counts one row class. -/
def distribution (n bridges k p w : Nat) (test : (Nat → Nat) → Nat) : Nat :=
  total bridges fun b => total k fun t =>
    multiplicity n bridges p w b t * test (row k b t)

theorem fibres2 (w : Nat) (test : (Nat → Nat) → Nat) :
    distribution 10 5 2 (pack 10 5 g2) w test =
    distribution 10 5 2 (pack 10 5 h2) w test :=
  congrArg (fun p => distribution 10 5 2 p w test) sectors2

theorem fibres3 (w : Nat) (test : (Nat → Nat) → Nat) :
    distribution 13 6 3 (pack 13 6 g3) w test =
    distribution 13 6 3 (pack 13 6 h3) w test :=
  congrArg (fun p => distribution 13 6 3 p w test) sectors3

theorem fibres4 (w : Nat) (test : (Nat → Nat) → Nat) :
    distribution 12 3 4 (pack 12 3 g4) w test =
    distribution 12 3 4 (pack 12 3 h4) w test :=
  congrArg (fun p => distribution 12 3 4 p w test) sectors4

#print axioms fibres2
#print axioms fibres3
#print axioms fibres4

/- Include both orientations so an arbitrary permutation of the arcs
   represents a permutation of undirected edges without choosing signs. -/
def root : Cactus → Nat
  | vertex x => x
  | bridge a _ | triangle a _ _ => root a

def link (a b : Cactus) : List Pair := [(root a, root b), (root b, root a)]

def arcs : Cactus → List Pair
  | vertex _ => []
  | bridge a b => link a b ++ arcs a ++ arcs b
  | triangle a b c =>
      link a b ++ link b c ++ link c a ++ arcs a ++ arcs b ++ arcs c

def relabel (f : Nat → Nat) (e : Pair) : Pair := (f e.1, f e.2)

/-- Every isomorphism of the labelled vertex sets extends to such an
    injection on the natural numbers. None of the examples has isolates. -/
def Iso (a b : Cactus) : Prop :=
  Exists fun f : Nat → Nat =>
    (∀ i j, f i = f j → i = j) ∧ ((arcs a).map (relabel f)).Perm (arcs b)

def sum (p : Pair → Nat) : List Pair → Nat
  | [] => 0
  | e :: es => p e + sum p es

theorem permSum (p : Pair → Nat) {xs ys : List Pair} (h : xs.Perm ys) :
    sum p xs = sum p ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun n => p x + n) ih
  | swap x y l => exact Nat.add_left_comm (p y) (p x) (sum p l)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem relabelSum (f : Nat → Nat) (p q : Pair → Nat)
    (h : ∀ x, p x = q (relabel f x)) (xs : List Pair) :
    sum p xs = sum q (xs.map (relabel f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (congrArg (fun n => n + sum p xs) (h x)).trans
      (congrArg (fun n => q (relabel f x) + n) ih)

def hit (x y : Nat) : Nat := if x = y then 1 else 0

theorem relabelHit {f : Nat → Nat} (hi : ∀ i j, f i = f j → i = j) (i j : Nat) :
    hit i j = hit (f i) (f j) := by
  unfold hit
  cases (Nat.decEq i j) with
  | isTrue h => exact (ite_eq_left h).trans (ite_eq_left (congrArg f h)).symm
  | isFalse h => exact (ite_eq_right h).trans (ite_eq_right (fun e => h (hi i j e))).symm

def degree (a : Cactus) (x : Nat) := sum (fun e => hit x e.1) (arcs a)

theorem relabelDegree {a b : Cactus} {f : Nat → Nat}
    (hi : ∀ i j, f i = f j → i = j)
    (hm : ((arcs a).map (relabel f)).Perm (arcs b)) (x : Nat) :
    degree a x = degree b (f x) :=
  (relabelSum f (fun e => hit x e.1) (fun e => hit (f x) e.1)
    (fun e => relabelHit hi x e.1) (arcs a)).trans (permSum _ hm)

def score (a : Cactus) (i j : Nat) (e : Pair) :=
  hit i (degree a e.1) * hit j (degree a e.2)

/-- Count oriented edges by the degrees of their two endpoints. -/
def tally (a : Cactus) (i j : Nat) := sum (score a i j) (arcs a)

theorem isoTally {a b : Cactus} (h : Iso a b) (i j : Nat) : tally a i j = tally b i j := by
  cases h with
  | intro f hs =>
    have hd := relabelDegree hs.left hs.right
    apply Eq.trans _ (permSum (score b i j) hs.right)
    apply relabelSum f (score a i j) (score b i j)
    intro e
    unfold score
    rw [hd e.1, hd e.2]
    rfl

theorem nonIso2 : ¬ Iso g2 h2 :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 2 2)

theorem nonIso3 : ¬ Iso g3 h3 :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 2 2)

theorem nonIso4 : ¬ Iso g4 h4 :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 2 2)

#print axioms permSum
#print axioms relabelSum
#print axioms relabelHit
#print axioms relabelDegree
#print axioms isoTally
#print axioms nonIso2
#print axioms nonIso3
#print axioms nonIso4

/- Dropping the weight of the output lets the degree sequences differ.
   The two fans differ in where the five pendant edges meet the core. -/
def leaves (k : Nat) (a : Cactus) : Cactus :=
  (List.range 5).foldl (fun g i => bridge g (vertex (2*k+1+i))) a

def fan (k : Nat) (hub : Bool) : Cactus :=
  let tip := if hub then vertex 1 else leaves k (vertex 1)
  let base := if hub then leaves k (vertex 0) else vertex 0
  (List.range (k-1)).foldl
    (fun g i => triangle g (vertex (2*i+3)) (vertex (2*i+4)))
    (triangle base tip (vertex 2))

/-- Set z to one and retain the two statistics that determine the row. -/
def ungraded (k : Nat) (hub : Bool) : Nat :=
  let u := 2^(2*k+6)
  polynomial (fan k hub) 1 u (u^6)

theorem ungraded2 : ungraded 2 true = ungraded 2 false := rfl
theorem ungraded3 : ungraded 3 true = ungraded 3 false := rfl
theorem ungraded4 : ungraded 4 true = ungraded 4 false := rfl

theorem fanNonIso2 : ¬ Iso (fan 2 true) (fan 2 false) :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 9 1)

theorem fanNonIso3 : ¬ Iso (fan 3 true) (fan 3 false) :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 11 1)

theorem fanNonIso4 : ¬ Iso (fan 4 true) (fan 4 false) :=
  fun h => Nat.ne_of_beq_eq_false rfl (isoTally h 13 1)

#print axioms ungraded2
#print axioms ungraded3
#print axioms ungraded4
#print axioms fanNonIso2
#print axioms fanNonIso3
#print axioms fanNonIso4

def insertDegree (d : Nat) : List Nat → List Nat
  | [] => [d]
  | h :: t => if h ≤ d then d :: h :: t else h :: insertDegree d t

def degrees (n : Nat) (g : Cactus) :=
  ((List.range n).map (degree g)).foldr insertDegree []

theorem commonDegrees2 : degrees 10 g2 = degrees 10 h2 :=
  Eq.trans (b := [5,4,3,2,2,2,1,1,1,1]) rfl rfl
theorem commonDegrees3 : degrees 13 g3 = degrees 13 h3 :=
  Eq.trans (b := [5,5,4,3,2,2,2,2,1,1,1,1,1]) rfl rfl
theorem commonDegrees4 : degrees 12 g4 = degrees 12 h4 :=
  Eq.trans (b := [4,4,3,3,3,2,2,2,2,2,2,1]) rfl rfl

theorem fanDegrees2 :
    degrees 10 (fan 2 true) = [9,2,2,2,2,1,1,1,1,1] ∧
    degrees 10 (fan 2 false) = [7,4,2,2,2,1,1,1,1,1] := ⟨rfl, rfl⟩

theorem fanDegrees3 :
    degrees 12 (fan 3 true) = [11,2,2,2,2,2,2,1,1,1,1,1] ∧
    degrees 12 (fan 3 false) = [7,6,2,2,2,2,2,1,1,1,1,1] := ⟨rfl, rfl⟩

theorem fanDegrees4 :
    degrees 14 (fan 4 true) = [13,2,2,2,2,2,2,2,2,1,1,1,1,1] ∧
    degrees 14 (fan 4 false) = [8,7,2,2,2,2,2,2,2,1,1,1,1,1] := ⟨rfl, rfl⟩

#print axioms commonDegrees2
#print axioms commonDegrees3
#print axioms commonDegrees4
#print axioms fanDegrees2
#print axioms fanDegrees3
#print axioms fanDegrees4

end Fibres
