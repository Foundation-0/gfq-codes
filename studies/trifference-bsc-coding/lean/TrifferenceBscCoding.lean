/-
  Trifference, BSC pair-energy and MacWilliams identities.
  Pure Init. All proofs are checked by the kernel.

  Part 0 is a small certified polynomial normaliser. Polynomial identities
  over `Nat` are proved by normalising both sides to sorted monomial lists;
  identities over `Int` are reduced to `Nat` identities through the
  representation `z = Int.subNatNat a b`.
-/
namespace TrifferenceBscCoding

/-! ## Part 0a. Elementary `Nat` arithmetic -/

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nmul4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nmul_assoc, ← nmul_assoc b c d, Nat.mul_comm b c, nmul_assoc c b d, ← nmul_assoc]

theorem npow_add (x a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, nmul_assoc, ← Nat.pow_succ]

theorem band_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem band_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-! ## Part 0b. Sparse polynomials over `Nat` -/

/-- A monomial `c * x0^e0 * x1^e1 * ...` is stored as `(c, [e0, e1, ...])`. -/
abbrev Mono := Nat × List Nat
abbrev Poly := List Mono

def evalE : List Nat → (Nat → Nat) → Nat
  | [], _ => 1
  | e :: es, env => env 0 ^ e * evalE es (fun i => env (i + 1))

def addE : List Nat → List Nat → List Nat
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addE as bs

theorem evalE_addE : ∀ (a b : List Nat) (env : Nat → Nat),
    evalE (addE a b) env = evalE a env * evalE b env
  | [], b, env => by
    show evalE b env = 1 * evalE b env
    rw [Nat.one_mul]
  | a :: as, [], env => by
    show evalE (a :: as) env = evalE (a :: as) env * 1
    rw [Nat.mul_one]
  | a :: as, b :: bs, env => by
    show env 0 ^ (a + b) * evalE (addE as bs) (fun i => env (i + 1))
      = (env 0 ^ a * evalE as (fun i => env (i + 1))) * (env 0 ^ b * evalE bs (fun i => env (i + 1)))
    rw [evalE_addE as bs, npow_add, nmul4]

def evalM (m : Mono) (env : Nat → Nat) : Nat := m.1 * evalE m.2 env

def evalP : Poly → (Nat → Nat) → Nat
  | [], _ => 0
  | m :: p, env => evalM m env + evalP p env

def eqE : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqE as bs
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem eqE_sound : ∀ (a b : List Nat), eqE a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    rw [Nat.eq_of_beq_eq_true (band_l h), eqE_sound as bs (band_r h)]

def ltE : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && ltE as bs)

/-- Sorted insertion that merges equal exponent vectors. -/
def ins (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p =>
    bif eqE m.2 n.2 then (m.1 + n.1, n.2) :: p
    else bif ltE m.2 n.2 then m :: n :: p
    else n :: ins m p

theorem evalP_ins (m : Mono) : ∀ (p : Poly) (env : Nat → Nat),
    evalP (ins m p) env = evalM m env + evalP p env
  | [], _ => rfl
  | n :: p, env => by
    show evalP (bif eqE m.2 n.2 then (m.1 + n.1, n.2) :: p
      else bif ltE m.2 n.2 then m :: n :: p else n :: ins m p) env = _
    cases h : eqE m.2 n.2 with
    | true =>
      show (m.1 + n.1) * evalE n.2 env + evalP p env
        = m.1 * evalE m.2 env + (n.1 * evalE n.2 env + evalP p env)
      rw [eqE_sound _ _ h, nadd_mul, Nat.add_assoc]
    | false =>
      cases h2 : ltE m.2 n.2 with
      | true => rfl
      | false =>
        show evalM n env + evalP (ins m p) env = evalM m env + (evalM n env + evalP p env)
        rw [evalP_ins m p env, Nat.add_left_comm]

def ins0 (m : Mono) (p : Poly) : Poly := bif Nat.beq m.1 0 then p else ins m p

theorem evalP_ins0 (m : Mono) (p : Poly) (env : Nat → Nat) :
    evalP (ins0 m p) env = evalM m env + evalP p env := by
  unfold ins0
  cases h : Nat.beq m.1 0 with
  | true =>
    show evalP p env = m.1 * evalE m.2 env + evalP p env
    rw [Nat.eq_of_beq_eq_true h, Nat.zero_mul, Nat.zero_add]
  | false => exact evalP_ins m p env

def norm : Poly → Poly
  | [] => []
  | m :: p => ins0 m (norm p)

theorem evalP_norm : ∀ (p : Poly) (env : Nat → Nat), evalP (norm p) env = evalP p env
  | [], _ => rfl
  | m :: p, env => by
    show evalP (ins0 m (norm p)) env = _
    rw [evalP_ins0, evalP_norm p env]; rfl

theorem evalP_append : ∀ (p q : Poly) (env : Nat → Nat),
    evalP (p ++ q) env = evalP p env + evalP q env
  | [], q, env => by show evalP q env = 0 + evalP q env; rw [Nat.zero_add]
  | m :: p, q, env => by
    show evalM m env + evalP (p ++ q) env = (evalM m env + evalP p env) + evalP q env
    rw [evalP_append p q env, Nat.add_assoc]

def addP (p q : Poly) : Poly := norm (p ++ q)

theorem evalP_addP (p q : Poly) (env : Nat → Nat) :
    evalP (addP p q) env = evalP p env + evalP q env := by
  unfold addP; rw [evalP_norm, evalP_append]

def mulM (m : Mono) : Poly → Poly
  | [] => []
  | n :: p => (m.1 * n.1, addE m.2 n.2) :: mulM m p

theorem evalP_mulM (m : Mono) : ∀ (p : Poly) (env : Nat → Nat),
    evalP (mulM m p) env = evalM m env * evalP p env
  | [], _ => by show 0 = _ * 0; rw [Nat.mul_zero]
  | n :: p, env => by
    show (m.1 * n.1) * evalE (addE m.2 n.2) env + evalP (mulM m p) env
      = (m.1 * evalE m.2 env) * (n.1 * evalE n.2 env + evalP p env)
    rw [evalP_mulM m p env, evalE_addE, Nat.mul_add, nmul4]; rfl

def mulRaw : Poly → Poly → Poly
  | [], _ => []
  | m :: p, q => mulM m q ++ mulRaw p q

theorem evalP_mulRaw : ∀ (p q : Poly) (env : Nat → Nat),
    evalP (mulRaw p q) env = evalP p env * evalP q env
  | [], q, env => by show 0 = 0 * evalP q env; rw [Nat.zero_mul]
  | m :: p, q, env => by
    show evalP (mulM m q ++ mulRaw p q) env = (evalM m env + evalP p env) * evalP q env
    rw [evalP_append, evalP_mulM, evalP_mulRaw p q env, nadd_mul]

def mulP (p q : Poly) : Poly := norm (mulRaw p q)

theorem evalP_mulP (p q : Poly) (env : Nat → Nat) :
    evalP (mulP p q) env = evalP p env * evalP q env := by
  unfold mulP; rw [evalP_norm, evalP_mulRaw]

def powP (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | k + 1 => mulP (powP p k) p

theorem evalP_powP (p : Poly) (env : Nat → Nat) : ∀ k, evalP (powP p k) env = evalP p env ^ k
  | 0 => rfl
  | k + 1 => by
    show evalP (mulP (powP p k) p) env = evalP p env ^ k * evalP p env
    rw [evalP_mulP, evalP_powP p env k]

def varE : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: varE i

theorem evalE_varE : ∀ (i : Nat) (env : Nat → Nat), evalE (varE i) env = env i
  | 0, env => by
    show env 0 ^ 1 * 1 = env 0
    rw [Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  | i + 1, env => by
    show env 0 ^ 0 * evalE (varE i) (fun j => env (j + 1)) = env (i + 1)
    rw [evalE_varE i, Nat.pow_zero, Nat.one_mul]

def beqP : Poly → Poly → Bool
  | [], [] => true
  | m :: p, n :: q => Nat.beq m.1 n.1 && eqE m.2 n.2 && beqP p q
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem beqP_sound : ∀ (p q : Poly), beqP p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (a, e) :: p, (b, f) :: q, h => by
    have h1 : a = b := Nat.eq_of_beq_eq_true (band_l (band_l h))
    have h2 : e = f := eqE_sound e f (band_r (band_l h))
    have h3 : p = q := beqP_sound p q (band_r h)
    rw [h1, h2, h3]

/-! ## Part 0c. `Nat` expressions and the identity principle -/

inductive NE where
  | var (i : Nat)
  | const (n : Nat)
  | add (a b : NE)
  | mul (a b : NE)
  | pow (a : NE) (k : Nat)

def NE.eval (env : Nat → Nat) : NE → Nat
  | .var i => env i
  | .const n => n
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .pow a k => a.eval env ^ k

def NE.toP : NE → Poly
  | .var i => [(1, varE i)]
  | .const n => norm [(n, [])]
  | .add a b => addP a.toP b.toP
  | .mul a b => mulP a.toP b.toP
  | .pow a k => powP a.toP k

theorem NE.toP_sound (env : Nat → Nat) : ∀ e : NE, evalP e.toP env = e.eval env
  | .var i => by
    show 1 * evalE (varE i) env + 0 = env i
    rw [evalE_varE, Nat.one_mul, Nat.add_zero]
  | .const n => by
    show evalP (norm [(n, [])]) env = n
    rw [evalP_norm]
    show n * 1 + 0 = n
    rw [Nat.mul_one, Nat.add_zero]
  | .add a b => by
    show evalP (addP a.toP b.toP) env = _
    rw [evalP_addP, NE.toP_sound env a, NE.toP_sound env b]; rfl
  | .mul a b => by
    show evalP (mulP a.toP b.toP) env = _
    rw [evalP_mulP, NE.toP_sound env a, NE.toP_sound env b]; rfl
  | .pow a k => by
    show evalP (powP a.toP k) env = _
    rw [evalP_powP, NE.toP_sound env a]; rfl

/-- Kernel-checkable test that two `Nat` expressions are the same polynomial. -/
def NE.same (a b : NE) : Bool := beqP a.toP b.toP

theorem NE.identity (a b : NE) (h : NE.same a b = true) (env : Nat → Nat) :
    a.eval env = b.eval env := by
  rw [← NE.toP_sound env a, ← NE.toP_sound env b, beqP_sound _ _ h]

/-- Environment with two named variables. -/
def env2 (x y : Nat) : Nat → Nat
  | 0 => x
  | 1 => y
  | _ + 2 => 0

/-- Environment with four named variables. -/
def env4 (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ + 4 => 0

/-! ## Part 0d. `Int` through `Int.subNatNat` -/

theorem sub_add_add (m n : Nat) : ∀ k, (n + k) - (m + k) = n - m
  | 0 => rfl
  | k + 1 => by
    show Nat.succ (n + k) - Nat.succ (m + k) = n - m
    rw [Nat.succ_sub_succ_eq_sub, sub_add_add m n k]

theorem sNN_cancel (m n k : Nat) : Int.subNatNat (m + k) (n + k) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [sub_add_add, sub_add_add]

theorem sNN_eq {m n p q : Nat} (h : m + q = n + p) : Int.subNatNat m n = Int.subNatNat p q := by
  rw [← sNN_cancel m n q, h, Nat.add_comm n p, Nat.add_comm n q, sNN_cancel]

theorem sub_zero_restore : ∀ (m n : Nat), n - m = 0 → m = n + (m - n)
  | m, 0, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | 0, n + 1, h => Nat.noConfusion h
  | m + 1, n + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub] at h
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_right_comm, ← sub_zero_restore m n h]

theorem sub_succ_restore : ∀ (m n k : Nat), n - m = k + 1 → n = m + (k + 1)
  | 0, n, k, h => by rw [Nat.sub_zero] at h; rw [Nat.zero_add, h]
  | m + 1, 0, k, h => by rw [Nat.zero_sub] at h; exact Nat.noConfusion h
  | m + 1, n + 1, k, h => by
    rw [Nat.succ_sub_succ_eq_sub] at h
    rw [Nat.add_right_comm, ← sub_succ_restore m n k h]

theorem sNN_cases (m n : Nat) :
    (∃ a, m = n + a ∧ Int.subNatNat m n = Int.ofNat a) ∨
    (∃ a, n = m + (a + 1) ∧ Int.subNatNat m n = Int.negSucc a) := by
  cases h : n - m with
  | zero => exact Or.inl ⟨m - n, sub_zero_restore m n h, Int.subNatNat_of_sub_eq_zero h⟩
  | succ k => exact Or.inr ⟨k, sub_succ_restore m n k h, Int.subNatNat_of_sub_eq_succ h⟩

theorem sNN_zero (a : Nat) : Int.subNatNat a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem sNN_negSucc (a : Nat) : Int.subNatNat 0 (a + 1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negOfNat_eq : ∀ k : Nat, Int.negOfNat k = Int.subNatNat 0 k
  | 0 => rfl
  | k + 1 => (sNN_negSucc k).symm

instance : Add NE := ⟨NE.add⟩
instance : Mul NE := ⟨NE.mul⟩
instance : HPow NE Nat NE := ⟨NE.pow⟩
instance (n : Nat) : OfNat NE n := ⟨.const n⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096



theorem sNN_add (m n p q : Nat) :
    Int.subNatNat m n + Int.subNatNat p q = Int.subNatNat (m + p) (n + q) := by
  let A := NE.var 0
  let M := NE.var 1
  let B := NE.var 2
  let P := NE.var 3
  rcases sNN_cases m n with ⟨a, ha, e1⟩ | ⟨a, ha, e1⟩ <;>
    rcases sNN_cases p q with ⟨b, hb, e2⟩ | ⟨b, hb, e2⟩ <;> rw [e1, e2] <;> subst ha <;> subst hb
  · show Int.ofNat (a + b) = _
    rw [← sNN_zero]; apply sNN_eq
    exact NE.identity (A + B + (M + P))
      (0 + ((M + A) + (P + B))) (by decide +kernel) (env4 a n b q)
  · show Int.subNatNat a (b + 1) = _
    apply sNN_eq
    exact NE.identity (A + (M + (P + (B + 1))))
      (B + 1 + ((M + A) + P)) (by decide +kernel) (env4 a n b p)
  · show Int.subNatNat b (a + 1) = _
    apply sNN_eq
    exact NE.identity (B + ((M + (A + 1)) + P))
      (A + 1 + (M + (P + B))) (by decide +kernel) (env4 a m b q)
  · show Int.negSucc (a + b + 1) = _
    rw [← sNN_negSucc]; apply sNN_eq
    exact NE.identity (0 + ((M + (A + 1)) + (P + (B + 1))))
      (A + B + 1 + 1 + (M + P)) (by decide +kernel) (env4 a m b p)

theorem sNN_mul (m n p q : Nat) :
    Int.subNatNat m n * Int.subNatNat p q
      = Int.subNatNat (m * p + n * q) (m * q + n * p) := by
  let A := NE.var 0
  let M := NE.var 1
  let B := NE.var 2
  let P := NE.var 3
  rcases sNN_cases m n with ⟨a, ha, e1⟩ | ⟨a, ha, e1⟩ <;>
    rcases sNN_cases p q with ⟨b, hb, e2⟩ | ⟨b, hb, e2⟩ <;> rw [e1, e2] <;> subst ha <;> subst hb
  · show Int.ofNat (a * b) = _
    rw [← sNN_zero]; apply sNN_eq
    exact NE.identity (A * B + ((M + A) * P + M * (P + B)))
      (0 + ((M + A) * (P + B) + M * P)) (by decide +kernel) (env4 a n b q)
  · show Int.negOfNat (a * (b + 1)) = _
    rw [negOfNat_eq]; apply sNN_eq
    exact NE.identity (0 + ((M + A) * (P + (B + 1)) + M * P))
      (A * (B + 1) + ((M + A) * P + M * (P + (B + 1)))) (by decide +kernel) (env4 a n b p)
  · show Int.negOfNat ((a + 1) * b) = _
    rw [negOfNat_eq]; apply sNN_eq
    exact NE.identity (0 + (M * P + (M + (A + 1)) * (P + B)))
      ((A + 1) * B + (M * (P + B) + (M + (A + 1)) * P)) (by decide +kernel) (env4 a m b q)
  · show Int.ofNat ((a + 1) * (b + 1)) = _
    rw [← sNN_zero]; apply sNN_eq
    exact NE.identity ((A + 1) * (B + 1) + (M * (P + (B + 1)) + (M + (A + 1)) * P))
      (0 + (M * P + (M + (A + 1)) * (P + (B + 1)))) (by decide +kernel) (env4 a m b p)

theorem sNN_neg (m n : Nat) : -Int.subNatNat m n = Int.subNatNat n m := by
  let A := NE.var 0
  let M := NE.var 1
  rcases sNN_cases m n with ⟨a, ha, e1⟩ | ⟨a, ha, e1⟩ <;> rw [e1] <;> subst ha
  · show Int.negOfNat a = _
    rw [negOfNat_eq]; apply sNN_eq
    exact NE.identity (0 + ((M + A)))
      (A + (M)) (by decide +kernel) (env2 a n)
  · show Int.ofNat (a + 1) = _
    rw [← sNN_zero]; apply sNN_eq
    exact NE.identity (A + 1 + (M))
      (0 + ((M + (A + 1)))) (by decide +kernel) (env2 a m)


/-! ## Ternary kernel and fourth moment -/

/-- Two bits encode the three symbols as 00, 10 and 01. -/
structure Bits where
  lo : Bool
  hi : Bool
  deriving DecidableEq

instance : HXor Bits Bits Bits := ⟨fun a b => ⟨a.lo != b.lo, a.hi != b.hi⟩⟩
instance : OfNat Bits 0 := ⟨⟨false,false⟩⟩

inductive Trit where
  | zero | one | two
  deriving DecidableEq

def emb : Trit → Bits
  | .zero => 0
  | .one => ⟨true,false⟩
  | .two => ⟨false,true⟩

theorem pairing (a b c d : Trit) :
    emb a ^^^ emb b ^^^ emb c ^^^ emb d = 0 ↔
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem threeSymbols (a b c d : Trit) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    emb a ^^^ emb b ^^^ emb c ^^^ emb d ≠ 0 := by
  intro h
  rcases (pairing a b c d).mp h with h | h | h
  · exact ab h.1
  · exact ac h.1
  · exact bc h.2

def tetra (i : Nat) : List Nat :=
  let a := i / 3
  let b := i % 3
  [a, b, (a + b) % 3, (a + 2*b) % 3]

def words := (List.range 9).map tetra

def separates : List Nat → List Nat → List Nat → Bool
  | a::as, b::bs, c::cs =>
    (a != b && a != c && b != c) || separates as bs cs
  | [], _, _ => false
  | _::_, [], _ => false
  | _::_, _::_, [] => false

def triples (xs : List (List Nat)) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if decide (a < b) && decide (b < c) then some (a,b,c) else none

theorem trifferent :
    words.length = 9 ∧ (triples words).length = 84 ∧
    (triples words).all (fun t => separates t.1 t.2.1 t.2.2) = true := by decide +kernel

def weight (xs : List Nat) := (xs.filter (· != 0)).length

theorem tetraWeights : words.map weight = [0,3,3,3,3,3,3,3,3] := by decide +kernel

/-- Base-four digits index the four local characters. -/
def freq (i : Nat) := [i % 4, i / 4 % 4, i / 16 % 4, i / 64]

def character : List Nat → List Nat → Int
  | [], _ => 1
  | _::_, [] => 1
  | v::vs, a::as =>
    let bit := if a == 1 then v % 2 else if a == 2 then v / 2 else 0
    (if bit == 0 then 1 else -1) * character vs as

def fourthCoeff (k : Nat) : Nat :=
  ((List.range 256).map fun i =>
    if weight (freq i) == k then
      ((words.map (character (freq i))).sum.natAbs)^4
    else 0).sum

theorem spectrum : (List.range 5).map fourthCoeff = [6561,972,54,28332,21681] := by
  decide +kernel

def moment (p q : Nat) :=
  6561*q^4 + 972*p*q^3 + 54*p^2*q^2 + 28332*p^3*q + 21681*p^4

theorem tetraThird : moment 1 3 = 8208 * 3^4 ∧ 729 * (2*3 + 2*1)^4 = 36864 * 3^4 ∧
    8208 ≤ 36864 ∧ 8208 * 256 = 36864 * 57 := by decide +kernel

theorem fullCube : 82^4 * 81 > 9 * 8^4 * 81^2 ∧
    82^4 = 45212176 ∧ 9 * 8^4 * 81 = 2985984 ∧ 82 ≤ 216 := by decide +kernel

theorem restore : ∀ (p q : Nat), p ≤ q → q = p + (q - p)
  | 0, q, _ => by rw [Nat.sub_zero, Nat.zero_add]
  | p+1, 0, h => False.elim (Nat.not_succ_le_zero p h)
  | p+1, q+1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_right_comm, ← restore p q (Nat.le_of_succ_le_succ h)]

theorem decomposition (p q : Nat) (h : p ≤ q) :
    729*(2*q+2*p)^4 = moment p q +
    (5103*q^4 + 45684*p*q^3 + 69930*p^2*q^2 + 8307*p^3*q + 10017*p^3*(q-p)) := by
  generalize hd : q - p = d
  have eq := restore p q h
  rw [hd] at eq
  rw [eq]
  let P := NE.var 0
  let Q := P + NE.var 1
  exact NE.identity (729*(2*Q+2*P)^4)
    ((6561*Q^4 + 972*P*Q^3 + 54*P^2*Q^2 + 28332*P^3*Q + 21681*P^4) +
     (5103*Q^4 + 45684*P*Q^3 + 69930*P^2*Q^2 + 8307*P^3*Q + 10017*P^3*NE.var 1))
    (by decide +kernel) (env2 p d)

theorem tetraBound (p q : Nat) (h : p ≤ q) :
    6561*q^4 + 972*p*q^3 + 54*p^2*q^2 + 28332*p^3*q + 21681*p^4 ≤
    729*(2*q+2*p)^4 := by
  rw [decomposition p q h]
  exact Nat.le_add_right _ _

theorem momentFromSpectrum (p q : Nat) :
    fourthCoeff 0*q^4 + fourthCoeff 1*p*q^3 + fourthCoeff 2*p^2*q^2 +
    fourthCoeff 3*p^3*q + fourthCoeff 4*p^4 = moment p q := by
  have h := spectrum
  change [fourthCoeff 0, fourthCoeff 1, fourthCoeff 2, fourthCoeff 3, fourthCoeff 4] = _ at h
  have h0 := List.cons.inj h
  have h1 := List.cons.inj h0.2
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  rw [h0.1, h1.1, h2.1, h3.1, h4.1]
  rfl

/-! ## Binary symmetric channel. All numerators use denominator (u² + v²)ⁿ. -/

theorem r3Half (u v : Nat) (h : u ≤ v) :
    3*u^4*v^2 + u^6 ≤ 4*u^3*v^3 := by
  let U := NE.var 0
  let V := NE.var 1
  have left : 3*u^4*v^2 + u^6 = 3*u^3*u*v^2 + u^3*u^3 :=
    by exact NE.identity (3*U^4*V^2 + U^6) (3*U^3*U*V^2 + U^3*U^3) (by decide +kernel) (env2 u v)
  have right : 4*u^3*v^3 = 3*u^3*v*v^2 + u^3*v^3 :=
    by exact NE.identity (4*U^3*V^3) (3*U^3*V*V^2 + U^3*V^3) (by decide +kernel) (env2 u v)
  rw [left, right]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem r3Bound (u v : Nat) (h : u ≤ v) :
    3*u^4*v^2 + u^6 ≤ 8*u^3*v^3 :=
  Nat.le_trans (r3Half u v h)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))

theorem r3Strict (u v : Nat) (hu : 0 < u) (h : u ≤ v) :
    3*u^4*v^2 + u^6 < 8*u^3*v^3 :=
  Nat.lt_of_le_of_lt (r3Half u v h)
    (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by decide : 4 < 8) (Nat.pow_pos hu))
      (Nat.pow_pos (Nat.lt_of_lt_of_le hu h)))

theorem r3Subcritical (u v : Nat) (h : u ≤ v) :
    3 * (3*u^4*v^2 + u^6)^2 ≤ (8*u^3*v^3)^2 := by
  let U := NE.var 0
  let V := NE.var 1
  have eq : (8*u^3*v^3)^2 = 4 * (4*u^3*v^3)^2 :=
    by exact NE.identity ((8*U^3*V^3)^2) (4 * (4*U^3*V^3)^2) (by decide +kernel) (env2 u v)
  rw [eq]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (r3Half u v h) _)

def r5Error (u v : Nat) := 10*u^6*v^4 + 5*u^8*v^2 + u^10

theorem r5Separation :
    5 * (r5Error 1 2)^2 = 163805 ∧ ((2*1*2)^5)^2 = 1048576 ∧
    5 * (r5Error 1 2)^2 ≤ ((2*1*2)^5)^2 ∧
    5 * (r5Error 1 1)^2 = 1280 ∧ ((2*1*1)^5)^2 = 1024 ∧
    5 * (r5Error 1 1)^2 > ((2*1*1)^5)^2 := by decide +kernel

/-- Binary rows are packed into naturals, least significant bit first. -/
def bitXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, b => (a+b)%2 + 2 * bitXor k (a/2) (b/2)

def span (n : Nat) : List Nat → List Nat
  | [] => [0]
  | r::rs =>
    let cs := span n rs
    cs ++ cs.map (bitXor n r)

def wt : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, a => a%2 + wt k (a/2)

/-- Ties count as errors. The zero codeword is the first element of the span. -/
def witness (n : Nat) (rows : List Nat) (u v : Nat) : Bool :=
  let cs := (span n rows).drop 1
  let errors := (List.range (2^n)).filter fun e =>
    cs.any fun c => decide (wt n (bitXor n e c) ≤ wt n e)
  let pe := (errors.map fun e => u^(2*wt n e) * v^(2*(n-wt n e))).sum
  let energy := (cs.map fun c => (2*u*v)^(wt n c) * (u^2+v^2)^(n-wt n c)).sum
  decide (pe ≤ energy)

def fivePairs (n : Nat) (rows : List Nat) :=
  [(1,2),(1,3),(1,4),(2,3),(1,5)].all fun uv => witness n rows uv.1 uv.2

theorem repetitionWitnesses :
    fivePairs 3 [7] = true ∧ fivePairs 5 [31] = true ∧ fivePairs 7 [127] = true := by
  decide +kernel

theorem hammingWitnesses : fivePairs 7 [0b1000110,0b0100101,0b0010011,0b0001111] = true := by
  decide +kernel

theorem simplexWitnesses : fivePairs 7 [0b1011010,0b0111001,0b1101100] = true := by
  decide +kernel

theorem extendedWitnesses :
    fivePairs 8 [0b10001101,0b01001011,0b00100111,0b00011110] = true := by
  decide +kernel

/-! Signed expressions are pairs of nonnegative expressions. -/
structure Diff where
  pos : NE
  neg : NE

instance : Add Diff := ⟨fun a b => ⟨a.pos + b.pos, a.neg + b.neg⟩⟩
instance : Neg Diff := ⟨fun a => ⟨a.neg, a.pos⟩⟩
instance : Sub Diff := ⟨fun a b => a + -b⟩
instance : Mul Diff := ⟨fun a b =>
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩⟩
instance (n : Nat) : OfNat Diff n := ⟨⟨.const n, 0⟩⟩

def Diff.pow (a : Diff) : Nat → Diff
  | 0 => 1
  | k + 1 => a.pow k * a

instance : HPow Diff Nat Diff := ⟨Diff.pow⟩

def Diff.eval (e : Nat → Nat) (a : Diff) :=
  Int.subNatNat (a.pos.eval e) (a.neg.eval e)

theorem Diff.add (e : Nat → Nat) (a b : Diff) :
    (a + b).eval e = a.eval e + b.eval e := (sNN_add _ _ _ _).symm

theorem Diff.sub (e : Nat → Nat) (a b : Diff) :
    (a - b).eval e = a.eval e - b.eval e := by
  change (a + -b).eval e = _
  rw [Diff.add, Int.sub_eq_add_neg]
  exact congrArg (a.eval e + ·) (sNN_neg _ _).symm

theorem Diff.mul (e : Nat → Nat) (a b : Diff) :
    (a * b).eval e = a.eval e * b.eval e := (sNN_mul _ _ _ _).symm

theorem neg_product (m n : Nat) :
    Int.negOfNat m * Int.negSucc n = Int.ofNat (m * (n + 1)) := by
  cases m with
  | zero => rw [Nat.zero_mul]; change Int.negOfNat (0 * (n + 1)) = _; rw [Nat.zero_mul]; rfl
  | succ m => rfl

theorem small_power (z : Int) (k : Nat) (h : k < 8) : z ^ (k + 1) = z ^ k * z := by
  cases z with
  | ofNat => rfl
  | negSucc a =>
    cases k
    · rfl
    rename_i k
    cases k
    · exact (neg_product ((a + 1) ^ 1) a).symm
    rename_i k
    cases k
    · rfl
    rename_i k
    cases k
    · exact (neg_product ((a + 1) ^ 3) a).symm
    rename_i k
    cases k
    · rfl
    rename_i k
    cases k
    · exact (neg_product ((a + 1) ^ 5) a).symm
    rename_i k
    cases k
    · rfl
    rename_i k
    cases k
    · exact (neg_product ((a + 1) ^ 7) a).symm
    rename_i k
    have h0 := Nat.zero_le k
    have h4 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ h0)))
    have h8 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ h4)))
    exact False.elim (Nat.not_lt_of_ge h8 h)

theorem Diff.power (e : Nat → Nat) (a : Diff) (k : Nat) (h : k ≤ 8) :
    (a ^ k).eval e = a.eval e ^ k := by
  induction k with
  | zero => cases a.eval e <;> rfl
  | succ k ih =>
    change (a ^ k * a).eval e = _
    rw [Diff.mul, ih (Nat.le_of_lt h), small_power _ k h]

theorem Diff.identity (a b : Diff)
    (h : NE.same (a.pos + b.neg) (a.neg + b.pos) = true) (e : Nat → Nat) :
    a.eval e = b.eval e :=
  sNN_eq (NE.identity _ _ h e)

/-- Fixing signs leaves just two magnitude variables during normalization. -/
def signedVar (i : Nat) : Bool → Diff
  | false => ⟨.var i, 0⟩
  | true => ⟨0, .var i⟩

theorem represent (x : Int) : ∃ s m, ∀ e : Nat → Nat, ∀ i,
    e i = m → (signedVar i s).eval e = x := by
  cases x with
  | ofNat a =>
    refine ⟨false, a, ?_⟩
    intro e i h
    change Int.subNatNat (e i) 0 = _
    rw [h, sNN_zero]
  | negSucc a =>
    refine ⟨true, a + 1, ?_⟩
    intro e i h
    change Int.subNatNat 0 (e i) = _
    rw [h, sNN_negSucc]

def sameSigned (l r : Diff → Diff → Diff) (s t : Bool) :=
  let a := l (signedVar 0 s) (signedVar 1 t)
  let b := r (signedVar 0 s) (signedVar 1 t)
  NE.same (a.pos + b.neg) (a.neg + b.pos)

theorem signedIdentity (l r : Diff → Diff → Diff)
    (h : ∀ s t, sameSigned l r s t = true) (s t : Bool) (e : Nat → Nat) :
    (l (signedVar 0 s) (signedVar 1 t)).eval e =
    (r (signedVar 0 s) (signedVar 1 t)).eval e :=
  Diff.identity _ _ (h s t) e

/-! ## MacWilliams transforms -/
theorem macTetra (x y : Int) :
    (x + 2*y)^4 + 8*(x + 2*y)*(x - y)^3 = 9 * (x^4 + 8*x*y^3) := by
  obtain ⟨s,m,hx⟩ := represent x
  obtain ⟨t,n,hy⟩ := represent y
  have h := signedIdentity (fun X Y => (X + 2*Y)^4 + 8*(X + 2*Y)*(X - Y)^3)
    (fun X Y => 9 * (X^4 + 8*X*Y^3))
    (by intro a b; cases a <;> cases b <;> decide +kernel) s t (env2 m n)
  repeat first | rw [Diff.add] at h | rw [Diff.mul] at h | rw [Diff.sub] at h
               | rw [Diff.power _ _ _ (by decide)] at h
  rw [← hx (env2 m n) 0 rfl, ← hy (env2 m n) 1 rfl]
  exact h

theorem macExtended (x y : Int) :
    (x + y)^8 + 14*(x + y)^4*(x - y)^4 + (x - y)^8 =
      16 * (x^8 + 14*x^4*y^4 + y^8) := by
  obtain ⟨s,m,hx⟩ := represent x
  obtain ⟨t,n,hy⟩ := represent y
  have h := signedIdentity (fun X Y => (X + Y)^8 + 14*(X + Y)^4*(X - Y)^4 + (X - Y)^8)
    (fun X Y => 16 * (X^8 + 14*X^4*Y^4 + Y^8))
    (by intro a b; cases a <;> cases b <;> decide +kernel) s t (env2 m n)
  repeat first | rw [Diff.add] at h | rw [Diff.mul] at h | rw [Diff.sub] at h
               | rw [Diff.power _ _ _ (by decide)] at h
  rw [← hx (env2 m n) 0 rfl, ← hy (env2 m n) 1 rfl]
  exact h

theorem macHamming (x y : Int) :
    (x + y)^7 + 7*(x + y)^4*(x - y)^3 + 7*(x + y)^3*(x - y)^4 + (x - y)^7 =
      16 * (x^7 + 7*x^3*y^4) := by
  obtain ⟨s,m,hx⟩ := represent x
  obtain ⟨t,n,hy⟩ := represent y
  have h := signedIdentity (fun X Y => (X + Y)^7 + 7*(X + Y)^4*(X - Y)^3 + 7*(X + Y)^3*(X - Y)^4 + (X - Y)^7)
    (fun X Y => 16 * (X^7 + 7*X^3*Y^4))
    (by intro a b; cases a <;> cases b <;> decide +kernel) s t (env2 m n)
  repeat first | rw [Diff.add] at h | rw [Diff.mul] at h | rw [Diff.sub] at h
               | rw [Diff.power _ _ _ (by decide)] at h
  rw [← hx (env2 m n) 0 rfl, ← hy (env2 m n) 1 rfl]
  exact h

theorem macSimplex (x y : Int) :
    (x + y)^7 + 7*(x + y)^3*(x - y)^4 =
      8 * (x^7 + 7*x^4*y^3 + 7*x^3*y^4 + y^7) := by
  obtain ⟨s,m,hx⟩ := represent x
  obtain ⟨t,n,hy⟩ := represent y
  have h := signedIdentity (fun X Y => (X + Y)^7 + 7*(X + Y)^3*(X - Y)^4)
    (fun X Y => 8 * (X^7 + 7*X^4*Y^3 + 7*X^3*Y^4 + Y^7))
    (by intro a b; cases a <;> cases b <;> decide +kernel) s t (env2 m n)
  repeat first | rw [Diff.add] at h | rw [Diff.mul] at h | rw [Diff.sub] at h
               | rw [Diff.power _ _ _ (by decide)] at h
  rw [← hx (env2 m n) 0 rfl, ← hy (env2 m n) 1 rfl]
  exact h

/-- For x ≠ 0, the right side divided by 8*x^7 is 1+B for Hamming,
    at crossover u²/x and Bhattacharyya parameter y/x. -/
theorem hammingPairEnergy (u v : Int) :
    let x := u^2 + v^2
    let y := 2*u*v
    (x+y)^7 + 7*(x+y)^3*(x-y)^4 = 8*(x^7 + 7*x^4*y^3 + 7*x^3*y^4 + y^7) :=
  macSimplex (u^2 + v^2) (2*u*v)

end TrifferenceBscCoding
