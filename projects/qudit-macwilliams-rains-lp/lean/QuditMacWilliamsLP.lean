/-!
# QuditMacWilliamsLP — non-binary qudit Shor–Laflamme / MacWilliams–Rains LP

Pure `Init` (no Mathlib), Lean `v4.36.0`.  Every declaration is axiom-free (`#print axioms` = `[]`):
no `propext`, no `Classical.choice`, no `Quot.sound`.  To achieve that, all reasoning is over `Nat`:
the signed Krawtchouk polynomial `K_j(i; n, Q)` (Pauli alphabet `Q = q²`) is split into its exact
positive part `krawP` (even `r`) and negative part `krawN` (odd `r`), so every LP row becomes a
`Nat` inequality `Σ rhs_i A_i ≤ Σ lhs_i A_i`.  Weight enumerators `A_i` are counts, hence `Nat`.

Homogenised Shor–Laflamme row (stabilizer normalisation `K = q^k`, `A_0 = 1`):
  `T_j(A) = K Σ_i A_i K_j(i) − q^n A_j = q^n (B_j − A_j)`,  `T_j = 0` for `j < d`, `T_j ≥ 0` for `j ≤ n`.
Rains shadow row (sign `(-1)^i`; a *valid* necessary condition for `q = 2` only):
  `S_j(A) = Σ_i (-1)^i A_i K_j(i) ≥ 0`.
Data below is generated verbatim from `QUDIT_MACWILLIAMS_LP_CERT.json` (exact-ℤ verifier).
-/

namespace QuditMacWilliamsLP

/-! ## 1. Finite sums over `Nat` (axiom-free algebra) -/

/-- `sumN f N = Σ_{i<N} f i`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumN f k + f k

/-- `dot c A n = Σ_{i ≤ n} c_i A_i`. -/
def dot (c A : Nat → Nat) (n : Nat) : Nat := sumN (fun i => c i * A i) (n + 1)

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.left_distrib, ih]

theorem right_distrib' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]

theorem sumN_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ N, sumN f N = sumN g N
  | 0 => rfl
  | N + 1 => by
    show sumN f N + f N = sumN g N + g N
    rw [sumN_congr h N, h N]

theorem sumN_add (f g : Nat → Nat) : ∀ N, sumN (fun i => f i + g i) N = sumN f N + sumN g N
  | 0 => rfl
  | N + 1 => by
    show sumN (fun i => f i + g i) N + (f N + g N) = (sumN f N + f N) + (sumN g N + g N)
    rw [sumN_add f g N, add4]

theorem sumN_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ N, sumN (fun i => c * f i) N = c * sumN f N
  | 0 => rfl
  | N + 1 => by
    show sumN (fun i => c * f i) N + c * f N = c * (sumN f N + f N)
    rw [sumN_mul_left c f N, Nat.left_distrib]

theorem sumN_zero_of_lt {f : Nat → Nat} : ∀ N, (∀ i, i < N → f i = 0) → sumN f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show sumN f N + f N = 0
    rw [sumN_zero_of_lt N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem sumN_le {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) : ∀ N, sumN f N ≤ sumN g N
  | 0 => Nat.le_refl 0
  | N + 1 => Nat.add_le_add (sumN_le h N) (h N)

theorem sumN_lt {f g : Nat → Nat} (n : Nat) (h0 : f 0 < g 0)
    (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) : ∀ N, N ≤ n → sumN f (N + 1) < sumN g (N + 1)
  | 0, _ => by
    show 0 + f 0 < 0 + g 0
    rw [Nat.zero_add, Nat.zero_add]; exact h0
  | N + 1, hN =>
    Nat.add_lt_add_of_lt_of_le (sumN_lt n h0 h N (Nat.le_of_succ_le hN))
      (h (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) hN)

theorem dot_lt {α β A : Nat → Nat} (n : Nat) (hA0 : A 0 = 1) (h0 : α 0 < β 0)
    (h : ∀ i, i ≤ n → α i ≤ β i) : dot α A n < dot β A n :=
  sumN_lt (f := fun i => α i * A i) (g := fun i => β i * A i) n
    (by show α 0 * A 0 < β 0 * A 0; rw [hA0, Nat.mul_one, Nat.mul_one]; exact h0)
    (fun i _ hi => Nat.mul_le_mul_right (A i) (h i hi)) n (Nat.le_refl n)

/-! ## 2. Bool helpers -/

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem bimp {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h | exact Bool.noConfusion ha

/-- `allUpTo p N = p 0 && … && p (N-1)`. -/
def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allUpTo p k && p k

theorem allUpTo_sound {p : Nat → Bool} : ∀ N, allUpTo p N = true → ∀ i, i < N → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact allUpTo_sound N (band_l h) i hlt
    | inr heq => rw [heq]; exact band_r h

/-- List lookup with default `0`. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, i + 1 => nth t i

def nthZ : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, i + 1 => nthZ t i

/-! ## 3. Exact Q-ary Krawtchouk polynomials -/

/-- Binomial coefficient (exact multiplicative recursion; `binom n k = 0` for `k > n`). -/
def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binom n k * (n - k) / (k + 1)

/-- `(Q-1)^{j-r} C(i,r) C(n-i,j-r)`. -/
def krawTerm (Q n j i r : Nat) : Nat := (Q - 1) ^ (j - r) * binom i r * binom (n - i) (j - r)

/-- Positive part of `K_j(i; n, Q)` (even `r`). -/
def krawP (Q n j i : Nat) : Nat :=
  sumN (fun r => cond (Nat.beq (r % 2) 0) (krawTerm Q n j i r) 0) (j + 1)

/-- Negative part of `K_j(i; n, Q)` (odd `r`). -/
def krawN (Q n j i : Nat) : Nat :=
  sumN (fun r => cond (Nat.beq (r % 2) 0) 0 (krawTerm Q n j i r)) (j + 1)

/-- Signed Krawtchouk `K_j(i) = Σ_r (-1)^r (Q-1)^{j-r} C(i,r) C(n-i,j-r) = krawP − krawN`. -/
def kraw (Q n j i : Nat) : Int := (krawP Q n j i : Int) - (krawN Q n j i : Int)

/-- Integer sums. -/
def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumZ f k + f k

/-! ## 4. The LP rows (Nat-split) and the feasibility predicate -/

/-- Shor–Laflamme row, positive side: `K · K⁺_j(i)`. -/
def slL (n K q j : Nat) (i : Nat) : Nat := K * krawP (q * q) n j i
/-- Shor–Laflamme row, negative side: `K · K⁻_j(i) + q^n [i = j]`. -/
def slR (n K q j : Nat) (i : Nat) : Nat := K * krawN (q * q) n j i + cond (Nat.beq i j) (q ^ n) 0
/-- Naive Rains shadow row `(-1)^i K_j(i)`, positive side. -/
def shL (n q j : Nat) (i : Nat) : Nat :=
  cond (Nat.beq (i % 2) 0) (krawP (q * q) n j i) (krawN (q * q) n j i)
/-- Naive Rains shadow row, negative side. -/
def shR (n q j : Nat) (i : Nat) : Nat :=
  cond (Nat.beq (i % 2) 0) (krawN (q * q) n j i) (krawP (q * q) n j i)
def unitRow (j : Nat) (i : Nat) : Nat := cond (Nat.beq i j) 1 0
def zeroRow (_ : Nat) : Nat := 0

/-- Exact LP feasibility of an `[[n, K, d]]_q` enumerator `A` (Shor–Laflamme rows, optional naive
Rains shadow rows, optional purity rows). -/
structure LPValid (n K d q : Nat) (shadow pure : Bool) (A : Nat → Nat) : Prop where
  a0 : A 0 = 1
  slGe : ∀ j, j ≤ n → dot (slR n K q j) A n ≤ dot (slL n K q j) A n
  slEq : ∀ j, j < d → j ≤ n → dot (slL n K q j) A n ≤ dot (slR n K q j) A n
  shGe : shadow = true → ∀ j, j ≤ n → dot (shR n q j) A n ≤ dot (shL n q j) A n
  pureZ : pure = true → ∀ j, 1 ≤ j → j < d → A j = 0

/-- Shor–Laflamme qudit enumerator: `A_0 = 1`, `B_j = A_j (j < d)`, `B_j ≥ A_j ≥ 0`. -/
def ValidQuditEnumerator (n K d q : Nat) (A : Nat → Nat) : Prop := LPValid n K d q false false A

/-! ## 5. Directed rows and the exact Farkas certificate checker -/

inductive DirRow where
  | slGe (j : Nat)   -- `T_j ≥ 0`
  | slLe (j : Nat)   -- `T_j ≤ 0`  (only `j < d`)
  | shGe (j : Nat)   -- `S_j ≥ 0`  (only with shadow)
  | unitGe (j : Nat) -- `A_j ≥ 0`
  | pureLe (j : Nat) -- `A_j ≤ 0`  (only pure, `1 ≤ j < d`)

def DirRow.ok (n d : Nat) (shadow pure : Bool) : DirRow → Bool
  | .slGe j => Nat.ble j n
  | .slLe j => Nat.ble (j + 1) d && Nat.ble j n
  | .shGe j => shadow && Nat.ble j n
  | .unitGe _ => true
  | .pureLe j => (pure && Nat.ble 1 j) && Nat.ble (j + 1) d

def rowL (n K q : Nat) : DirRow → Nat → Nat
  | .slGe j => slL n K q j
  | .slLe j => slR n K q j
  | .shGe j => shL n q j
  | .unitGe j => unitRow j
  | .pureLe _ => zeroRow

def rowR (n K q : Nat) : DirRow → Nat → Nat
  | .slGe j => slR n K q j
  | .slLe j => slL n K q j
  | .shGe j => shR n q j
  | .unitGe _ => zeroRow
  | .pureLe j => unitRow j

/-- Combined left coefficient `α_i = Σ μ · lhs_i`. -/
def combL (n K q : Nat) : List (DirRow × Nat) → Nat → Nat
  | [], _ => 0
  | (r, μ) :: t, i => μ * rowL n K q r i + combL n K q t i

/-- Combined right coefficient `β_i = Σ μ · rhs_i`. -/
def combR (n K q : Nat) : List (DirRow × Nat) → Nat → Nat
  | [], _ => 0
  | (r, μ) :: t, i => μ * rowR n K q r i + combR n K q t i

def certOK (n d : Nat) (shadow pure : Bool) : List (DirRow × Nat) → Bool
  | [] => true
  | (r, _) :: t => r.ok n d shadow pure && certOK n d shadow pure t

/-- Farkas check: rows admissible, `c_0 = α_0 − β_0 < 0`, `c_i = α_i − β_i ≤ 0`. -/
def checkCert (n K d q : Nat) (shadow pure : Bool) (cert : List (DirRow × Nat)) : Bool :=
  (certOK n d shadow pure cert && Nat.ble (combL n K q cert 0 + 1) (combR n K q cert 0)) &&
    allUpTo (fun i => Nat.ble (combL n K q cert i) (combR n K q cert i)) (n + 1)

/-- Signed combined coefficients `c_i = α_i − β_i` (to compare with the JSON). -/
def combZ (n K q : Nat) (cert : List (DirRow × Nat)) : List Int :=
  (List.range (n + 1)).map (fun i => (combL n K q cert i : Int) - (combR n K q cert i : Int))

def wsum (F : DirRow → Nat) : List (DirRow × Nat) → Nat
  | [] => 0
  | (r, μ) :: t => μ * F r + wsum F t

theorem dot_zeroRow (A : Nat → Nat) (n : Nat) : dot zeroRow A n = 0 :=
  sumN_zero_of_lt (n + 1) (fun i _ => Nat.zero_mul (A i))

theorem unit_term_zero (j i : Nat) (A : Nat → Nat) (h : A j = 0) : unitRow j i * A i = 0 := by
  unfold unitRow
  cases hb : Nat.beq i j with
  | false => exact Nat.zero_mul _
  | true =>
    have hij : i = j := Nat.eq_of_beq_eq_true hb
    show 1 * A i = 0
    rw [Nat.one_mul, hij]; exact h

theorem row_holds {n K d q : Nat} {shadow pure : Bool} {A : Nat → Nat}
    (hA : LPValid n K d q shadow pure A) :
    ∀ r : DirRow, r.ok n d shadow pure = true → dot (rowR n K q r) A n ≤ dot (rowL n K q r) A n
  | .slGe j, hr => hA.slGe j (Nat.le_of_ble_eq_true hr)
  | .slLe j, hr => hA.slEq j (Nat.le_of_ble_eq_true (band_l hr)) (Nat.le_of_ble_eq_true (band_r hr))
  | .shGe j, hr => hA.shGe (band_l hr) j (Nat.le_of_ble_eq_true (band_r hr))
  | .unitGe j, _ => by
    show dot zeroRow A n ≤ dot (unitRow j) A n
    rw [dot_zeroRow]; exact Nat.zero_le _
  | .pureLe j, hr => by
    show dot (unitRow j) A n ≤ dot zeroRow A n
    have hj : A j = 0 := hA.pureZ (band_l (band_l hr)) j (Nat.le_of_ble_eq_true (band_r (band_l hr)))
      (Nat.le_of_ble_eq_true (band_r hr))
    have hz : dot (unitRow j) A n = 0 := sumN_zero_of_lt (n + 1) (fun i _ => unit_term_zero j i A hj)
    rw [hz, dot_zeroRow]; exact Nat.le_refl 0

theorem wsum_le {n K d q : Nat} {shadow pure : Bool} {A : Nat → Nat}
    (hA : LPValid n K d q shadow pure A) : ∀ cert, certOK n d shadow pure cert = true →
      wsum (fun r => dot (rowR n K q r) A n) cert ≤ wsum (fun r => dot (rowL n K q r) A n) cert
  | [], _ => Nat.le_refl 0
  | (r, μ) :: t, h =>
    Nat.add_le_add (Nat.mul_le_mul_left μ (row_holds hA r (band_l h))) (wsum_le hA t (band_r h))

/-- Linearity: `Σ_i (Σ_r μ_r row_r,i) A_i = Σ_r μ_r (row_r · A)`. -/
theorem dot_comb (n : Nat) (A : Nat → Nat) (row : DirRow → Nat → Nat) (comb : List (DirRow × Nat) → Nat → Nat)
    (hnil : ∀ i, comb [] i = 0)
    (hcons : ∀ r μ t i, comb ((r, μ) :: t) i = μ * row r i + comb t i) :
    ∀ cert, dot (comb cert) A n = wsum (fun r => dot (row r) A n) cert
  | [] => sumN_zero_of_lt (n + 1) (fun i _ => by rw [hnil]; exact Nat.zero_mul _)
  | (r, μ) :: t => by
    show sumN (fun i => comb ((r, μ) :: t) i * A i) (n + 1) = μ * dot (row r) A n + wsum _ t
    rw [← dot_comb n A row comb hnil hcons t]
    have hc : ∀ i, comb ((r, μ) :: t) i * A i = μ * (row r i * A i) + comb t i * A i := by
      intro i; rw [hcons, right_distrib', mul_assoc']
    rw [sumN_congr hc, sumN_add, sumN_mul_left]
    rfl

-- BEGIN GENERATED DATA (from QUDIT_MACWILLIAMS_LP_CERT.json)
/-- Farkas certificate `[[11,7,3]]_3` (n=11, K=2187, d=3, q=3, shadow=False, pure=False). -/
def c_11_7_3_q3 : List (DirRow × Nat) := [(.slLe 0, 37), (.slLe 1, 1), (.slLe 2, 1)]
def c_11_7_3_q3_coeffs : List Int := [-1417176, -6200145, -4782969, -3720087, -2657205, -1771470, -1062882, -531441, -177147, 0, 0, -177147]

/-- Farkas certificate `[[12,6,4]]_3` (n=12, K=729, d=4, q=3, shadow=False, pure=False). -/
def c_12_6_4_q3 : List (DirRow × Nat) := [(.slLe 0, 148), (.slLe 1, 16), (.slLe 2, 4), (.slLe 3, 1)]
def c_12_6_4_q3_coeffs : List Int := [-17006112, -61647156, -47475396, -32949342, -21257640, -12400290, -6377292, -2657205, -708588, 0, 0, -177147, 0]

/-- Farkas certificate `[[13,5,5]]_3` (n=13, K=243, d=5, q=3, shadow=False, pure=False). -/
def c_13_5_5_q3 : List (DirRow × Nat) := [(.slLe 0, 962), (.slLe 1, 170), (.slLe 2, 38), (.slLe 3, 11), (.slLe 4, 2)]
def c_13_5_5_q3_coeffs : List Int := [-331619184, -991668906, -757834866, -484674192, -283789494, -148803480, -66961566, -23914845, -5314410, 0, 0, -531441, 0, 0]

/-- Farkas certificate `[[18,14,3]]_4` (n=18, K=268435456, d=3, q=4, shadow=False, pure=False). -/
def c_18_14_3_q4 : List (DirRow × Nat) := [(.slLe 0, 121), (.slLe 1, 1), (.slLe 2, 1)]
def c_18_14_3_q4_coeffs : List Int := [-1030792151040, -8177617731584, -7146825580544, -6253472382976, -5360119185408, -4535485464576, -3779571220480, -3092376453120, -2473901162496, -1924145348608, -1443109011456, -1030792151040, -687194767360, -412316860416, -206158430208, -68719476736, 0, 0, -68719476736]

/-- Farkas certificate `[[27,23,3]]_5` (n=27, K=11920928955078125, d=3, q=5, shadow=False, pure=False). -/
def c_27_23_3_q5 : List (DirRow × Nat) := [(.slLe 0, 301), (.slLe 1, 1), (.slLe 2, 1)]
def c_27_23_3_q5_coeffs : List Int := [-178813934326171875000, -2227723598480224609375, -2048909664154052734375, -1884996891021728515625, -1721084117889404296875, -1564621925354003906250, -1415610313415527343750, -1274049282073974609375, -1139938831329345703125, -1013278961181640625000, -894069671630859375000, -782310962677001953125, -678002834320068359375, -581145286560058593750, -491738319396972656250, -409781932830810546875, -335276126861572265625, -268220901489257812500, -208616256713867187500, -156462192535400390625, -111758708953857421875, -74505805969238281250, -44703483581542968750, -22351741790771484375, -7450580596923828125, 0, 0, -7450580596923828125]

/-- Farkas certificate `[[3,1,2]]_2` (n=3, K=2, d=2, q=2, shadow=True, pure=False). -/
def c_3_1_2_q2 : List (DirRow × Nat) := [(.slLe 0, 1), (.slLe 1, 1), (.shGe 0, 4)]
def c_3_1_2_q2_coeffs : List Int := [-8, -8, 0, 0]

/-- Farkas certificate `[[4,0,3]]_2` (n=4, K=1, d=3, q=2, shadow=True, pure=True). -/
def c_4_0_3_q2 : List (DirRow × Nat) := [(.slGe 0, 2), (.slGe 1, 1), (.shGe 0, 2), (.unitGe 1, 8), (.pureLe 2, 8)]
def c_4_0_3_q2_coeffs : List Int := [-16, 0, 0, 0, 0]

/-- Farkas certificate `[[51,47,3]]_7` (n=51, K=5243338316756303634461458718861951455543, d=3, q=7, shadow=False, pure=False). -/
def c_51_47_3_q7 : List (DirRow × Nat) := [(.slLe 0, 1177), (.slLe 1, 1), (.slLe 2, 1)]
def c_51_47_3_q7_coeffs : List Int := [-604284254329530481264414194431402181348419664, -14792374975774964905951805801185365897591523025, -14188090721445434424687391606753963716243103361, -13608984977712967713475661337090536625784201183, -13029879233980501002263931067427109535325299005, -12463362745546566176078542760147669990311155570, -11909435512411163234919496415252217990741770878, -11368097534574292178786792032740753536617144929, -10839348812035953007680429612613276627937277723, -10323189344796145721600409154869787264702169260, -9819619132854870320546730659510285446911819540, -9328638176212126804519394126534771174566228563, -8850246474867915173518399555943244447665396329, -8384444028822235427543746947735705266209322838, -7931230838075087566595436301912153630198008090, -7490606902626471590673467618472589539631452085, -7062572222476387499777840897417012994509654823, -6647126797624835293908556138745423994832616304, -6244270628071814973065613342457822540600336528, -5854003713817326537249012508554208631812815495, -5476326054861369986458753637034582268470053205, -5111237651203945320694836727898943450572049658, -4758738502845052539957261781147292178118804854, -4418828609784691644246028796779628451110318793, -4091507972022862633561137774795952269546591475, -3776776589559565507902588715196263633427622900, -3474634462394800267270381617980562542753413068, -3185081590528566911664516483148848997523961979, -2908117973960865441084993310701122997739269633, -2643743612691695855531812100637384543399336030, -2391958506721058155004972852957633634504161170, -2152762656048952339504475567661870271053745053, -1926156060675378409030320244750094453048087679, -1712138720600336363582506884222306180487189048, -1510710635823826203161035486078505453371049160, -1321871806345847927765906050318692271699668015, -1145622232166401537397118576942866635473045613, -981961913285487032054673065951028544691181954, -830890849703104411738569517343177999354077038, -692409041419253676448807931119314999461730865, -566516488433934826185388307279439545014143435, -453213190747147860948310645823551636011314748, -352499148358892780737574946751651272453244804, -264374361269169585553181210063738454339933603, -188838829477978275395129435759813181671381145, -125892552985318850263419623839875454447587430, -75535531791191310158051774303925272668552458, -37767765895595655079025887151962636334276229, -12589255298531885026341962383987545444758743, 0, 0, -12589255298531885026341962383987545444758743]

/-- Farkas certificate `[[7,1,4]]_2` (n=7, K=2, d=4, q=2, shadow=True, pure=False). -/
def c_7_1_4_q2 : List (DirRow × Nat) := [(.slLe 0, 38), (.slLe 1, 7), (.slLe 2, 8), (.slLe 3, 3), (.shGe 0, 36), (.shGe 3, 4)]
def c_7_1_4_q2_coeffs : List Int := [-384, -5376, -384, 0, 0, 0, 0, 0]

/-- Farkas certificate `[[7,3,3]]_2` (n=7, K=8, d=3, q=2, shadow=True, pure=False). -/
def c_7_3_3_q2 : List (DirRow × Nat) := [(.slLe 0, 5), (.slLe 1, 2), (.slLe 2, 1), (.shGe 0, 16), (.shGe 1, 16)]
def c_7_3_3_q2_coeffs : List Int := [-896, -1280, -384, -512, 0, 0, 0, 0]

/-- Farkas certificate `[[3,1,2]]_3` (n=3, K=3, d=2, q=3, shadow=True, pure=False). -/
def ns_3_1_2_q3 : List (DirRow × Nat) := [(.slGe 0, 18), (.slLe 1, 5), (.slGe 2, 1), (.shGe 0, 108)]
def ns_3_1_2_q3_coeffs : List Int := [-108, 0, 0, 0]

/-- Farkas certificate `[[5,1,3]]_3` (n=5, K=3, d=3, q=3, shadow=True, pure=False). -/
def ns_5_1_3_q3 : List (DirRow × Nat) := [(.slGe 0, 1565), (.slLe 1, 1102), (.slLe 2, 19), (.shGe 0, 16875), (.shGe 2, 378)]
def ns_5_1_3_q3_coeffs : List Int := [-285525, 0, 0, -63423, 0, 0]

def e_3_1_2_q3_A : List Nat := [1, 0, 0, 8]
def e_3_1_2_q3_B : List Nat := [1, 0, 24, 56]
def e_3_1_2_q3_sh : List Int := [-7, 48, 168, 520]
def e_3_1_2_q5_A : List Nat := [1, 0, 0, 24]
def e_3_1_2_q5_B : List Nat := [1, 0, 72, 552]
def e_3_1_2_q5_sh : List Int := [-23, 144, 1656, 13848]
def e_3_1_2_q7_A : List Nat := [1, 0, 0, 48]
def e_3_1_2_q7_B : List Nat := [1, 0, 144, 2256]
def e_3_1_2_q7_sh : List Int := [-47, 288, 6768, 110640]
def e_4_0_3_q3_A : List Nat := [1, 0, 0, 32, 48]
def e_4_0_3_q3_B : List Nat := [1, 0, 0, 32, 48]
def e_4_0_3_q3_sh : List Int := [17, -320, 1344, 1120, 4400]
def e_4_2_2_q2_A : List Nat := [1, 0, 0, 0, 3]
def e_4_2_2_q2_B : List Nat := [1, 0, 18, 24, 21]
def e_4_2_2_q2_sh : List Int := [4, 0, 72, 96, 84]
def e_4_2_2_q3_A : List Nat := [1, 0, 0, 0, 8]
def e_4_2_2_q3_B : List Nat := [1, 0, 48, 224, 456]
def e_4_2_2_q3_sh : List Int := [9, 0, 432, 2016, 4104]
def e_4_2_2_q5_A : List Nat := [1, 0, 0, 0, 24]
def e_4_2_2_q5_B : List Nat := [1, 0, 144, 2208, 13272]
def e_4_2_2_q5_sh : List Int := [25, 0, 3600, 55200, 331800]
def e_5_1_3_q2_A : List Nat := [1, 0, 0, 0, 15, 0]
def e_5_1_3_q2_B : List Nat := [1, 0, 0, 30, 15, 18]
def e_5_1_3_q2_sh : List Int := [16, 0, 0, 480, 240, 288]
def e_5_1_3_q3_A : List Nat := [1, 0, 0, 0, 40, 40]
def e_5_1_3_q3_B : List Nat := [1, 0, 0, 80, 240, 408]
def e_5_1_3_q3_sh : List Int := [1, 400, -800, 7280, 19040, 33128]
def e_5_1_3_q5_A : List Nat := [1, 0, 0, 0, 120, 504]
def e_5_1_3_q5_B : List Nat := [1, 0, 0, 240, 2640, 12744]
def e_5_1_3_q5_sh : List Int := [-383, 5040, -10080, 160080, 1644960, 7966008]
def e_5_1_3_q7_A : List Nat := [1, 0, 0, 0, 240, 2160]
def e_5_1_3_q7_B : List Nat := [1, 0, 0, 480, 11040, 106128]
def e_5_1_3_q7_sh : List Int := [-1919, 21600, -43200, 1195680, 26485440, 254817648]
def e_6_0_4_q2_A : List Nat := [1, 0, 0, 0, 45, 0, 18]
def e_6_0_4_q2_B : List Nat := [1, 0, 0, 0, 45, 0, 18]
def e_6_0_4_q2_sh : List Int := [64, 0, 0, 0, 2880, 0, 1152]
def m_4_2_2_q2_A : List Nat := [1, 0, 0, 0, 3]
def m_4_2_2_q2_B : List Nat := [1, 0, 18, 24, 21]
def m_4_2_2_q3_A : List Nat := [1, 0, 0, 0, 8]
def m_4_2_2_q3_B : List Nat := [1, 0, 48, 224, 456]
def m_4_2_2_q4_A : List Nat := [1, 0, 0, 0, 15]
def m_4_2_2_q4_B : List Nat := [1, 0, 90, 840, 3165]
def m_4_2_2_q5_A : List Nat := [1, 0, 0, 0, 24]
def m_4_2_2_q5_B : List Nat := [1, 0, 144, 2208, 13272]
def m_4_2_2_q7_A : List Nat := [1, 0, 0, 0, 48]
def m_4_2_2_q7_B : List Nat := [1, 0, 288, 9024, 108336]
def m_5_1_3_q2_A : List Nat := [1, 0, 0, 0, 15, 0]
def m_5_1_3_q2_B : List Nat := [1, 0, 0, 30, 15, 18]
def m_5_1_3_q3_A : List Nat := [1, 0, 0, 0, 40, 40]
def m_5_1_3_q3_B : List Nat := [1, 0, 0, 80, 240, 408]
def m_5_1_3_q4_A : List Nat := [1, 0, 0, 0, 75, 180]
def m_5_1_3_q4_B : List Nat := [1, 0, 0, 150, 975, 2970]
def m_5_1_3_q5_A : List Nat := [1, 0, 0, 0, 120, 504]
def m_5_1_3_q5_B : List Nat := [1, 0, 0, 240, 2640, 12744]
def m_5_1_3_q7_A : List Nat := [1, 0, 0, 0, 240, 2160]
def m_5_1_3_q7_B : List Nat := [1, 0, 0, 480, 11040, 106128]
-- END GENERATED DATA

/-! ## 6. Further helpers: unit-row sums, primal checker, shadow values -/

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem unit_sum_below (c j : Nat) (A : Nat → Nat) :
    ∀ N, N ≤ j → sumN (fun i => cond (Nat.beq i j) c 0 * A i) N = 0 := fun N hN =>
  sumN_zero_of_lt N (fun i hi => by
    cases hb : Nat.beq i j with
    | false => exact Nat.zero_mul _
    | true =>
      have hij : i = j := Nat.eq_of_beq_eq_true hb
      exact absurd (Nat.lt_of_lt_of_le hi hN) (by rw [hij]; exact Nat.lt_irrefl j))

theorem unit_sum (c j : Nat) (A : Nat → Nat) :
    ∀ N, j < N → sumN (fun i => cond (Nat.beq i j) c 0 * A i) N = c * A j
  | 0, h => absurd h (Nat.not_lt_zero j)
  | N + 1, h => by
    show sumN (fun i => cond (Nat.beq i j) c 0 * A i) N + cond (Nat.beq N j) c 0 * A N = c * A j
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      rw [unit_sum c j A N hlt]
      cases hb : Nat.beq N j with
      | false =>
        show c * A j + 0 * A N = c * A j
        rw [Nat.zero_mul]; exact rfl
      | true =>
        have hNj : N = j := Nat.eq_of_beq_eq_true hb
        exact absurd hlt (by rw [hNj]; exact Nat.lt_irrefl j)
    | inr heq =>
      rw [unit_sum_below c j A N (Nat.le_of_eq (Eq.symm heq)), heq, beq_self N, Nat.zero_add]
      exact rfl

/-- Exact primal feasibility checker for an explicit enumerator list. -/
def checkPrimal (n K d q : Nat) (shadow pure : Bool) (L : List Nat) : Bool :=
  (((Nat.beq (nth L 0) 1 &&
      allUpTo (fun j => Nat.ble (dot (slR n K q j) (nth L) n) (dot (slL n K q j) (nth L) n)) (n + 1)) &&
    allUpTo (fun j => Nat.ble (dot (slL n K q j) (nth L) n) (dot (slR n K q j) (nth L) n)) d) &&
   (!shadow || allUpTo (fun j => Nat.ble (dot (shR n q j) (nth L) n) (dot (shL n q j) (nth L) n)) (n + 1))) &&
  (!pure || allUpTo (fun j => !Nat.ble 1 j || Nat.beq (nth L j) 0) d)

theorem primal_sound (n K d q : Nat) (shadow pure : Bool) (L : List Nat)
    (h : checkPrimal n K d q shadow pure L = true) : LPValid n K d q shadow pure (nth L) where
  a0 := Nat.eq_of_beq_eq_true (band_l (band_l (band_l (band_l h))))
  slGe := fun j hj => Nat.le_of_ble_eq_true
    (allUpTo_sound (n + 1) (band_r (band_l (band_l (band_l h)))) j (Nat.lt_succ_of_le hj))
  slEq := fun j hj _ => Nat.le_of_ble_eq_true (allUpTo_sound d (band_r (band_l (band_l h))) j hj)
  shGe := fun hs j hj => Nat.le_of_ble_eq_true
    (allUpTo_sound (n + 1) (bimp (band_r (band_l h)) hs) j (Nat.lt_succ_of_le hj))
  pureZ := fun hp j h1 hj => Nat.eq_of_beq_eq_true
    (bimp (allUpTo_sound d (bimp (band_r h) hp) j hj) (Nat.ble_eq_true_of_le h1))

/-- Scaled naive shadow value `Σ_i (-1)^i A_i K_j(i)` (exact ℤ). -/
def shadowZ (n q j : Nat) (L : List Nat) : Int := (dot (shL n q j) (nth L) n : Int) - (dot (shR n q j) (nth L) n : Int)

def shadowVec (n q : Nat) (L : List Nat) : List Int := (List.range (n + 1)).map (fun j => shadowZ n q j L)

/-- Krawtchouk involution check `Σ_j K_i(j) K_j(l) = Q^n δ_{il}` (exact ℤ). -/
def krawInvCheck (Q n : Nat) : Bool :=
  allUpTo (fun i => allUpTo (fun l =>
    decide (sumZ (fun j => kraw Q n i j * kraw Q n j l) (n + 1) = cond (Nat.beq i l) ((Q ^ n : Nat) : Int) 0))
    (n + 1)) (n + 1)

theorem krawInv_sound (Q n : Nat) (h : krawInvCheck Q n = true) : ∀ i l, i ≤ n → l ≤ n →
    sumZ (fun j => kraw Q n i j * kraw Q n j l) (n + 1) = cond (Nat.beq i l) ((Q ^ n : Nat) : Int) 0 :=
  fun i l hi hl => of_decide_eq_true
    (allUpTo_sound (n + 1) (allUpTo_sound (n + 1) h i (Nat.lt_succ_of_le hi)) l (Nat.lt_succ_of_le hl))

/-- Quantum MacWilliams check `q^n B_j = K Σ_i A_i K_j(i)` for all `j ≤ n` (exact ℤ). -/
def mwCheck (n K q : Nat) (A B : List Nat) : Bool :=
  allUpTo (fun j => decide (((q ^ n : Nat) : Int) * (nth B j : Int) =
    (K : Int) * sumZ (fun i => (nth A i : Int) * kraw (q * q) n j i) (n + 1))) (n + 1)

theorem mwCheck_sound (n K q : Nat) (A B : List Nat) (h : mwCheck n K q A B = true) : ∀ j, j ≤ n →
    ((q ^ n : Nat) : Int) * (nth B j : Int) = (K : Int) * sumZ (fun i => (nth A i : Int) * kraw (q * q) n j i) (n + 1) :=
  fun j hj => of_decide_eq_true (allUpTo_sound (n + 1) h j (Nat.lt_succ_of_le hj))


/-! ## 7. MAIN THEOREMS (16) -/

/-- **(a1) Exact Q-ary Krawtchouk involution** `Σ_j K_i(j) K_j(l) = Q^n δ_{il}`, `Q = q²`,
`q ∈ {2,3,4,5,7}`, `n = 5`, all `i, l ≤ 5`. -/
theorem kraw_involution_qudit : ∀ q, (q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7) → ∀ i l, i ≤ 5 → l ≤ 5 →
    sumZ (fun j => kraw (q * q) 5 i j * kraw (q * q) 5 j l) 6 = cond (Nat.beq i l) (((q * q) ^ 5 : Nat) : Int) 0 := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact krawInv_sound _ 5 (by decide +kernel)

/-- **(a2) Shor–Laflamme row decomposition** (general): for every `A` and `j ≤ n`,
`T_j⁺ = K Σ A_i K⁺_j(i)` and `T_j⁻ = K Σ A_i K⁻_j(i) + q^n A_j`, i.e. `T_j = q^n (B_j − A_j)`. -/
theorem sl_row_decomposition (n K q j : Nat) (A : Nat → Nat) (hj : j ≤ n) :
    dot (slL n K q j) A n = K * dot (krawP (q * q) n j) A n ∧
    dot (slR n K q j) A n = K * dot (krawN (q * q) n j) A n + q ^ n * A j := by
  constructor
  · show sumN (fun i => K * krawP (q * q) n j i * A i) (n + 1) = K * sumN (fun i => krawP (q * q) n j i * A i) (n + 1)
    rw [← sumN_mul_left]
    exact sumN_congr (fun i => mul_assoc' _ _ _) (n + 1)
  · show sumN (fun i => (K * krawN (q * q) n j i + cond (Nat.beq i j) (q ^ n) 0) * A i) (n + 1) =
      K * sumN (fun i => krawN (q * q) n j i * A i) (n + 1) + q ^ n * A j
    have hc : ∀ i, (K * krawN (q * q) n j i + cond (Nat.beq i j) (q ^ n) 0) * A i =
        K * (krawN (q * q) n j i * A i) + cond (Nat.beq i j) (q ^ n) 0 * A i := fun i => by
      rw [right_distrib', mul_assoc']
    rw [sumN_congr hc, sumN_add, sumN_mul_left, unit_sum (q ^ n) j A (n + 1) (Nat.lt_succ_of_le hj)]

/-- **(a3) Shor–Laflamme MacWilliams duality constraints** (general): every valid enumerator has
`q^n B_j = q^n A_j` for `j < d` and `q^n B_j ≥ q^n A_j` for `j ≤ n`, with
`q^n B_j = K Σ_i A_i K_j(i)` written exactly as `K Σ A_i K⁺ − K Σ A_i K⁻`. -/
theorem shor_laflamme_duality {n K d q : Nat} {A : Nat → Nat} (hA : ValidQuditEnumerator n K d q A) :
    A 0 = 1 ∧
    (∀ j, j < d → j ≤ n →
      K * dot (krawP (q * q) n j) A n = K * dot (krawN (q * q) n j) A n + q ^ n * A j) ∧
    (∀ j, j ≤ n → K * dot (krawN (q * q) n j) A n + q ^ n * A j ≤ K * dot (krawP (q * q) n j) A n) := by
  refine ⟨hA.a0, fun j hjd hj => ?_, fun j hj => ?_⟩
  · have h := sl_row_decomposition n K q j A hj
    rw [← h.1, ← h.2]
    exact Nat.le_antisymm (hA.slEq j hjd hj) (hA.slGe j hj)
  · have h := sl_row_decomposition n K q j A hj
    rw [← h.1, ← h.2]
    exact hA.slGe j hj
/-- **(a4) Exact quantum MacWilliams identities** `q^n B_j = K Σ_i A_i K_j(i)` (all `j ≤ n`) for all
22 certified enumerator pairs (explicit stabilizer codes over `F_p` and MDS formulas),
including `q = 4` (`[[5,1,3]]_4`, `[[4,2,2]]_4`) — see `mwCheck_sound` for the pointwise form. -/
theorem macwilliams_certified_enumerators :
    mwCheck 3 3 3 e_3_1_2_q3_A e_3_1_2_q3_B = true ∧
    mwCheck 3 5 5 e_3_1_2_q5_A e_3_1_2_q5_B = true ∧
    mwCheck 3 7 7 e_3_1_2_q7_A e_3_1_2_q7_B = true ∧
    mwCheck 4 1 3 e_4_0_3_q3_A e_4_0_3_q3_B = true ∧
    mwCheck 4 4 2 e_4_2_2_q2_A e_4_2_2_q2_B = true ∧
    mwCheck 4 9 3 e_4_2_2_q3_A e_4_2_2_q3_B = true ∧
    mwCheck 4 25 5 e_4_2_2_q5_A e_4_2_2_q5_B = true ∧
    mwCheck 5 2 2 e_5_1_3_q2_A e_5_1_3_q2_B = true ∧
    mwCheck 5 3 3 e_5_1_3_q3_A e_5_1_3_q3_B = true ∧
    mwCheck 5 5 5 e_5_1_3_q5_A e_5_1_3_q5_B = true ∧
    mwCheck 5 7 7 e_5_1_3_q7_A e_5_1_3_q7_B = true ∧
    mwCheck 6 1 2 e_6_0_4_q2_A e_6_0_4_q2_B = true ∧
    mwCheck 4 4 2 m_4_2_2_q2_A m_4_2_2_q2_B = true ∧
    mwCheck 4 9 3 m_4_2_2_q3_A m_4_2_2_q3_B = true ∧
    mwCheck 4 16 4 m_4_2_2_q4_A m_4_2_2_q4_B = true ∧
    mwCheck 4 25 5 m_4_2_2_q5_A m_4_2_2_q5_B = true ∧
    mwCheck 4 49 7 m_4_2_2_q7_A m_4_2_2_q7_B = true ∧
    mwCheck 5 2 2 m_5_1_3_q2_A m_5_1_3_q2_B = true ∧
    mwCheck 5 3 3 m_5_1_3_q3_A m_5_1_3_q3_B = true ∧
    mwCheck 5 4 4 m_5_1_3_q4_A m_5_1_3_q4_B = true ∧
    mwCheck 5 5 5 m_5_1_3_q5_A m_5_1_3_q5_B = true ∧
    mwCheck 5 7 7 m_5_1_3_q7_A m_5_1_3_q7_B = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
/-- **(b1) General exact Farkas infeasibility theorem**: a certificate passing `checkCert` (admissible
directed rows with `Nat` multipliers, `c_0 < 0`, `c_i ≤ 0`) rules out every LP-feasible enumerator. -/
theorem farkas_sound {n K d q : Nat} {shadow pure : Bool} (cert : List (DirRow × Nat))
    (h : checkCert n K d q shadow pure cert = true) : ∀ A, LPValid n K d q shadow pure A → False := by
  intro A hA
  have hok := band_l (band_l h)
  have hlt : combL n K q cert 0 < combR n K q cert 0 := Nat.le_of_ble_eq_true (band_r (band_l h))
  have hle : ∀ i, i ≤ n → combL n K q cert i ≤ combR n K q cert i := fun i hi =>
    Nat.le_of_ble_eq_true (allUpTo_sound (n + 1) (band_r h) i (Nat.lt_succ_of_le hi))
  have hX := dot_lt n hA.a0 hlt hle
  rw [dot_comb n A (rowL n K q) (combL n K q) (fun _ => rfl) (fun _ _ _ _ => rfl) cert,
    dot_comb n A (rowR n K q) (combR n K q) (fun _ => rfl) (fun _ _ _ _ => rfl) cert] at hX
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hX (wsum_le hA cert hok))

/-- **(b2) Farkas ⇒ no qudit enumerator**: `∀ A, ValidQuditEnumerator n K d q A → False`. -/
theorem farkas_no_qudit_enumerator {n K d q : Nat} (cert : List (DirRow × Nat))
    (h : checkCert n K d q false false cert = true) : ∀ A, ValidQuditEnumerator n K d q A → False :=
  farkas_sound cert h
/-- **(c) No `[[11,7,3]]_3` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 3^7`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_11_7_3_q3 :
    2 * (3 - 1) ≤ 11 - 7 ∧ combZ 11 (3 ^ 7) 3 c_11_7_3_q3 = c_11_7_3_q3_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 11 (3 ^ 7) 3 3 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_11_7_3_q3 (by decide +kernel)⟩
/-- **(c) No `[[12,6,4]]_3` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 3^6`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_12_6_4_q3 :
    2 * (4 - 1) ≤ 12 - 6 ∧ combZ 12 (3 ^ 6) 3 c_12_6_4_q3 = c_12_6_4_q3_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 12 (3 ^ 6) 4 3 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_12_6_4_q3 (by decide +kernel)⟩
/-- **(c) No `[[13,5,5]]_3` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 3^5`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_13_5_5_q3 :
    2 * (5 - 1) ≤ 13 - 5 ∧ combZ 13 (3 ^ 5) 3 c_13_5_5_q3 = c_13_5_5_q3_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 13 (3 ^ 5) 5 3 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_13_5_5_q3 (by decide +kernel)⟩
/-- **(c) No `[[18,14,3]]_4` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 4^14`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_18_14_3_q4 :
    2 * (3 - 1) ≤ 18 - 14 ∧ combZ 18 (4 ^ 14) 4 c_18_14_3_q4 = c_18_14_3_q4_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 18 (4 ^ 14) 3 4 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_18_14_3_q4 (by decide +kernel)⟩
/-- **(c) No `[[27,23,3]]_5` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 5^23`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_27_23_3_q5 :
    2 * (3 - 1) ≤ 27 - 23 ∧ combZ 27 (5 ^ 23) 5 c_27_23_3_q5 = c_27_23_3_q5_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 27 (5 ^ 23) 3 5 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_27_23_3_q5 (by decide +kernel)⟩
/-- **(c) No `[[51,47,3]]_7` qudit stabilizer code** although quantum Singleton `n − k ≥ 2(d − 1)` holds
(certified Farkas dual, `K = 7^47`); the kernel-recomputed signed coefficients match the JSON. -/
theorem no_qudit_51_47_3_q7 :
    2 * (3 - 1) ≤ 51 - 47 ∧ combZ 51 (7 ^ 47) 7 c_51_47_3_q7 = c_51_47_3_q7_coeffs ∧
    ∀ A, ¬ ValidQuditEnumerator 51 (7 ^ 47) 3 7 A :=
  ⟨by decide, by decide +kernel, farkas_no_qudit_enumerator c_51_47_3_q7 (by decide +kernel)⟩
/-- **(c-bin) Binary `q = 2` comparison** (Shor–Laflamme + Rains shadow, which is valid for `q = 2`):
no `[[7,3,3]]_2`, `[[7,1,4]]_2`, `[[3,1,2]]_2`, pure `[[4,0,3]]_2`, all Singleton-admissible. -/
theorem binary_shadow_lp_bounds :
    (2 * (3 - 1) ≤ 7 - 3 ∧ combZ 7 8 2 c_7_3_3_q2 = c_7_3_3_q2_coeffs ∧ ∀ A, ¬ LPValid 7 8 3 2 true false A) ∧
    (2 * (4 - 1) ≤ 7 - 1 ∧ combZ 7 2 2 c_7_1_4_q2 = c_7_1_4_q2_coeffs ∧ ∀ A, ¬ LPValid 7 2 4 2 true false A) ∧
    (2 * (2 - 1) ≤ 3 - 1 ∧ combZ 3 2 2 c_3_1_2_q2 = c_3_1_2_q2_coeffs ∧ ∀ A, ¬ LPValid 3 2 2 2 true false A) ∧
    (2 * (3 - 1) ≤ 4 - 0 ∧ combZ 4 1 2 c_4_0_3_q2 = c_4_0_3_q2_coeffs ∧ ∀ A, ¬ LPValid 4 1 3 2 true true A) :=
  ⟨⟨by decide, by decide +kernel, farkas_sound c_7_3_3_q2 (by decide +kernel)⟩,
   ⟨by decide, by decide +kernel, farkas_sound c_7_1_4_q2 (by decide +kernel)⟩,
   ⟨by decide, by decide +kernel, farkas_sound c_3_1_2_q2 (by decide +kernel)⟩,
   ⟨by decide, by decide +kernel, farkas_sound c_4_0_3_q2 (by decide +kernel)⟩⟩
/-- **(d) Non-vacuity / achievability**: the exact weight enumerators of explicit stabilizer codes
(`[[5,1,3]]_q`, q=2,3,5,7; `[[4,2,2]]_q`, q=2,3,5; `[[3,1,2]]_q`, q=3,5,7; pure `[[6,0,4]]_2`, `[[4,0,3]]_3`)
are LP-feasible (binary ones *including* the Rains shadow rows). -/
theorem qudit_codes_lp_feasible :
    (∃ A, LPValid 5 2 3 2 true false A) ∧
    (∃ A, LPValid 5 3 3 3 false false A) ∧
    (∃ A, LPValid 5 5 3 5 false false A) ∧
    (∃ A, LPValid 5 7 3 7 false false A) ∧
    (∃ A, LPValid 4 4 2 2 true false A) ∧
    (∃ A, LPValid 4 9 2 3 false false A) ∧
    (∃ A, LPValid 4 25 2 5 false false A) ∧
    (∃ A, LPValid 3 3 2 3 false false A) ∧
    (∃ A, LPValid 3 5 2 5 false false A) ∧
    (∃ A, LPValid 3 7 2 7 false false A) ∧
    (∃ A, LPValid 6 1 4 2 true true A) ∧
    (∃ A, LPValid 4 1 3 3 false true A) :=
  ⟨⟨nth e_5_1_3_q2_A, primal_sound 5 2 3 2 true false e_5_1_3_q2_A (by decide +kernel)⟩,
   ⟨nth e_5_1_3_q3_A, primal_sound 5 3 3 3 false false e_5_1_3_q3_A (by decide +kernel)⟩,
   ⟨nth e_5_1_3_q5_A, primal_sound 5 5 3 5 false false e_5_1_3_q5_A (by decide +kernel)⟩,
   ⟨nth e_5_1_3_q7_A, primal_sound 5 7 3 7 false false e_5_1_3_q7_A (by decide +kernel)⟩,
   ⟨nth e_4_2_2_q2_A, primal_sound 4 4 2 2 true false e_4_2_2_q2_A (by decide +kernel)⟩,
   ⟨nth e_4_2_2_q3_A, primal_sound 4 9 2 3 false false e_4_2_2_q3_A (by decide +kernel)⟩,
   ⟨nth e_4_2_2_q5_A, primal_sound 4 25 2 5 false false e_4_2_2_q5_A (by decide +kernel)⟩,
   ⟨nth e_3_1_2_q3_A, primal_sound 3 3 2 3 false false e_3_1_2_q3_A (by decide +kernel)⟩,
   ⟨nth e_3_1_2_q5_A, primal_sound 3 5 2 5 false false e_3_1_2_q5_A (by decide +kernel)⟩,
   ⟨nth e_3_1_2_q7_A, primal_sound 3 7 2 7 false false e_3_1_2_q7_A (by decide +kernel)⟩,
   ⟨nth e_6_0_4_q2_A, primal_sound 6 1 4 2 true true e_6_0_4_q2_A (by decide +kernel)⟩,
   ⟨nth e_4_0_3_q3_A, primal_sound 4 1 3 3 false true e_4_0_3_q3_A (by decide +kernel)⟩⟩
/-- **(d-mds) q = 4 MDS enumerators** (`[[5,1,3]]_4`, `[[4,2,2]]_4`) satisfy the Shor–Laflamme LP. -/
theorem mds_q4_lp_feasible :
    (∃ A, ValidQuditEnumerator 5 4 3 4 A) ∧
    (∃ A, ValidQuditEnumerator 4 16 2 4 A) :=
  ⟨⟨nth m_5_1_3_q4_A, primal_sound 5 4 3 4 false false m_5_1_3_q4_A (by decide +kernel)⟩,
   ⟨nth m_4_2_2_q4_A, primal_sound 4 16 2 4 false false m_4_2_2_q4_A (by decide +kernel)⟩⟩
/-- **(e) Odd-q naive Rains shadow sign obstruction.**  The naive sign `(-1)^i` shadow
`S_j = Σ_i (-1)^i A_i K_j(i)` is NOT a valid constraint for odd `q`: each listed existing code has a
Shor–Laflamme-feasible enumerator with `S_j < 0` (exact value shown); the naive-shadow LP even
excludes `[[3,1,2]]_3` and `[[5,1,3]]_3` outright (Farkas), while for `q = 2` (Rains) all certified
shadow vectors are `≥ 0`.  All shadow vectors equal the JSON exactly. -/
theorem odd_q_naive_shadow_obstruction :
    (LPValid 3 3 2 3 false false (nth e_3_1_2_q3_A) ∧ shadowZ 3 3 0 e_3_1_2_q3_A = -7 ∧
       dot (shL 3 3 0) (nth e_3_1_2_q3_A) 3 < dot (shR 3 3 0) (nth e_3_1_2_q3_A) 3) ∧
    (LPValid 3 5 2 5 false false (nth e_3_1_2_q5_A) ∧ shadowZ 3 5 0 e_3_1_2_q5_A = -23 ∧
       dot (shL 3 5 0) (nth e_3_1_2_q5_A) 3 < dot (shR 3 5 0) (nth e_3_1_2_q5_A) 3) ∧
    (LPValid 3 7 2 7 false false (nth e_3_1_2_q7_A) ∧ shadowZ 3 7 0 e_3_1_2_q7_A = -47 ∧
       dot (shL 3 7 0) (nth e_3_1_2_q7_A) 3 < dot (shR 3 7 0) (nth e_3_1_2_q7_A) 3) ∧
    (LPValid 4 1 3 3 false true (nth e_4_0_3_q3_A) ∧ shadowZ 4 3 1 e_4_0_3_q3_A = -320 ∧
       dot (shL 4 3 1) (nth e_4_0_3_q3_A) 4 < dot (shR 4 3 1) (nth e_4_0_3_q3_A) 4) ∧
    (LPValid 5 3 3 3 false false (nth e_5_1_3_q3_A) ∧ shadowZ 5 3 2 e_5_1_3_q3_A = -800 ∧
       dot (shL 5 3 2) (nth e_5_1_3_q3_A) 5 < dot (shR 5 3 2) (nth e_5_1_3_q3_A) 5) ∧
    (LPValid 5 5 3 5 false false (nth e_5_1_3_q5_A) ∧ shadowZ 5 5 0 e_5_1_3_q5_A = -383 ∧
       dot (shL 5 5 0) (nth e_5_1_3_q5_A) 5 < dot (shR 5 5 0) (nth e_5_1_3_q5_A) 5) ∧
    (LPValid 5 7 3 7 false false (nth e_5_1_3_q7_A) ∧ shadowZ 5 7 0 e_5_1_3_q7_A = -1919 ∧
       dot (shL 5 7 0) (nth e_5_1_3_q7_A) 5 < dot (shR 5 7 0) (nth e_5_1_3_q7_A) 5) ∧
    (∀ A, ¬ LPValid 3 3 2 3 true false A) ∧ (∀ A, ¬ LPValid 5 3 3 3 true false A) ∧
    shadowVec 3 3 e_3_1_2_q3_A = e_3_1_2_q3_sh ∧
    shadowVec 3 5 e_3_1_2_q5_A = e_3_1_2_q5_sh ∧
    shadowVec 3 7 e_3_1_2_q7_A = e_3_1_2_q7_sh ∧
    shadowVec 4 3 e_4_0_3_q3_A = e_4_0_3_q3_sh ∧
    shadowVec 4 2 e_4_2_2_q2_A = e_4_2_2_q2_sh ∧
    shadowVec 4 3 e_4_2_2_q3_A = e_4_2_2_q3_sh ∧
    shadowVec 4 5 e_4_2_2_q5_A = e_4_2_2_q5_sh ∧
    shadowVec 5 2 e_5_1_3_q2_A = e_5_1_3_q2_sh ∧
    shadowVec 5 3 e_5_1_3_q3_A = e_5_1_3_q3_sh ∧
    shadowVec 5 5 e_5_1_3_q5_A = e_5_1_3_q5_sh ∧
    shadowVec 5 7 e_5_1_3_q7_A = e_5_1_3_q7_sh ∧
    shadowVec 6 2 e_6_0_4_q2_A = e_6_0_4_q2_sh :=
  ⟨⟨primal_sound 3 3 2 3 false false e_3_1_2_q3_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 3 5 2 5 false false e_3_1_2_q5_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 3 7 2 7 false false e_3_1_2_q7_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 4 1 3 3 false true e_4_0_3_q3_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 5 3 3 3 false false e_5_1_3_q3_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 5 5 3 5 false false e_5_1_3_q5_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   ⟨primal_sound 5 7 3 7 false false e_5_1_3_q7_A (by decide +kernel), by decide +kernel, by decide +kernel⟩,
   farkas_sound ns_3_1_2_q3 (by decide +kernel), farkas_sound ns_5_1_3_q3 (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end QuditMacWilliamsLP

