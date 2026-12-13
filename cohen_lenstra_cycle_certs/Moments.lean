prelude
import Init.Data.Nat.Basic
import Init.RCases

/- Finite column counts. All equalities of rational numbers below are given
   after clearing positive denominators. -/
namespace ColumnCounts

-- Elementary arithmetic with short proofs independent of propositional extensionality.
theorem assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem commute (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← assoc, Nat.mul_comm a, assoc]

theorem cancel (a b : Nat) : a + b - a = b := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

theorem restore {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, cancel]

theorem subZero {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc]
  clear h hc
  induction a with
  | zero => exact Nat.zero_sub _
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

theorem distributeSub (a b c : Nat) : a * (b - c) = a * b - a * c := by
  cases Nat.le_total b c with
  | inl h =>
    rw [subZero h, Nat.mul_zero, subZero (Nat.mul_le_mul_left a h)]
  | inr h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd, cancel, Nat.mul_add, cancel]

theorem powSum (q a b : Nat) : q ^ (a + b) = q ^ a * q ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ b ih => rw [Nat.add_succ, Nat.pow_succ, ih, assoc, Nat.pow_succ q b]

/-- Number of surjections from dimension r onto dimension k, counting
    the k independent rows in order. -/
def sur (q : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, r => (q ^ r - q ^ k) * sur q k r

theorem beyond (q k r : Nat) (h : r < k) : sur q k r = 0 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero r h)
  | succ k ih =>
    rw [sur]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [e, Nat.sub_self, Nat.zero_mul]
    | inr l => rw [ih l, Nat.mul_zero]

theorem shift (q k r : Nat) :
    sur q (k+1) (r+1) = q ^ k * ((q ^ (r+1) - 1) * sur q k r) := by
  induction k with
  | zero => rw [sur, sur, sur, Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    rw [sur, ih, sur, Nat.pow_succ q k, Nat.mul_comm (q ^ k) q,
        Nat.pow_succ q r, Nat.mul_comm (q ^ r) q, ← distributeSub,
        assoc, commute (q ^ r - q ^ k), commute (q ^ r - q ^ k), assoc q]

theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

-- A new column has q^d lifts per class modulo the current d-dimensional image.
-- Of q^(r+1) classes, zero keeps the corank and the others lower it by one.
theorem oneColumn (q k r : Nat) (positive : 0 < q) :
    q ^ k * (sur q k (r+1) + (q ^ (r+1) - 1) * sur q k r) =
    q ^ (r+1) * sur q k (r+1) := by
  rw [Nat.mul_add, ← shift, sur]
  cases Nat.lt_or_ge (r+1) k with
  | inl h =>
    rw [beyond q k (r+1) h, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | inr h => rw [← addMul, restore (Nat.pow_le_pow_right positive h)]

/-- Total terminal weight f across m further columns from rank d and corank r. -/
def columns (q : Nat) (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => f r
  | m+1, d, 0 => q^d * columns q f m d 0
  | m+1, d, r+1 =>
    q^d * (columns q f m d (r+1) + (q^(r+1) - 1) * columns q f m (d+1) r)

theorem zeroCorank (q k : Nat) : q^k * sur q k 0 = sur q k 0 := by
  cases k with
  | zero => rw [Nat.pow_zero, Nat.one_mul]
  | succ k => rw [beyond q (k+1) 0 (Nat.succ_pos k), Nat.mul_zero]

theorem momentRecurrence (q k m d r : Nat) (positive : 0 < q) :
    (q^k)^m * columns q (sur q k) m d r = (q^(d+r))^m * sur q k r := by
  induction m generalizing d r with
  | zero => rw [columns, Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ (q^(d+r))]
    cases r with
    | zero =>
      rw [columns, Nat.add_zero, assoc, commute (q^k), commute ((q^k)^m),
          commute ((q^k)^m), ih d 0, Nat.add_zero, commute (q^k), zeroCorank,
          commute (q^d), assoc]
    | succ r =>
      rw [columns, assoc, commute (q^k), commute ((q^k)^m), commute ((q^k)^m),
          Nat.mul_add ((q^k)^m), commute ((q^k)^m), ih d (r+1), ih (d+1) r,
          Nat.succ_add d, ← Nat.add_succ d, commute (_ - 1),
          ← Nat.mul_add, commute (q^k), oneColumn q k r positive,
          commute (q^d), assoc, ← assoc (q^d), ← powSum]

-- Group the same column tree by terminal corank, including r = 0 and r = n.
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

def indicator (t r : Nat) : Nat := if r = t then 1 else 0

theorem leftOf (n r : Nat) (f : Nat → Nat) (h : n < r) :
    sumTo (fun t => indicator t r * f t) n = 0 := by
  induction n with
  | zero => rw [sumTo, indicator, ite_eq_right (Ne.symm (Nat.ne_of_lt h)), Nat.zero_mul]
  | succ n ih =>
    rw [sumTo, ih (Nat.lt_trans (Nat.lt_succ_self n) h), indicator,
        ite_eq_right (Ne.symm (Nat.ne_of_lt h)), Nat.zero_mul]

theorem pick (n r : Nat) (f : Nat → Nat) (h : r ≤ n) :
    sumTo (fun t => indicator t r * f t) n = f r := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h, sumTo, indicator, ite_eq_left rfl, Nat.one_mul]
  | succ n ih =>
    rw [sumTo]
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      rw [e, leftOf n (n+1) f (Nat.lt_succ_self n), Nat.zero_add, indicator,
          ite_eq_left rfl, Nat.one_mul]
    | inr l =>
      rw [ih (Nat.le_of_lt_succ l), indicator, ite_eq_right (Nat.ne_of_lt l), Nat.zero_mul, Nat.add_zero]

theorem scaleSum (n a : Nat) (f g : Nat → Nat) :
    sumTo (fun t => a * g t * f t) n = a * sumTo (fun t => g t * f t) n := by
  induction n with
  | zero => exact assoc a (g 0) (f 0)
  | succ n ih => rw [sumTo, sumTo, ih, assoc, Nat.mul_add]

theorem addSum (n : Nat) (f g h : Nat → Nat) :
    sumTo (fun t => (g t + h t) * f t) n =
      sumTo (fun t => g t * f t) n + sumTo (fun t => h t * f t) n := by
  induction n with
  | zero => exact addMul (g 0) (h 0) (f 0)
  | succ n ih =>
    rw [sumTo, sumTo, sumTo, ih, addMul, Nat.add_assoc,
        Nat.add_assoc, Nat.add_left_comm _ (g (n+1) * f (n+1))]

theorem expansion (q m n d r : Nat) (f : Nat → Nat) (bound : r ≤ n) :
    sumTo (fun t => columns q (indicator t) m d r * f t) n = columns q f m d r := by
  induction m generalizing d r with
  | zero => exact pick n r f bound
  | succ m ih =>
    cases r with
    | zero =>
      change sumTo (fun t => q^d * columns q (indicator t) m d 0 * f t) n = _
      rw [scaleSum, ih d 0 bound, columns]
    | succ r =>
      change sumTo (fun t => q^d * (columns q (indicator t) m d (r+1) +
        (q^(r+1) - 1) * columns q (indicator t) m (d+1) r) * f t) n = _
      rw [scaleSum, addSum, scaleSum, ih d (r+1) bound, ih (d+1) r (Nat.le_of_succ_le bound),
          columns]

theorem powMul (q a b : Nat) : q ^ (a*b) = (q ^ a)^b := by
  induction b with
  | zero => rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
  | succ b ih => rw [Nat.mul_succ, powSum, ih, Nat.pow_succ]

/-- The number of n by n matrices with terminal corank t. -/
def count (q n t : Nat) : Nat := columns q (indicator t) n 0 n

/-- The numerator of the surjection moment over the sample size (q^n)^n. -/
def weighted (q n k : Nat) : Nat :=
  sumTo (fun t => count q n t * sur q k t) n

-- Both denominators are positive by Nat.pow_pos applied twice.
-- The right-hand fraction has numerator ∏_{j < k} (q^n - q^j) and
-- denominator (q^n)^k. The numerator vanishes for k > n by 'beyond'.
theorem surjectionMoment (q n k : Nat) (positive : 0 < q) :
    (q^n)^k * weighted q n k = (q^n)^n * sur q k n := by
  unfold weighted count
  rw [expansion q n n 0 n (sur q k) (Nat.le_refl n), ← powMul q n k,
      Nat.mul_comm n k, powMul q k n, momentRecurrence q k n 0 n positive, Nat.zero_add]

theorem sumUnits (g : Nat → Nat) (n : Nat) :
    sumTo (fun r => g r * 1) n = sumTo g n := by
  induction n with
  | zero => exact Nat.mul_one (g 0)
  | succ n ih => rw [sumTo, sumTo, ih, Nat.mul_one]

theorem rankMass (q n : Nat) (positive : 0 < q) :
    sumTo (count q n) n = (q^n)^n := by
  have h := surjectionMoment q n 0 positive
  change (q^n)^0 * sumTo (fun t => count q n t * 1) n = (q^n)^n * 1 at h
  rw [Nat.pow_zero, Nat.one_mul, Nat.mul_one, sumUnits] at h
  exact h

theorem binaryMass : sumTo (count 2 3) 3 = 512 := rfl
theorem binaryMoment : 32 * weighted 2 3 2 = 21 * (2^3)^3 := rfl
theorem outOfRange : weighted 2 4 5 = 0 := rfl
theorem rareThree : 30517578125 * weighted 5 6 3 = 30457050624 * (5^6)^6 := rfl
theorem rareFour : 3814697265625 * weighted 5 6 4 = 3776674277376 * (5^6)^6 := rfl

def tailFour : Nat := count 5 6 4 + count 5 6 5 + count 5 6 6
def tailThree : Nat := count 5 6 3 + tailFour

theorem tailCount : tailThree = 9740882783102640625 := rfl

-- Count strings of m draws with at least one hit. Split on whether
-- the first draw is one of the R rare outcomes among N equiprobable ones.
def hits (N R : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => R * N^m + (N-R) * hits N R m

theorem unionBound (N R m : Nat) : N * hits N R m ≤ m * R * N^m := by
  induction m with
  | zero =>
    rw [hits, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl _
  | succ m ih =>
    rw [hits, Nat.mul_add, commute N (N-R), Nat.succ_mul, addMul, Nat.pow_succ,
        Nat.mul_comm (N^m) N, commute R N, commute (m * R) N, Nat.add_comm (N * (m * R * N^m))]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left (N-R) ih)
      (Nat.mul_le_mul_right _ (Nat.sub_le N R))) _

/-- The fraction of strings with a hit is strictly less than a/b for b > 0. -/
def hitRateBelow (N R m a b : Nat) : Prop := b * hits N R m < a * N^m

theorem hitBound (N R m a b : Nat) (hn : 0 < N) (bound : b * (m * R) < a * N) :
    hitRateBelow N R m a b := by
  have h : N * (b * hits N R m) < N * (a * N^m) := by
    rw [commute N b, ← assoc N a, Nat.mul_comm N a]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (unionBound N R m))
    rw [← assoc]
    exact Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos hn)
  cases Nat.lt_or_ge (b * hits N R m) (a * N^m) with
  | inl l => exact l
  | inr ge => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left N ge)))

theorem sampleThree : hitRateBelow ((5^6)^6) tailThree 100000 67 1000 :=
  hitBound _ _ _ _ _ (by decide) (by decide)

theorem sampleFour : hitRateBelow ((5^6)^6) tailFour 100000 853 1000000000 :=
  hitBound _ _ _ _ _ (by decide) (by decide)

-- Exact comparisons with the midpoints immediately below one and above
-- zero in binary64. No floating-point arithmetic enters the proofs.
def large : Nat := 134217689
def total : Nat := (large^7)^7

theorem positiveGap : weighted large 7 3 < total := by decide
theorem nearOne : 2^54 * (total - weighted large 7 3) < total := by decide
theorem uniqueZero : count large 7 7 = 1 := rfl
set_option exponentiation.threshold 1075 in
theorem belowHalfSubnormal : 2^1075 * count large 7 7 < total := by decide

#print axioms assoc
#print axioms commute
#print axioms cancel
#print axioms restore
#print axioms subZero
#print axioms distributeSub
#print axioms powSum
#print axioms beyond
#print axioms shift
#print axioms addMul
#print axioms oneColumn
#print axioms zeroCorank
#print axioms momentRecurrence
#print axioms leftOf
#print axioms pick
#print axioms scaleSum
#print axioms addSum
#print axioms expansion
#print axioms powMul
#print axioms surjectionMoment
#print axioms sumUnits
#print axioms rankMass
#print axioms binaryMass
#print axioms binaryMoment
#print axioms outOfRange
#print axioms rareThree
#print axioms rareFour
#print axioms tailCount
#print axioms unionBound
#print axioms hitBound
#print axioms sampleThree
#print axioms sampleFour
#print axioms positiveGap
#print axioms nearOne
#print axioms uniqueZero
#print axioms belowHalfSubnormal
end ColumnCounts
