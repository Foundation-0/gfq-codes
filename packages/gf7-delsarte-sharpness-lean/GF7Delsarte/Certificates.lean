/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs
public import GF7Delsarte.IntArith
public import GF7Delsarte.Krawtchouk
public import GF7Delsarte.Delsarte
public import GF7Delsarte.CodeBridge

@[expose] public section

/-!
# Certified `GF(7) [55, 10]` Delsarte Primal-Dual Optima, Degree-55 Wall, and Exclusions

Verifies all exact cleared-integer primal and dual LP certificates for `q = 7` via the
certified `Z := Nat × Nat` Krawtchouk reflection engine (`krawtchoukRowZ_coeff_eq`),
discharging:
1. `gf7_55_40_exact_lp_optimum_and_exclusion`:
   `M_LP(55, 7, 40) = 317755831120 / 1357 < 7^10` and `|C| < 7^10` for every `7`-ary code.
2. `gf7_55_39_exact_lp_optimum_and_sharpness_wall`:
   `M_LP(55, 7, 39) = 889630678664 / 277 > 7^11 > 7^10` and the unbreakable degree-`≤ 55` LP wall.
3. `gf7_53_39_exact_optimum_shortening_and_49x_scaling`:
   `M_LP(53, 7, 39) = 18155728136 / 277 < 7^10`, unconditional exclusions at `(53, 7, 39)` and
   `(54, 7, 39)`, and exact `7×` / `49×` shortening scaling.
4. `gf7_companion_exclusions_and_nonvacuity`:
   unconditional exclusions at `(56, 7, 41)` (`< 7^10`), `(56, 7, 40)` (`< 7^11`),
   `(57, 7, 41)` (`< 7^11`), and the `7`-word constant repetition code witnessing non-vacuity.

Zero external dependencies; literal `[]` axioms across every declaration.
-/

namespace GF7Delsarte

open IntArith

private theorem ite_of_true {p : Prop} [d : Decidable p] {α : Sort _} (a b : α) (hp : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

private theorem ite_of_false {p : Prop} [d : Decidable p] {α : Sort _} (a b : α) (hn : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact False.elim (hn hp)
  | isFalse _ => rfl

/-! ### Certified Dual and Sparse-Primal Reflection Checkers -/

def natCoeff : List Nat → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, j + 1 => natCoeff cs j

def dualFn (cs : List Nat) (j : Nat) : Int :=
  Int.ofNat (natCoeff cs j)

def sumDualZ (cs : List Nat) (row : List Z) : Nat → Z
  | 0 => zZero
  | m + 1 => zReduce (zAdd (sumDualZ cs row m) (zScaleNat (natCoeff cs m) (coeffZ row m)))

private theorem zToInt_sumDualZ (q n x : Nat) (hx : x ≤ n) (cs : List Nat) (m : Nat) :
    zToInt (sumDualZ cs (krawtchoukRowZ q n x) m) =
      sumRange m (fun j => dualFn cs j * krawtchouk q n j x) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change zToInt (zReduce (zAdd (sumDualZ cs (krawtchoukRowZ q n x) k)
        (zScaleNat (natCoeff cs k) (coeffZ (krawtchoukRowZ q n x) k)))) =
      sumRange k (fun j => dualFn cs j * krawtchouk q n j x) + dualFn cs k * krawtchouk q n k x
    rw [zToInt_reduce, zToInt_add, ih, zToInt_scaleNat, krawtchoukRowZ_coeff_eq q n x k hx]
    rfl

def checkDualRangeZ (q n deg : Nat) (cs : List Nat) (d : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if zNonposB (sumDualZ cs (krawtchoukRowZ q n (d + k)) (deg + 1)) then
      checkDualRangeZ q n deg cs d k
    else false

private theorem checkDualRangeZ_sound (q n deg d : Nat) (cs : List Nat) :
    ∀ k : Nat, d + k ≤ n + 1 →
      checkDualRangeZ q n deg cs d k = true →
      ∀ i, d ≤ i → i < d + k → delsartePoly deg (krawtchouk q n) (dualFn cs) i ≤ 0 := by
  intro k
  induction k with
  | zero =>
    intro _ _ i hdi hilt
    rw [Nat.add_zero] at hilt
    exact False.elim (Nat.not_lt.mpr hdi hilt)
  | succ k' ih =>
    intro hbound hchk i hdi hilt
    unfold checkDualRangeZ at hchk
    cases htest : zNonposB (sumDualZ cs (krawtchoukRowZ q n (d + k')) (deg + 1)) with
    | false =>
      rw [htest] at hchk
      exact Bool.noConfusion hchk
    | true =>
      rw [htest] at hchk
      cases Nat.lt_or_ge i (d + k') with
      | inl hlt =>
        exact ih (Nat.le_trans (Nat.le_succ _) hbound) hchk i hdi hlt
      | inr hge =>
        have hieq : i = d + k' := Nat.le_antisymm (Nat.le_of_lt_succ hilt) hge
        have hle_n : d + k' ≤ n := Nat.le_of_succ_le_succ hbound
        rw [hieq]
        unfold delsartePoly
        rw [← zToInt_sumDualZ q n (d + k') hle_n cs (deg + 1)]
        exact zToInt_nonpos_of_b htest

private theorem dualFeasible_of_check (q n deg d : Nat) (cs : List Nat)
    (ha0 : 0 < natCoeff cs 0) (hdn : d ≤ n + 1)
    (hchk : checkDualRangeZ q n deg cs d (n + 1 - d) = true) :
    DualFeasible q n deg d (dualFn cs) := by
  refine ⟨int_ofNat_lt ha0, fun j _ _ => int_ofNat_nonneg _, ?_⟩
  intro i hdi hin
  have hsum : d + (n + 1 - d) = n + 1 := by
    rw [Nat.add_comm]
    exact nat_sub_add_cancel hdn
  have hlt : i < d + (n + 1 - d) := by
    rw [hsum]
    exact Nat.lt_succ_of_le hin
  have hbound : d + (n + 1 - d) ≤ n + 1 := by
    rw [hsum]
    exact Nat.le_refl _
  exact checkDualRangeZ_sound q n deg d cs (n + 1 - d) hbound hchk i hdi hlt

private theorem delsartePoly_zero_of_check (q n deg : Nat) (cs : List Nat) (val : Nat)
    (hchk : zEqB (sumDualZ cs (krawtchoukRowZ q n 0) (deg + 1)) (zOfNat val) = true) :
    delsartePoly deg (krawtchouk q n) (dualFn cs) 0 = Int.ofNat val := by
  unfold delsartePoly
  rw [← zToInt_sumDualZ q n 0 (Nat.zero_le n) cs (deg + 1)]
  exact (zToInt_eq_of_b hchk).trans (zToInt_ofNat val)

/-! ### Certified Sparse Primal Support Checkers -/

def sparseNat : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (idx, w) :: rest, i => (if idx = i then w else 0) + sparseNat rest i

def primalFn (ps : List (Nat × Nat)) (i : Nat) : Int :=
  Int.ofNat (sparseNat ps i)

def sumSparse : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumSparse rest

def checkSparseBound (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (idx, _) :: rest =>
    match idx - n with
    | 0 => checkSparseBound n rest
    | _ + 1 => false

def checkSparseGap (d : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (idx, _) :: rest =>
    match idx with
    | 0 => checkSparseGap d rest
    | _ + 1 =>
      match d - idx with
      | 0 => checkSparseGap d rest
      | _ + 1 => false

def addScaledRowZ (w : Nat) : List Z → List Z → List Z
  | [], [] => []
  | [], b :: bs => zReduce (zScaleNat w b) :: addScaledRowZ w [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => zReduce (zAdd a (zScaleNat w b)) :: addScaledRowZ w as bs

def primalMomentsRowZ (q n : Nat) : List (Nat × Nat) → List Z
  | [] => []
  | (idx, w) :: rest => addScaledRowZ w (primalMomentsRowZ q n rest) (krawtchoukRowZ q n idx)

def allNonnegListZ : List Z → Bool
  | [] => true
  | z :: zs => if zNonnegB z then allNonnegListZ zs else false

private theorem coeffZ_addScaledRowZ (w : Nat) :
    ∀ (acc row : List Z) (j : Nat),
      zToInt (coeffZ (addScaledRowZ w acc row) j) =
        zToInt (coeffZ acc j) + Int.ofNat w * zToInt (coeffZ row j) := by
  intro acc
  induction acc with
  | nil =>
    intro row
    induction row with
    | nil =>
      intro j
      change zToInt zZero = zToInt zZero + Int.ofNat w * zToInt zZero
      rw [zToInt_zero, int_mul_zero, int_add_zero]
    | cons b bs ihb =>
      intro j
      cases j with
      | zero =>
        change zToInt (zReduce (zScaleNat w b)) = zToInt zZero + Int.ofNat w * zToInt b
        rw [zToInt_reduce, zToInt_scaleNat, zToInt_zero, int_zero_add]
      | succ k =>
        exact ihb k
  | cons a as iha =>
    intro row j
    cases row with
    | nil =>
      change zToInt (coeffZ (a :: as) j) = zToInt (coeffZ (a :: as) j) + Int.ofNat w * zToInt zZero
      rw [zToInt_zero, int_mul_zero, int_add_zero]
    | cons b bs =>
      cases j with
      | zero =>
        change zToInt (zReduce (zAdd a (zScaleNat w b))) = zToInt a + Int.ofNat w * zToInt b
        rw [zToInt_reduce, zToInt_add, zToInt_scaleNat]
      | succ k =>
        exact iha bs k

private theorem checkSparseBound_sound (n : Nat) :
    ∀ ps : List (Nat × Nat), checkSparseBound n ps = true →
      ∀ p, p ∈ ps → p.1 ≤ n := by
  intro ps
  induction ps with
  | nil =>
    intro _ p hp
    cases hp
  | cons hd tl ih =>
    intro hchk p hp
    unfold checkSparseBound at hchk
    cases hsub : hd.1 - n with
    | zero =>
      rw [hsub] at hchk
      cases hp with
      | head => exact Nat.le_of_sub_eq_zero hsub
      | tail _ htl => exact ih hchk p htl
    | succ k =>
      rw [hsub] at hchk
      exact Bool.noConfusion hchk

private theorem checkSparseGap_sound (d : Nat) :
    ∀ ps : List (Nat × Nat), checkSparseGap d ps = true →
      ∀ i, 1 ≤ i → i < d → sparseNat ps i = 0 := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ _
    rfl
  | cons hd tl ih =>
    intro hchk i hi1 hid
    unfold checkSparseGap at hchk
    unfold sparseNat
    cases hidx : hd.1 with
    | zero =>
      rw [hidx] at hchk
      have hne : 0 ≠ i := by
        intro h0
        rw [← h0] at hi1
        exact Nat.not_lt.mpr (Nat.zero_le 0) hi1
      rw [ite_of_false _ _ hne, Nat.zero_add]
      exact ih hchk i hi1 hid
    | succ m =>
      rw [hidx] at hchk
      cases hsub : d - (m + 1) with
      | zero =>
        rw [hsub] at hchk
        have hdm : d ≤ m + 1 := Nat.le_of_sub_eq_zero hsub
        have hne : m + 1 ≠ i := by
          intro heq
          rw [heq] at hdm
          exact Nat.not_lt.mpr hdm hid
        rw [ite_of_false _ _ hne, Nat.zero_add]
        exact ih hchk i hi1 hid
      | succ k =>
        rw [hsub] at hchk
        exact Bool.noConfusion hchk

private theorem sumRange_primalFn (n : Nat) :
    ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≤ n) →
      sumRange (n + 1) (primalFn ps) = Int.ofNat (sumSparse ps) := by
  intro ps
  induction ps with
  | nil =>
    intro _
    have h0 : sumRange (n + 1) (primalFn []) = sumRange (n + 1) (fun _ => (0 : Int)) :=
      sumRange_congr fun _ _ => rfl
    rw [h0, sumRange_zero_fn]
    rfl
  | cons hd tl ih =>
    intro hle
    have hhd : hd.1 ≤ n := hle hd (List.Mem.head tl)
    have htl : ∀ p, p ∈ tl → p.1 ≤ n := fun p hp => hle p (List.Mem.tail hd hp)
    have hsplit :
        sumRange (n + 1) (primalFn (hd :: tl)) =
        sumRange (n + 1) (fun i => Int.ofNat (if hd.1 = i then hd.2 else 0)) +
        sumRange (n + 1) (primalFn tl) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      change Int.ofNat ((if hd.1 = i then hd.2 else 0) + sparseNat tl i) =
        Int.ofNat (if hd.1 = i then hd.2 else 0) + Int.ofNat (sparseNat tl i)
      rw [int_ofNat_add]
    have hsingle :
        sumRange (n + 1) (fun i => Int.ofNat (if hd.1 = i then hd.2 else 0)) = Int.ofNat hd.2 := by
      have h := sumRange_single (m := n + 1) (k := hd.1)
        (f := fun i => Int.ofNat (if hd.1 = i then hd.2 else 0))
        (Nat.lt_succ_of_le hhd) (by
          intro i _ hne
          rw [ite_of_false _ _ (fun heq => hne heq.symm)]
          rfl)
      rw [h, ite_of_true _ _ rfl]
    rw [hsplit, hsingle, ih htl, ← int_ofNat_add]
    rfl

private theorem zToInt_primalMomentsRowZ (q n : Nat) :
    ∀ (ps : List (Nat × Nat)) (j : Nat), (∀ p, p ∈ ps → p.1 ≤ n) →
      zToInt (coeffZ (primalMomentsRowZ q n ps) j) =
        krawtchoukMoment n (krawtchouk q n) (primalFn ps) j := by
  intro ps
  induction ps with
  | nil =>
    intro j _
    unfold primalMomentsRowZ krawtchoukMoment
    have h0 : sumRange (n + 1) (fun i => primalFn [] i * krawtchouk q n j i) =
        sumRange (n + 1) (fun _ => (0 : Int)) := by
      apply sumRange_congr
      intro i _
      change (0 : Int) * _ = 0
      exact int_zero_mul _
    rw [h0, sumRange_zero_fn]
    rfl
  | cons hd tl ih =>
    intro j hle
    have hhd : hd.1 ≤ n := hle hd (List.Mem.head tl)
    have htl : ∀ p, p ∈ tl → p.1 ≤ n := fun p hp => hle p (List.Mem.tail hd hp)
    change zToInt (coeffZ (addScaledRowZ hd.2 (primalMomentsRowZ q n tl) (krawtchoukRowZ q n hd.1)) j) = _
    rw [coeffZ_addScaledRowZ, ih j htl, krawtchoukRowZ_coeff_eq q n hd.1 j hhd]
    unfold krawtchoukMoment
    have hsingle :
        Int.ofNat hd.2 * krawtchouk q n j hd.1 =
        sumRange (n + 1) (fun i => Int.ofNat (if hd.1 = i then hd.2 else 0) * krawtchouk q n j i) := by
      have h := sumRange_single (m := n + 1) (k := hd.1)
        (f := fun i => Int.ofNat (if hd.1 = i then hd.2 else 0) * krawtchouk q n j i)
        (Nat.lt_succ_of_le hhd) (by
          intro i _ hne
          rw [ite_of_false _ _ (fun heq => hne heq.symm)]
          change (0 : Int) * _ = 0
          exact int_zero_mul _)
      rw [h, ite_of_true _ _ rfl]
    rw [int_add_comm, hsingle, ← sumRange_add]
    apply sumRange_congr
    intro i _
    change Int.ofNat (if hd.1 = i then hd.2 else 0) * krawtchouk q n j i +
        Int.ofNat (sparseNat tl i) * krawtchouk q n j i =
      Int.ofNat ((if hd.1 = i then hd.2 else 0) + sparseNat tl i) * krawtchouk q n j i
    rw [int_ofNat_add, int_add_mul]

private theorem allNonnegListZ_sound :
    ∀ (L : List Z), allNonnegListZ L = true → ∀ j, 0 ≤ zToInt (coeffZ L j) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact int_le_refl 0
  | cons z zs ih =>
    intro hchk j
    unfold allNonnegListZ at hchk
    cases htest : zNonnegB z with
    | false =>
      rw [htest] at hchk
      exact Bool.noConfusion hchk
    | true =>
      rw [htest] at hchk
      cases j with
      | zero => exact zToInt_nonneg_of_b htest
      | succ k => exact ih hchk k

private theorem primalFeasible_of_check (q n deg d : Nat) (ps : List (Nat × Nat))
    (hB0 : 0 < sparseNat ps 0)
    (hbound : checkSparseBound n ps = true)
    (hgap : checkSparseGap d ps = true)
    (hmom : allNonnegListZ (primalMomentsRowZ q n ps) = true) :
    PrimalFeasible q n deg d (primalFn ps) := by
  have hle := checkSparseBound_sound n ps hbound
  refine ⟨int_ofNat_lt hB0, fun _ _ => int_ofNat_nonneg _, ?_, ?_⟩
  · intro i hi1 hid
    unfold primalFn
    rw [checkSparseGap_sound d ps hgap i hi1 hid]
    rfl
  · intro j _ _
    rw [← zToInt_primalMomentsRowZ q n ps j hle]
    exact allNonnegListZ_sound (primalMomentsRowZ q n ps) hmom j

/-! ### Exact Cleared-Integer `GF(7)` Primal and Dual Certificates -/

def dual_gf7_55_40 : List Nat :=
  [3582480, 2011428, 438976, 87849, 13572, 1770, 160, 10]

def primal_gf7_55_40 : List (Nat × Nat) :=
  [(0, 1357), (40, 8723961862), (44, 36413264160), (45, 81563257776),
   (48, 79597803285), (49, 86468507840), (52, 23641233000), (53, 1347801840)]

def dual_gf7_55_39 : List Nat :=
  [1634355954, 585926649, 149897769, 32772474, 6174294, 989114, 130683, 13455, 964, 36]

def primal_gf7_55_39 : List (Nat × Nat) :=
  [(0, 15512), (39, 567218373645), (43, 3615965442180), (44, 8486633535120),
   (47, 13004130432150), (48, 15294318622440), (51, 8262866357460), (52, 490672995120),
   (54, 691358720), (55, 96820872837)]

def dual_gf7_53_39 : List Nat :=
  [11005764, 3679214, 796789, 145089, 21462, 2510, 210, 10]

def primal_gf7_53_39 : List (Nat × Nat) :=
  [(0, 5817), (39, 17188435565), (43, 60266090703), (44, 117869910210),
   (47, 91948396995), (48, 81106235119), (51, 12519494481), (52, 371721966)]

def dual_gf7_56_41 : List Nat :=
  [6136245, 2553765, 542337, 103361, 15512, 1940, 170, 10]

def dual_gf7_56_40 : List Nat :=
  [40123776, 22842204, 5545512, 1194585, 211428, 31626, 3724, 322, 16]

def dual_gf7_57_41 : List Nat :=
  [69953193, 29829417, 6987213, 1441701, 247116, 35688, 4062, 338, 16]

/-! ### Helper for Cross-Multiplying Rational LP Bounds -/

private theorem cross_mul_upper {D N a0 f0 B0 S : Int}
    (ha0 : 0 < a0) (hD : 0 < D) (heq : D * f0 = N * a0) (hweak : a0 * S ≤ B0 * f0) :
    D * S ≤ N * B0 := by
  have h1 : a0 * (D * S) ≤ a0 * (N * B0) := by
    have hL : a0 * (D * S) = D * (a0 * S) := int_mul_left_comm a0 D S
    have hR : a0 * (N * B0) = B0 * (D * f0) := by
      rw [int_mul_comm a0 (N * B0), int_mul_assoc N B0 a0, int_mul_left_comm N B0 a0, ← heq]
    rw [hL, hR]
    have hB : D * (a0 * S) ≤ D * (B0 * f0) := int_mul_le_mul_of_nonneg_left (int_le_of_lt hD) hweak
    rw [int_mul_left_comm D B0 f0] at hB
    exact hB
  exact int_le_of_mul_pos_left ha0 h1

private theorem cross_mul_lower {D N B0 S a0 f0 : Int}
    (hB0 : 0 < B0) (hD : 0 < D) (heq : D * S = N * B0) (hweak : a0 * S ≤ B0 * f0) :
    N * a0 ≤ D * f0 := by
  have h1 : B0 * (N * a0) ≤ B0 * (D * f0) := by
    have hL : B0 * (N * a0) = D * (a0 * S) := by
      rw [← int_mul_assoc B0 N a0, int_mul_comm B0 N, ← heq, int_mul_assoc D S a0, int_mul_comm S a0]
    have hR : B0 * (D * f0) = D * (B0 * f0) := int_mul_left_comm B0 D f0
    rw [hL, hR]
    exact int_mul_le_mul_of_nonneg_left (int_le_of_lt hD) hweak
  exact int_le_of_mul_pos_left hB0 h1

private theorem nat_lt_of_scaled_bound {D N M k : Nat}
    (hbound : Int.ofNat D * Int.ofNat k ≤ Int.ofNat N)
    (hgap : N < D * M) : k < M := by
  have h1 : Int.ofNat (D * k) < Int.ofNat (D * M) :=
    int_lt_of_le_of_lt hbound (int_ofNat_lt hgap)
  have h2 : D * k < D * M := int_lt_of_ofNat_lt h1
  cases Nat.lt_or_ge k M with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : D * M ≤ D * k := by
      have hmul := int_mul_le_mul_of_nonneg_left (int_ofNat_nonneg D) (int_ofNat_le hge)
      exact int_le_of_ofNat_le hmul
    exact False.elim (Nat.not_lt.mpr hle h2)

private theorem nat_lt_of_add_succ {a b c : Nat} (h : a + (b + 1) = c) : a < c := by
  have hle : a + 1 ≤ c := by
    rw [← h, Nat.add_comm b 1, ← Nat.add_assoc]
    exact Nat.le_add_right (a + 1) b
  exact hle

private theorem nat_ne_of_add_succ {a b : Nat} (k : Nat) (h : a + (k + 1) = b) : a ≠ b := by
  intro heq
  have hlt : a < b := nat_lt_of_add_succ h
  rw [heq] at hlt
  exact Nat.not_lt.mpr (Nat.le_refl b) hlt

/-! ### Part III Main Theorems -/

theorem gf7_55_40_exact_lp_optimum_and_exclusion :
    (∃ B, PrimalFeasible 7 55 55 40 B ∧ 1357 * sumRange 56 B = 317755831120 * B 0) ∧
    (∃ a, DualFeasible 7 55 7 40 a ∧ 1357 * delsartePoly 7 (krawtchouk 7 55) a 0 = 317755831120 * a 0) ∧
    (∀ deg, 7 ≤ deg → ∀ B, PrimalFeasible 7 55 deg 40 B → 1357 * sumRange 56 B ≤ 317755831120 * B 0) ∧
    (∀ deg, deg ≤ 55 → ∀ a, DualFeasible 7 55 deg 40 a →
      317755831120 * a 0 ≤ 1357 * delsartePoly deg (krawtchouk 7 55) a 0) ∧
    (∀ C, IsCode 7 55 40 C → 1357 * Int.ofNat C.length ≤ 317755831120 ∧ C.length < 7 ^ 10) ∧
    317755831120 + 65563081773 = 1357 * 7 ^ 10 := by
  have hP_feas : PrimalFeasible 7 55 55 40 (primalFn primal_gf7_55_40) :=
    primalFeasible_of_check 7 55 55 40 primal_gf7_55_40
      (Nat.zero_lt_succ 1356) rfl rfl rfl
  have hP_sum : sumRange 56 (primalFn primal_gf7_55_40) = Int.ofNat 317755831120 :=
    sumRange_primalFn 55 primal_gf7_55_40 (checkSparseBound_sound 55 primal_gf7_55_40 rfl)
  have hP_eq : 1357 * sumRange 56 (primalFn primal_gf7_55_40) = 317755831120 * primalFn primal_gf7_55_40 0 := by
    rw [hP_sum]
    rfl
  have hD_feas : DualFeasible 7 55 7 40 (dualFn dual_gf7_55_40) :=
    dualFeasible_of_check 7 55 7 40 dual_gf7_55_40
      (Nat.zero_lt_succ 3582479) (Nat.le_add_right 40 16) rfl
  have hD_f0 : delsartePoly 7 (krawtchouk 7 55) (dualFn dual_gf7_55_40) 0 = Int.ofNat 838875394156800 :=
    delsartePoly_zero_of_check 7 55 7 dual_gf7_55_40 838875394156800 rfl
  have hD_eq : 1357 * delsartePoly 7 (krawtchouk 7 55) (dualFn dual_gf7_55_40) 0 =
      317755831120 * dualFn dual_gf7_55_40 0 := by
    rw [hD_f0]
    rfl
  have hgap : 317755831120 + 65563081773 = 1357 * 7 ^ 10 := rfl
  have hD_pos : (0 : Int) < 1357 := int_ofNat_lt (Nat.zero_lt_succ 1356)
  refine ⟨⟨primalFn primal_gf7_55_40, hP_feas, hP_eq⟩,
          ⟨dualFn dual_gf7_55_40, hD_feas, hD_eq⟩, ?_, ?_, ?_, hgap⟩
  · intro deg hdeg B hB
    have hweak := delsarte_weak_duality 7 55 7 40 B (dualFn dual_gf7_55_40)
      (primal_feasible_mono hdeg hB) hD_feas
    exact cross_mul_upper hD_feas.1 hD_pos hD_eq hweak
  · intro deg hdeg a ha
    have hweak := delsarte_weak_duality 7 55 deg 40 (primalFn primal_gf7_55_40) a
      (primal_feasible_mono hdeg hP_feas) ha
    exact cross_mul_lower hP_feas.1 hD_pos hP_eq hweak
  · intro C hC
    have hcode := code_delsarte_bound 7 55 7 40 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 39)
      C (dualFn dual_gf7_55_40) hC hD_feas
    have hscaled : 1357 * Int.ofNat C.length ≤ 317755831120 := by
      have h := cross_mul_upper (B0 := 1) hD_feas.1 hD_pos hD_eq (by rw [int_one_mul]; exact hcode)
      rw [int_mul_one] at h
      exact h
    have hlt : C.length < 7 ^ 10 :=
      nat_lt_of_scaled_bound hscaled (nat_lt_of_add_succ (b := 65563081772) hgap)
    exact ⟨hscaled, hlt⟩

theorem gf7_55_39_exact_lp_optimum_and_sharpness_wall :
    (∃ B, PrimalFeasible 7 55 55 39 B ∧ 277 * sumRange 56 B = 889630678664 * B 0) ∧
    (∃ a, DualFeasible 7 55 9 39 a ∧ 277 * delsartePoly 9 (krawtchouk 7 55) a 0 = 889630678664 * a 0) ∧
    (∀ deg, 9 ≤ deg → ∀ B, PrimalFeasible 7 55 deg 39 B → 277 * sumRange 56 B ≤ 889630678664 * B 0) ∧
    (∀ deg, deg ≤ 55 → ∀ a, DualFeasible 7 55 deg 39 a →
      889630678664 * a 0 ≤ 277 * delsartePoly deg (krawtchouk 7 55) a 0 ∧
      ¬ (delsartePoly deg (krawtchouk 7 55) a 0 ≤ a 0 * Int.ofNat (7 ^ 11)) ∧
      ¬ (delsartePoly deg (krawtchouk 7 55) a 0 ≤ a 0 * Int.ofNat (7 ^ 10))) ∧
    (∀ C, IsCode 7 55 39 C → 277 * Int.ofNat C.length ≤ 889630678664) ∧
    277 * 7 ^ 11 + 341911170853 = 889630678664 := by
  have hP_feas : PrimalFeasible 7 55 55 39 (primalFn primal_gf7_55_39) :=
    primalFeasible_of_check 7 55 55 39 primal_gf7_55_39
      (Nat.zero_lt_succ 15511) rfl rfl rfl
  have hP_sum : sumRange 56 (primalFn primal_gf7_55_39) = Int.ofNat 49819318005184 :=
    sumRange_primalFn 55 primal_gf7_55_39 (checkSparseBound_sound 55 primal_gf7_55_39 rfl)
  have hP_eq : 277 * sumRange 56 (primalFn primal_gf7_55_39) = 889630678664 * primalFn primal_gf7_55_39 0 := by
    rw [hP_sum]
    rfl
  have hD_feas : DualFeasible 7 55 9 39 (dualFn dual_gf7_55_39) :=
    dualFeasible_of_check 7 55 9 39 dual_gf7_55_39
      (Nat.zero_lt_succ 1634355953) (Nat.le_add_right 39 17) rfl
  have hD_f0 : delsartePoly 9 (krawtchouk 7 55) (dualFn dual_gf7_55_39) 0 = Int.ofNat 5249000709514690128 :=
    delsartePoly_zero_of_check 7 55 9 dual_gf7_55_39 5249000709514690128 rfl
  have hD_eq : 277 * delsartePoly 9 (krawtchouk 7 55) (dualFn dual_gf7_55_39) 0 =
      889630678664 * dualFn dual_gf7_55_39 0 := by
    rw [hD_f0]
    rfl
  have hgap : 277 * 7 ^ 11 + 341911170853 = 889630678664 := rfl
  have hD_pos : (0 : Int) < 277 := int_ofNat_lt (Nat.zero_lt_succ 276)
  have hexceeds11 : primalFn primal_gf7_55_39 0 * Int.ofNat (7 ^ 11) < sumRange 56 (primalFn primal_gf7_55_39) := by
    rw [hP_sum]
    exact int_ofNat_lt (nat_lt_of_add_succ (b := 19147025567767) rfl)
  have hexceeds10 : primalFn primal_gf7_55_39 0 * Int.ofNat (7 ^ 10) < sumRange 56 (primalFn primal_gf7_55_39) := by
    rw [hP_sum]
    exact int_ofNat_lt (nat_lt_of_add_succ (b := 45437561942695) rfl)
  refine ⟨⟨primalFn primal_gf7_55_39, hP_feas, hP_eq⟩,
          ⟨dualFn dual_gf7_55_39, hD_feas, hD_eq⟩, ?_, ?_, ?_, hgap⟩
  · intro deg hdeg B hB
    have hweak := delsarte_weak_duality 7 55 9 39 B (dualFn dual_gf7_55_39)
      (primal_feasible_mono hdeg hB) hD_feas
    exact cross_mul_upper hD_feas.1 hD_pos hD_eq hweak
  · intro deg hdeg a ha
    have hPFdeg := primal_feasible_mono hdeg hP_feas
    have hweak := delsarte_weak_duality 7 55 deg 39 (primalFn primal_gf7_55_39) a hPFdeg ha
    exact ⟨cross_mul_lower hP_feas.1 hD_pos hP_eq hweak,
           delsarte_lp_impossibility_wall 7 55 deg 39 (primalFn primal_gf7_55_39) a (Int.ofNat (7 ^ 11)) hPFdeg hexceeds11 ha,
           delsarte_lp_impossibility_wall 7 55 deg 39 (primalFn primal_gf7_55_39) a (Int.ofNat (7 ^ 10)) hPFdeg hexceeds10 ha⟩
  · intro C hC
    have hcode := code_delsarte_bound 7 55 9 39 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 38)
      C (dualFn dual_gf7_55_39) hC hD_feas
    have h := cross_mul_upper (B0 := 1) hD_feas.1 hD_pos hD_eq (by rw [int_one_mul]; exact hcode)
    rw [int_mul_one] at h
    exact h

theorem gf7_53_39_exact_optimum_shortening_and_49x_scaling :
    (∃ B, PrimalFeasible 7 53 53 39 B ∧ 277 * sumRange 54 B = 18155728136 * B 0) ∧
    (∃ a, DualFeasible 7 53 7 39 a ∧ 277 * delsartePoly 7 (krawtchouk 7 53) a 0 = 18155728136 * a 0) ∧
    (∀ deg, 7 ≤ deg → ∀ B, PrimalFeasible 7 53 deg 39 B → 277 * sumRange 54 B ≤ 18155728136 * B 0) ∧
    (∀ deg, deg ≤ 53 → ∀ a, DualFeasible 7 53 deg 39 a →
      18155728136 * a 0 ≤ 277 * delsartePoly deg (krawtchouk 7 53) a 0) ∧
    (∀ C, IsCode 7 53 39 C → 277 * Int.ofNat C.length ≤ 18155728136 ∧ C.length < 7 ^ 10) ∧
    (∀ C, IsCode 7 54 39 C → 277 * Int.ofNat C.length ≤ 127090096952 ∧ C.length < 7 ^ 11) ∧
    18155728136 + 60089915837 = 277 * 7 ^ 10 ∧
    7 * 18155728136 = 127090096952 ∧
    49 * 18155728136 = 889630678664 := by
  have hP_feas : PrimalFeasible 7 53 53 39 (primalFn primal_gf7_53_39) :=
    primalFeasible_of_check 7 53 53 39 primal_gf7_53_39
      (Nat.zero_lt_succ 5816) rfl rfl rfl
  have hP_sum : sumRange 54 (primalFn primal_gf7_53_39) = Int.ofNat 381270290856 :=
    sumRange_primalFn 53 primal_gf7_53_39 (checkSparseBound_sound 53 primal_gf7_53_39 rfl)
  have hP_eq : 277 * sumRange 54 (primalFn primal_gf7_53_39) = 18155728136 * primalFn primal_gf7_53_39 0 := by
    rw [hP_sum]
    rfl
  have hD_feas : DualFeasible 7 53 7 39 (dualFn dual_gf7_53_39) :=
    dualFeasible_of_check 7 53 7 39 dual_gf7_53_39
      (Nat.zero_lt_succ 11005763) (Nat.le_add_right 39 15) rfl
  have hD_f0 : delsartePoly 7 (krawtchouk 7 53) (dualFn dual_gf7_53_39) 0 = Int.ofNat 721363390299552 :=
    delsartePoly_zero_of_check 7 53 7 dual_gf7_53_39 721363390299552 rfl
  have hD_eq : 277 * delsartePoly 7 (krawtchouk 7 53) (dualFn dual_gf7_53_39) 0 =
      18155728136 * dualFn dual_gf7_53_39 0 := by
    rw [hD_f0]
    rfl
  have hgap53 : 18155728136 + 60089915837 = 277 * 7 ^ 10 := rfl
  have hgap54 : 127090096952 + 420629410859 = 277 * 7 ^ 11 := rfl
  have hD_pos : (0 : Int) < 277 := int_ofNat_lt (Nat.zero_lt_succ 276)
  have hcode53 : ∀ C, IsCode 7 53 39 C → 277 * Int.ofNat C.length ≤ 18155728136 := by
    intro C hC
    have hcode := code_delsarte_bound 7 53 7 39 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 38)
      C (dualFn dual_gf7_53_39) hC hD_feas
    have h := cross_mul_upper (B0 := 1) hD_feas.1 hD_pos hD_eq (by rw [int_one_mul]; exact hcode)
    rw [int_mul_one] at h
    exact h
  refine ⟨⟨primalFn primal_gf7_53_39, hP_feas, hP_eq⟩,
          ⟨dualFn dual_gf7_53_39, hD_feas, hD_eq⟩, ?_, ?_, ?_, ?_, hgap53, rfl, rfl⟩
  · intro deg hdeg B hB
    have hweak := delsarte_weak_duality 7 53 7 39 B (dualFn dual_gf7_53_39)
      (primal_feasible_mono hdeg hB) hD_feas
    exact cross_mul_upper hD_feas.1 hD_pos hD_eq hweak
  · intro deg hdeg a ha
    have hweak := delsarte_weak_duality 7 53 deg 39 (primalFn primal_gf7_53_39) a
      (primal_feasible_mono hdeg hP_feas) ha
    exact cross_mul_lower hP_feas.1 hD_pos hP_eq hweak
  · intro C hC
    have hsc := hcode53 C hC
    exact ⟨hsc, nat_lt_of_scaled_bound hsc (nat_lt_of_add_succ (b := 60089915836) hgap53)⟩
  · intro C hC
    have hsc := code_shortening_bound 7 53 39 277 18155728136 hcode53 C hC
    exact ⟨hsc, nat_lt_of_scaled_bound hsc (nat_lt_of_add_succ (b := 420629410858) hgap54)⟩

/-! ### Companion Exclusions and Concrete Repetition-Code Non-Vacuity Witness -/

private theorem hammingDist_const_ne (n a b : Nat) (h : a ≠ b) :
    hammingDist n (fun _ => a) (fun _ => b) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change hammingDist k (fun _ => a) (fun _ => b) + (if a = b then 0 else 1) = k + 1
    rw [ih, ite_of_false _ _ h]

private def rep7 : List (Nat → Nat) :=
  [fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, fun _ => 4, fun _ => 5, fun _ => 6]

private theorem rep7_isCode (d : Nat) (hd : d ≤ 55) : IsCode 7 55 d rep7 := by
  refine ⟨?_, ?_⟩
  · intro x hx t _
    cases hx with
    | head => exact Nat.zero_lt_succ 6
    | tail _ hx => cases hx with
      | head => exact Nat.succ_lt_succ (Nat.zero_lt_succ 5)
      | tail _ hx => cases hx with
        | head => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4))
        | tail _ hx => cases hx with
          | head => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))
          | tail _ hx => cases hx with
            | head => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
            | tail _ hx => cases hx with
              | head => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              | tail _ hx => cases hx with
                | head => exact Nat.lt_succ_self 6
                | tail _ hx => cases hx
  · unfold rep7 PairwiseDist
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 0 1 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy with
        | head => rw [hammingDist_const_ne 55 0 2 (nat_ne_of_add_succ 1 rfl)]; exact hd
        | tail _ hy => cases hy with
          | head => rw [hammingDist_const_ne 55 0 3 (nat_ne_of_add_succ 2 rfl)]; exact hd
          | tail _ hy => cases hy with
            | head => rw [hammingDist_const_ne 55 0 4 (nat_ne_of_add_succ 3 rfl)]; exact hd
            | tail _ hy => cases hy with
              | head => rw [hammingDist_const_ne 55 0 5 (nat_ne_of_add_succ 4 rfl)]; exact hd
              | tail _ hy => cases hy with
                | head => rw [hammingDist_const_ne 55 0 6 (nat_ne_of_add_succ 5 rfl)]; exact hd
                | tail _ hy => cases hy
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 1 2 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy with
        | head => rw [hammingDist_const_ne 55 1 3 (nat_ne_of_add_succ 1 rfl)]; exact hd
        | tail _ hy => cases hy with
          | head => rw [hammingDist_const_ne 55 1 4 (nat_ne_of_add_succ 2 rfl)]; exact hd
          | tail _ hy => cases hy with
            | head => rw [hammingDist_const_ne 55 1 5 (nat_ne_of_add_succ 3 rfl)]; exact hd
            | tail _ hy => cases hy with
              | head => rw [hammingDist_const_ne 55 1 6 (nat_ne_of_add_succ 4 rfl)]; exact hd
              | tail _ hy => cases hy
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 2 3 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy with
        | head => rw [hammingDist_const_ne 55 2 4 (nat_ne_of_add_succ 1 rfl)]; exact hd
        | tail _ hy => cases hy with
          | head => rw [hammingDist_const_ne 55 2 5 (nat_ne_of_add_succ 2 rfl)]; exact hd
          | tail _ hy => cases hy with
            | head => rw [hammingDist_const_ne 55 2 6 (nat_ne_of_add_succ 3 rfl)]; exact hd
            | tail _ hy => cases hy
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 3 4 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy with
        | head => rw [hammingDist_const_ne 55 3 5 (nat_ne_of_add_succ 1 rfl)]; exact hd
        | tail _ hy => cases hy with
          | head => rw [hammingDist_const_ne 55 3 6 (nat_ne_of_add_succ 2 rfl)]; exact hd
          | tail _ hy => cases hy
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 4 5 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy with
        | head => rw [hammingDist_const_ne 55 4 6 (nat_ne_of_add_succ 1 rfl)]; exact hd
        | tail _ hy => cases hy
    · intro y hy
      cases hy with
      | head => rw [hammingDist_const_ne 55 5 6 (nat_ne_of_add_succ 0 rfl)]; exact hd
      | tail _ hy => cases hy
    · intro _ hy
      cases hy

theorem gf7_companion_exclusions_and_nonvacuity :
    (∀ C, IsCode 7 56 41 C → C.length < 7 ^ 10) ∧
    (∀ C, IsCode 7 56 40 C → C.length < 7 ^ 11) ∧
    (∀ C, IsCode 7 57 41 C → C.length < 7 ^ 11) ∧
    (∃ C, IsCode 7 55 40 C ∧ IsCode 7 55 39 C ∧ C.length = 7) := by
  have h56_41 : DualFeasible 7 56 7 41 (dualFn dual_gf7_56_41) :=
    dualFeasible_of_check 7 56 7 41 dual_gf7_56_41
      (Nat.zero_lt_succ 6136244) (Nat.le_add_right 41 16) rfl
  have hf56_41 : delsartePoly 7 (krawtchouk 7 56) (dualFn dual_gf7_56_41) 0 = Int.ofNat 972401588479125 :=
    delsartePoly_zero_of_check 7 56 7 dual_gf7_56_41 972401588479125 rfl
  have h56_40 : DualFeasible 7 56 8 40 (dualFn dual_gf7_56_40) :=
    dualFeasible_of_check 7 56 8 40 dual_gf7_56_40
      (Nat.zero_lt_succ 40123775) (Nat.le_add_right 40 17) rfl
  have hf56_40 : delsartePoly 8 (krawtchouk 7 56) (dualFn dual_gf7_56_40) 0 = Int.ofNat 65767830901893120 :=
    delsartePoly_zero_of_check 7 56 8 dual_gf7_56_40 65767830901893120 rfl
  have h57_41 : DualFeasible 7 57 8 41 (dualFn dual_gf7_57_41) :=
    dualFeasible_of_check 7 57 8 41 dual_gf7_57_41
      (Nat.zero_lt_succ 69953192) (Nat.le_add_right 41 17) rfl
  have hf57_41 : delsartePoly 8 (krawtchouk 7 57) (dualFn dual_gf7_57_41) 0 = Int.ofNat 77597646760634175 :=
    delsartePoly_zero_of_check 7 57 8 dual_gf7_57_41 77597646760634175 rfl
  refine ⟨?_, ?_, ?_, ⟨rep7, rep7_isCode 40 (Nat.le_add_right 40 15), rep7_isCode 39 (Nat.le_add_right 39 16), rfl⟩⟩
  · intro C hC
    have h := code_delsarte_bound 7 56 7 41 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 40)
      C (dualFn dual_gf7_56_41) hC h56_41
    rw [hf56_41] at h
    exact nat_lt_of_scaled_bound h
      (nat_lt_of_add_succ (b := 760935745820879) rfl)
  · intro C hC
    have h := code_delsarte_bound 7 56 8 40 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 39)
      C (dualFn dual_gf7_56_40) hC h56_40
    rw [hf56_40] at h
    exact nat_lt_of_scaled_bound h
      (nat_lt_of_add_succ (b := 13569984413048447) rfl)
  · intro C hC
    have h := code_delsarte_bound 7 57 8 41 (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 40)
      C (dualFn dual_gf7_57_41) hC h57_41
    rw [hf57_41] at h
    exact nat_lt_of_scaled_bound h
      (nat_lt_of_add_succ (b := 60722672516506223) rfl)

end GF7Delsarte