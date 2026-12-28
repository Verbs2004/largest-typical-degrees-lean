import FiniteThresholdRounding
import ArcsineReferenceEnergy

/-!
# Positions obtained by single-threshold rounding

The construction is finite: `C` is a position box, `B` its nonintegral
sites, and the selected increments lower the integer floor area to exactly
`n`.  No Young-diagram or energy statement is assumed here.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- The vacuum cumulative position `min(j,0)` as an integer. -/
def vacuumPositionInt (j : ℤ) : ℤ := min j 0

/-- The real vacuum cumulative position. -/
noncomputable def vacuumPosition (j : ℤ) : ℝ := (vacuumPositionInt j : ℝ)

@[simp] theorem vacuumPosition_eq_vacuumProfile (j : ℤ) :
    vacuumPosition j = vacuumPositionInt j := rfl

/-- Integer floor area of a reference position on a finite position set. -/
def roundedFloorArea (P : ℤ → ℝ) (C : Finset ℤ) : ℤ :=
  ∑ j ∈ C, (vacuumPositionInt j - ⌊P j⌋)

/-- The unrounded position defect relative to the vacuum. -/
noncomputable def positionDefect (P : ℤ → ℝ) (j : ℤ) : ℝ :=
  vacuumPosition j - P j

/-- The integer position after the selected adjacent-integer increments. -/
noncomputable def roundedPosition {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (j : ℤ) : ℤ :=
  ⌊P j⌋ + if j ∈ R.increments then 1 else 0

/-- The discrepancy `u_j` between rounded and unrounded positions. -/
noncomputable def roundedPositionDiscrepancy {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (j : ℤ) : ℝ :=
  (roundedPosition R j : ℝ) - P j

/-- First difference of the rounded position, the candidate Maya word. -/
def roundedEta {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (j : ℤ) : ℤ :=
  roundedPosition R (j + 1) - roundedPosition R j

@[simp] theorem increments_subset {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) : R.increments ⊆ B := by
  intro j hj
  exact ((R.mem_increments_iff j).1 hj).1

theorem threshold_le_fract_of_mem {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) {j : ℤ} (hj : j ∈ R.increments) :
    R.threshold ≤ Int.fract (P j) := by
  rcases ((R.mem_increments_iff j).1 hj).2 with h | h
  · exact h.le
  · exact h.1.le

theorem fract_le_threshold_of_not_mem {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) {j : ℤ}
    (hjB : j ∈ B) (hj : j ∉ R.increments) : Int.fract (P j) ≤ R.threshold := by
  have H := (R.mem_increments_iff j).not.1 (by simpa using hj)
  push_neg at H
  exact (H hjB).1

@[simp] theorem roundedPositionDiscrepancy_of_mem {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) {j : ℤ} (hj : j ∈ R.increments) :
    roundedPositionDiscrepancy R j = 1 - Int.fract (P j) := by
  simp only [roundedPositionDiscrepancy, roundedPosition, hj, if_true]
  have H := Int.fract_add_floor (P j)
  push_cast
  linarith

@[simp] theorem roundedPositionDiscrepancy_of_not_mem {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) {j : ℤ} (hj : j ∉ R.increments) :
    roundedPositionDiscrepancy R j = -Int.fract (P j) := by
  simp only [roundedPositionDiscrepancy, roundedPosition, hj, if_false]
  have H := Int.fract_add_floor (P j)
  push_cast
  linarith

/-- The threshold discrepancy lies in an interval of length exactly one. -/
theorem roundedPositionDiscrepancy_mem {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k)
    (hP : ∀ j ∉ B, Int.fract (P j) = 0) (j : ℤ) :
    -R.threshold ≤ roundedPositionDiscrepancy R j ∧
      roundedPositionDiscrepancy R j ≤ 1 - R.threshold := by
  by_cases hj : j ∈ R.increments
  · rw [roundedPositionDiscrepancy_of_mem R hj]
    have hlow := threshold_le_fract_of_mem R hj
    have hf := Int.fract_lt_one (P j)
    have hτ := R.threshold_nonneg
    constructor <;> linarith
  · rw [roundedPositionDiscrepancy_of_not_mem R hj]
    by_cases hjB : j ∈ B
    · have hup := fract_le_threshold_of_not_mem R hjB hj
      have hf := Int.fract_nonneg (P j)
      have hτ := R.threshold_le_one
      constructor <;> linarith
    · rw [hP j hjB]
      have hτ0 := R.threshold_nonneg
      have hτ1 := R.threshold_le_one
      constructor <;> linarith

theorem abs_roundedPositionDiscrepancy_le_one {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k)
    (hP : ∀ j ∉ B, Int.fract (P j) = 0) (j : ℤ) :
    |roundedPositionDiscrepancy R j| ≤ 1 := by
  have H := roundedPositionDiscrepancy_mem R hP j
  have hτ0 := R.threshold_nonneg
  have hτ1 := R.threshold_le_one
  rw [abs_le]
  constructor <;> linarith

theorem abs_roundedPositionDiscrepancy_step_le_one {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k)
    (hP : ∀ j ∉ B, Int.fract (P j) = 0) (j : ℤ) :
    |roundedPositionDiscrepancy R (j + 1) - roundedPositionDiscrepancy R j| ≤ 1 := by
  have H1 := roundedPositionDiscrepancy_mem R hP (j + 1)
  have H0 := roundedPositionDiscrepancy_mem R hP j
  rw [abs_le]
  constructor <;> linarith

/-- The candidate Maya word is binary wherever the reference density is
strictly between zero and one. -/
theorem roundedEta_eq_zero_or_one_of_strict {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k)
    (hP : ∀ j ∉ B, Int.fract (P j) = 0) {j : ℤ}
    (hj : 0 < P (j + 1) - P j ∧ P (j + 1) - P j < 1) :
    roundedEta R j = 0 ∨ roundedEta R j = 1 := by
  have hd := abs_roundedPositionDiscrepancy_step_le_one R hP j
  have he : (roundedEta R j : ℝ) = (P (j + 1) - P j) +
      (roundedPositionDiscrepancy R (j + 1) - roundedPositionDiscrepancy R j) := by
    simp only [roundedEta, roundedPositionDiscrepancy]
    push_cast
    ring
  have hb := abs_le.1 hd
  have hlo : (-1 : ℝ) < (roundedEta R j : ℝ) := by rw [he]; linarith [hj.1]
  have hhi : (roundedEta R j : ℝ) < 2 := by rw [he]; linarith [hj.2]
  have hlo' : (-1 : ℤ) < roundedEta R j := by exact_mod_cast hlo
  have hhi' : roundedEta R j < (2 : ℤ) := by exact_mod_cast hhi
  omega

/-- Pointwise exact area after rounding. -/
theorem sum_vacuum_sub_roundedPosition {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (C : Finset ℤ) (hBC : B ⊆ C) :
    (∑ j ∈ C, (vacuumPosition j - (roundedPosition R j : ℝ))) =
      (roundedFloorArea P C : ℝ) - (k : ℝ) := by
  have hSC : R.increments ⊆ C := (increments_subset R).trans hBC
  have hfilter : C.filter (fun j => j ∈ R.increments) = R.increments := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hSC h, h⟩
  calc
    _ = (∑ j ∈ C, ((vacuumPositionInt j - ⌊P j⌋ : ℤ) : ℝ)) -
        ∑ j ∈ C, (if j ∈ R.increments then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjs : j ∈ R.increments <;>
        simp [vacuumPosition, roundedPosition, hjs] <;> ring
    _ = (roundedFloorArea P C : ℝ) - (k : ℝ) := by
      rw [← Finset.sum_filter, hfilter]
      simp [roundedFloorArea, R.card_increments]

/-- The defect is the integer floor defect minus the fractional part. -/
theorem positionDefect_eq_floor_sub_fract (P : ℤ → ℝ) (j : ℤ) :
    positionDefect P j = ((vacuumPositionInt j - ⌊P j⌋ : ℤ) : ℝ) - Int.fract (P j) := by
  have H := Int.fract_add_floor (P j)
  simp only [positionDefect, vacuumPosition]
  push_cast
  linarith

theorem sum_positionDefect (P : ℤ → ℝ) (C : Finset ℤ) :
    (∑ j ∈ C, positionDefect P j) =
      (roundedFloorArea P C : ℝ) - ∑ j ∈ C, Int.fract (P j) := by
  simp_rw [positionDefect_eq_floor_sub_fract]
  rw [Finset.sum_sub_distrib]
  simp [roundedFloorArea]

/-- The exact number of increments prescribed by the area defect. -/
def thresholdIncrementCount (P : ℤ → ℝ) (C : Finset ℤ) (n : ℕ) : ℕ :=
  (roundedFloorArea P C - (n : ℤ)).toNat

/-- The reference-area bounds make the prescribed increment count a valid
cardinality in the nonintegral position set. -/
theorem thresholdIncrementCount_spec {P : ℤ → ℝ} {C : Finset ℤ} {n : ℕ}
    (hlower : (n : ℝ) ≤ ∑ j ∈ C, positionDefect P j)
    (hupper : (∑ j ∈ C, positionDefect P j) ≤ (n : ℝ) + 1 / 8) :
    let B := C.filter (fun j => Int.fract (P j) ≠ 0)
    let k := thresholdIncrementCount P C n
    k ≤ B.card ∧
      ((k : ℤ) = roundedFloorArea P C - (n : ℤ)) := by
  classical
  dsimp only
  let B : Finset ℤ := C.filter (fun j => Int.fract (P j) ≠ 0)
  let z : ℤ := roundedFloorArea P C - (n : ℤ)
  have hBC : B ⊆ C := Finset.filter_subset _ _
  have hfract0 : ∀ j ∈ C, j ∉ B → Int.fract (P j) = 0 := by
    intro j hjC hjB
    by_contra hf
    exact hjB (Finset.mem_filter.2 ⟨hjC, hf⟩)
  have hsum_fract : (∑ j ∈ C, Int.fract (P j)) = ∑ j ∈ B, Int.fract (P j) := by
    symm
    apply Finset.sum_subset hBC
    intro j hjC hjB
    exact hfract0 j hjC hjB
  have hfract_nonneg : 0 ≤ ∑ j ∈ C, Int.fract (P j) :=
    Finset.sum_nonneg (fun _ _ => Int.fract_nonneg _)
  have hfract_le : (∑ j ∈ C, Int.fract (P j)) ≤ (B.card : ℝ) := by
    rw [hsum_fract]
    calc
      _ ≤ ∑ _j ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => (Int.fract_lt_one _).le)
      _ = (B.card : ℝ) := by simp
  have harea := sum_positionDefect P C
  have hz0 : 0 ≤ z := by
    have hzR : (0 : ℝ) ≤ (z : ℝ) := by
      dsimp [z]
      push_cast
      rw [harea] at hlower
      linarith
    exact_mod_cast hzR
  have hzm : z ≤ (B.card : ℤ) := by
    by_contra! hz
    have hzR : ((B.card : ℤ) : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz
    dsimp [z] at hzR
    push_cast at hzR
    rw [harea] at hupper
    linarith
  have hcount : thresholdIncrementCount P C n = z.toNat := rfl
  constructor
  · rw [hcount]
    exact Int.toNat_le.2 hzm
  · rw [hcount]
    exact Int.toNat_of_nonneg hz0

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The integer vacuum position has the integer vacuum Maya word as its
first difference. -/
theorem vacuumPositionInt_firstDiff (j : ℤ) :
    vacuumPositionInt (j + 1) - vacuumPositionInt j = vacuum j := by
  rcases lt_trichotomy j (-1) with hj | rfl | hj
  · have hj0 : j + 1 < 0 := by omega
    have hj0' : j < 0 := by omega
    simp [vacuumPositionInt, vacuum, hj0, hj0', min_eq_left hj0.le,
      min_eq_left hj0'.le]
  · simp [vacuumPositionInt, vacuum]
  · have hj0 : 0 ≤ j := by omega
    have hj1 : 0 ≤ j + 1 := by omega
    simp [vacuumPositionInt, vacuum, hj0, hj1, min_eq_right hj0,
      min_eq_right hj1]

/-- At an integral vacuum position outside the selection box, threshold
rounding leaves the integer position unchanged. -/
theorem roundedPosition_eq_vacuumPositionInt {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) {j : ℤ} (hjB : j ∉ B)
    (hP : P j = vacuumPosition j) :
    roundedPosition R j = vacuumPositionInt j := by
  have hjS : j ∉ R.increments := fun hj => hjB (increments_subset R hj)
  simp [roundedPosition, hjS, hP, vacuumPosition]

end LargestTypicalDegrees
