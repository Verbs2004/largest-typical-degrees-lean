import ArcsinePositionSupport
import ThresholdEnergy
import IntervalResidualEnergy

/-!
# The actual single-threshold rounded arcsine configuration

At `t = sqrt n`, round the cumulative arcsine position down and increment the
nonintegral positions with the largest fractional parts, breaking ties in
favour of the larger site.  The number of increments is forced by the exact
area.  This module constructs that configuration itself; no rounded
configuration hypothesis appears in its main definitions.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The paper's scale. -/
noncomputable def arcsineScale (n : ℕ) : ℝ := Real.sqrt (n : ℝ)

/-- The cumulative arcsine position at the paper's scale. -/
noncomputable def arcsineReferencePosition (n : ℕ) : ℤ → ℝ :=
  boundedLawPosition (arcsineRoundedLaw (arcsineScale n))

/-- A finite box containing every non-vacuum position. -/
noncomputable def arcsinePositionBox (n : ℕ) : Finset ℤ :=
  lawBox (arcsineRoundedLaw (arcsineScale n)).radius

/-- The nonintegral positions eligible for an upward rounding increment. -/
noncomputable def arcsineNonintegralBox (n : ℕ) : Finset ℤ :=
  (arcsinePositionBox n).filter (fun j => Int.fract (arcsineReferencePosition n j) ≠ 0)

/-- The exact number of upward increments needed to reach area `n`. -/
def arcsineIncrementCount (n : ℕ) : ℕ :=
  thresholdIncrementCount (arcsineReferencePosition n) (arcsinePositionBox n) n

/-- Validity of the increment count, from the arcsine area bounds. -/
theorem arcsineIncrementCount_spec (n : ℕ) :
    arcsineIncrementCount n ≤ (arcsineNonintegralBox n).card ∧
      ((arcsineIncrementCount n : ℤ) =
        roundedFloorArea (arcsineReferencePosition n) (arcsinePositionBox n) - (n : ℤ)) := by
  apply thresholdIncrementCount_spec
    (P := arcsineReferencePosition n) (C := arcsinePositionBox n) (n := n)
  · simpa [arcsineReferencePosition, arcsinePositionBox, arcsineScale] using
      (arcsinePositionDefect_bounds_sqrt n).1
  · simpa [arcsineReferencePosition, arcsinePositionBox, arcsineScale] using
      (arcsinePositionDefect_bounds_sqrt n).2

/-- The concrete lexicographic single-threshold selection at rank `n`. -/
noncomputable def arcsineRoundedSelection (n : ℕ) :
    SingleThresholdSelection (arcsineReferencePosition n)
      (arcsineNonintegralBox n) (arcsineIncrementCount n) :=
  chooseThresholdSelection _ _ (arcsineIncrementCount_spec n).1

/-- The actual rounded cumulative position. -/
noncomputable def arcsineRoundedPosition (n : ℕ) : ℤ → ℤ :=
  roundedPosition (arcsineRoundedSelection n)

/-- Its first difference, the candidate Maya configuration. -/
noncomputable def arcsineRoundedEta (n : ℕ) : ℤ → ℤ := fun j =>
  arcsineRoundedPosition n (j + 1) - arcsineRoundedPosition n j

/-- The real perturbation from the smoothed arcsine profile. -/
noncomputable def arcsineRoundedPerturbation (n : ℕ) : ℤ → ℝ := fun j =>
  (arcsineRoundedEta n j : ℝ) - smoothedArcsine (arcsineScale n) j

/-- The position discrepancy `u_j`. -/
noncomputable def arcsineRoundedDiscrepancy (n : ℕ) : ℤ → ℝ :=
  roundedPositionDiscrepancy (arcsineRoundedSelection n)

/-- Integral vacuum positions are not eligible for increments. -/
theorem notMem_arcsineNonintegralBox_of_vacuum {n : ℕ} {j : ℤ}
    (h : arcsineReferencePosition n j = vacuumPosition j) :
    j ∉ arcsineNonintegralBox n := by
  intro hj
  have hf := (Finset.mem_filter.1 hj).2
  rw [h, vacuumPosition] at hf
  exact hf (Int.fract_intCast _)

/-- The reference position is the vacuum outside its defining box. -/
theorem arcsineReferencePosition_eq_vacuum_of_notMem {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : j ∉ arcsinePositionBox n) :
    arcsineReferencePosition n j = vacuumPosition j := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  simp only [arcsinePositionBox, mem_lawBox, not_and_or, not_le] at hj
  rcases hj with hj | hj
  · exact boundedLawPosition_eq_vacuum_of_le_neg _ (symmetric_arcsineRoundedLaw _)
      (by simpa [arcsineReferencePosition] using hj.le)
  · exact boundedLawPosition_eq_vacuum_of_ge _
      (by simpa [arcsineReferencePosition] using hj.le)

/-- Fractional parts vanish outside the nonintegral selection box. -/
theorem arcsineReferencePosition_fract_eq_zero_of_notMem {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : j ∉ arcsineNonintegralBox n) :
    Int.fract (arcsineReferencePosition n j) = 0 := by
  by_cases hjC : j ∈ arcsinePositionBox n
  · by_contra hf
    exact hj (Finset.mem_filter.2 ⟨hjC, hf⟩)
  · rw [arcsineReferencePosition_eq_vacuum_of_notMem hn hjC, vacuumPosition]
    exact Int.fract_intCast _

/-- Exact area of the actual rounded configuration. -/
theorem sum_vacuum_sub_arcsineRoundedPosition (n : ℕ) :
    (∑ j ∈ arcsinePositionBox n,
      (vacuumPosition j - (arcsineRoundedPosition n j : ℝ))) = (n : ℝ) := by
  have hBC : arcsineNonintegralBox n ⊆ arcsinePositionBox n :=
    Finset.filter_subset _ _
  rw [arcsineRoundedPosition, sum_vacuum_sub_roundedPosition _ _ hBC]
  have hk := (arcsineIncrementCount_spec n).2
  have hkR : (arcsineIncrementCount n : ℝ) =
      (roundedFloorArea (arcsineReferencePosition n) (arcsinePositionBox n) : ℝ) - (n : ℝ) := by
    exact_mod_cast hk
  rw [hkR]
  ring

/-- Sharp right vacuum positions of the rounded configuration. -/
theorem arcsineRoundedPosition_eq_vacuum_of_ceil_le {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : ⌈2 * arcsineScale n⌉ ≤ j) :
    arcsineRoundedPosition n j = vacuumPositionInt j := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hP : arcsineReferencePosition n j = vacuumPosition j :=
    boundedLawPosition_arcsine_eq_vacuum_of_ceil_le ht hj
  exact roundedPosition_eq_vacuumPositionInt _
    (notMem_arcsineNonintegralBox_of_vacuum hP) hP

/-- Sharp left vacuum positions of the rounded configuration. -/
theorem arcsineRoundedPosition_eq_vacuum_of_le_neg_ceil {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : j ≤ -⌈2 * arcsineScale n⌉) :
    arcsineRoundedPosition n j = vacuumPositionInt j := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hP : arcsineReferencePosition n j = vacuumPosition j :=
    boundedLawPosition_arcsine_eq_vacuum_of_le_neg_ceil ht hj
  exact roundedPosition_eq_vacuumPositionInt _
    (notMem_arcsineNonintegralBox_of_vacuum hP) hP

/-- Right vacuum word at and above the support ceiling. -/
theorem arcsineRoundedEta_eq_vacuum_of_ceil_le {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : ⌈2 * arcsineScale n⌉ ≤ j) :
    arcsineRoundedEta n j = vacuum j := by
  unfold arcsineRoundedEta
  rw [arcsineRoundedPosition_eq_vacuum_of_ceil_le hn hj,
    arcsineRoundedPosition_eq_vacuum_of_ceil_le hn (hj.trans (by omega))]
  exact vacuumPositionInt_firstDiff j

/-- Left vacuum word strictly below the negative support ceiling. -/
theorem arcsineRoundedEta_eq_vacuum_of_lt_neg_ceil {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : j < -⌈2 * arcsineScale n⌉) :
    arcsineRoundedEta n j = vacuum j := by
  unfold arcsineRoundedEta
  rw [arcsineRoundedPosition_eq_vacuum_of_le_neg_ceil hn hj.le,
    arcsineRoundedPosition_eq_vacuum_of_le_neg_ceil hn (by omega)]
  exact vacuumPositionInt_firstDiff j

/-- The rounded configuration is binary at every site. -/
theorem arcsineRoundedEta_eq_zero_or_one {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    arcsineRoundedEta n j = 0 ∨ arcsineRoundedEta n j = 1 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  by_cases hjbulk : -⌈2 * arcsineScale n⌉ ≤ j ∧ j < ⌈2 * arcsineScale n⌉
  · have hstrict : 0 < arcsineReferencePosition n (j + 1) - arcsineReferencePosition n j ∧
        arcsineReferencePosition n (j + 1) - arcsineReferencePosition n j < 1 := by
      rw [arcsineReferencePosition, boundedLawPosition_arcsine_firstDiff ht]
      exact smoothedArcsine_mem_Ioo_of_bulk ht hjbulk
    exact roundedEta_eq_zero_or_one_of_strict _
      (fun i hi => arcsineReferencePosition_fract_eq_zero_of_notMem hn hi) hstrict
  · have hj : j < -⌈2 * arcsineScale n⌉ ∨ ⌈2 * arcsineScale n⌉ ≤ j := by
      rcases not_and_or.1 hjbulk with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases hj with hj | hj
    · rw [arcsineRoundedEta_eq_vacuum_of_lt_neg_ceil hn hj]
      by_cases hj0 : j < 0 <;> simp [vacuum, hj0]
    · rw [arcsineRoundedEta_eq_vacuum_of_ceil_le hn hj]
      have hC0 : 0 ≤ ⌈2 * arcsineScale n⌉ := Int.ceil_nonneg (by positivity)
      have hj0 : ¬ j < 0 := by omega
      simp [vacuum, hj0]

/-- The arcsine perturbation is the generic position perturbation. -/
theorem arcsineRoundedPerturbation_eq_roundedPerturbation {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    arcsineRoundedPerturbation n j = roundedPerturbation (arcsineRoundedSelection n) j := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  simp only [arcsineRoundedPerturbation, roundedPerturbation,
    arcsineReferencePosition]
  rw [boundedLawPosition_arcsine_firstDiff ht]
  rfl

/-- Every discrepancy of the actual configuration is at most one in absolute
value. -/
theorem abs_arcsineRoundedDiscrepancy_le_one {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    |arcsineRoundedDiscrepancy n j| ≤ 1 := by
  exact abs_roundedPositionDiscrepancy_le_one _
    (fun i hi => arcsineReferencePosition_fract_eq_zero_of_notMem hn hi) j

/-- Any two actual position discrepancies differ by at most one. -/
theorem abs_arcsineRoundedDiscrepancy_sub_le_one {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) :
    |arcsineRoundedDiscrepancy n i - arcsineRoundedDiscrepancy n j| ≤ 1 := by
  exact abs_roundedPositionDiscrepancy_sub_le_one _
    (fun k hk => arcsineReferencePosition_fract_eq_zero_of_notMem hn hk) i j

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The radius used for all finite energy sums. -/
noncomputable def arcsineEnergyRadius (n : ℕ) : ℕ :=
  (arcsineRoundedLaw (arcsineScale n)).radius

@[simp] theorem arcsinePositionBox_eq_supportBox (n : ℕ) :
    arcsinePositionBox n = supportBox (arcsineEnergyRadius n) := rfl

/-- Vacuum positions at or to the right of the padded support radius. -/
theorem arcsineRoundedPosition_eq_vacuum_of_ge_radius {n : ℕ} {j : ℤ}
    (hj : (arcsineEnergyRadius n : ℤ) ≤ j) :
    arcsineRoundedPosition n j = vacuumPositionInt j := by
  have hP : arcsineReferencePosition n j = vacuumPosition j :=
    boundedLawPosition_eq_vacuum_of_ge _ hj
  exact roundedPosition_eq_vacuumPositionInt _
    (notMem_arcsineNonintegralBox_of_vacuum hP) hP

/-- Vacuum positions at or to the left of the padded support radius. -/
theorem arcsineRoundedPosition_eq_vacuum_of_le_neg_radius {n : ℕ} {j : ℤ}
    (hj : j ≤ -(arcsineEnergyRadius n : ℤ)) :
    arcsineRoundedPosition n j = vacuumPositionInt j := by
  have hP : arcsineReferencePosition n j = vacuumPosition j :=
    boundedLawPosition_eq_vacuum_of_le_neg _ (symmetric_arcsineRoundedLaw _) hj
  exact roundedPosition_eq_vacuumPositionInt _
    (notMem_arcsineNonintegralBox_of_vacuum hP) hP

/-- A rounded discrepancy vanishes at a common vacuum position. -/
theorem arcsineRoundedDiscrepancy_eq_zero_of_vacuum {n : ℕ} {j : ℤ}
    (hr : arcsineRoundedPosition n j = vacuumPositionInt j)
    (hp : arcsineReferencePosition n j = vacuumPosition j) :
    arcsineRoundedDiscrepancy n j = 0 := by
  change (arcsineRoundedPosition n j : ℝ) - arcsineReferencePosition n j = 0
  rw [hr, hp, vacuumPosition]
  ring

/-- The actual Maya perturbation vanishes outside the energy box. -/
theorem arcsineRoundedPerturbation_eq_zero_of_notMem {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : j ∉ supportBox (arcsineEnergyRadius n)) :
    arcsineRoundedPerturbation n j = 0 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have heta : arcsineRoundedEta n j = vacuum j := by
    simp only [supportBox, Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hj | hj
    · unfold arcsineRoundedEta
      rw [arcsineRoundedPosition_eq_vacuum_of_le_neg_radius (by omega),
        arcsineRoundedPosition_eq_vacuum_of_le_neg_radius (by omega)]
      exact vacuumPositionInt_firstDiff j
    · unfold arcsineRoundedEta
      rw [arcsineRoundedPosition_eq_vacuum_of_ge_radius (by omega),
        arcsineRoundedPosition_eq_vacuum_of_ge_radius (by omega)]
      exact vacuumPositionInt_firstDiff j
  have hrho : smoothedArcsine (arcsineScale n) j = vacuumProfile j :=
    smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht (N := arcsineEnergyRadius n)
      le_rfl hj
  simp only [arcsineRoundedPerturbation, heta, hrho, vacuum_cast_eq_vacuumProfile]
  ring

/-- Zero charge of the actual rounded perturbation on its energy box. -/
theorem sum_arcsineRoundedPerturbation {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ supportBox (arcsineEnergyRadius n), arcsineRoundedPerturbation n i) = 0 := by
  have hfun : arcsineRoundedPerturbation n =
      roundedPerturbation (arcsineRoundedSelection n) :=
    funext (arcsineRoundedPerturbation_eq_roundedPerturbation hn)
  rw [hfun]
  apply sum_roundedPerturbation_supportBox
  · change arcsineRoundedDiscrepancy n (-(arcsineEnergyRadius n : ℤ)) = 0
    apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
    · exact arcsineRoundedPosition_eq_vacuum_of_le_neg_radius le_rfl
    · exact boundedLawPosition_eq_vacuum_of_le_neg _ (symmetric_arcsineRoundedLaw _) le_rfl
  · change arcsineRoundedDiscrepancy n ((arcsineEnergyRadius n : ℤ) + 1) = 0
    apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
    · exact arcsineRoundedPosition_eq_vacuum_of_ge_radius (by omega)
    · apply boundedLawPosition_eq_vacuum_of_ge _
      change (arcsineEnergyRadius n : ℤ) ≤ (arcsineEnergyRadius n : ℤ) + 1
      omega

/-- Cumulative height at most one for the actual configuration. -/
theorem abs_cumulativeDiscrepancy_arcsineRounded_le_one {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    |cumulativeDiscrepancy (arcsineRoundedPerturbation n) (arcsineEnergyRadius n) j| ≤ 1 := by
  have hfun : arcsineRoundedPerturbation n =
      roundedPerturbation (arcsineRoundedSelection n) :=
    funext (arcsineRoundedPerturbation_eq_roundedPerturbation hn)
  rw [hfun, cumulativeDiscrepancy_roundedPerturbation_of_left]
  · exact abs_arcsineRoundedDiscrepancy_le_one hn j
  · change arcsineRoundedDiscrepancy n (-(arcsineEnergyRadius n : ℤ) - 1) = 0
    apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
    · exact arcsineRoundedPosition_eq_vacuum_of_le_neg_radius (by omega)
    · apply boundedLawPosition_eq_vacuum_of_le_neg _ (symmetric_arcsineRoundedLaw _)
      change -(arcsineEnergyRadius n : ℤ) - 1 ≤ -(arcsineEnergyRadius n : ℤ)
      omega

/-- Compatibility of the two finite window-sum normalizations. -/
theorem arcsineWindowMean_eq_referenceWindowMean (t : ℝ) (h : ℕ) (a : ℤ) :
    referenceWindowMean (smoothedArcsine t) a h = arcsineWindowMean t h a := by
  unfold referenceWindowMean intervalSum arcsineWindowMean
  exact sum_Ico_int_eq_sum_range a h (smoothedArcsine t)

/-- Exact integer-window identity for the actual rounded configuration. -/
theorem arcsineRoundedWindowCount_sub_mean {n : ℕ} (hn : 1 ≤ n) (h : ℕ) (a : ℤ) :
    ((integerWindowCount (arcsineRoundedEta n) a h : ℝ) -
      arcsineWindowMean (arcsineScale n) h a) =
        intervalSum (arcsineRoundedPerturbation n) a h := by
  rw [← arcsineWindowMean_eq_referenceWindowMean]
  exact (intervalSum_integer_sub_reference (arcsineRoundedEta n)
    (smoothedArcsine (arcsineScale n)) a h).symm

/-- Every actual interval count is within one of its unrounded expectation. -/
theorem abs_arcsineRoundedWindowCount_sub_mean_le_one {n : ℕ} (hn : 1 ≤ n)
    (h : ℕ) (a : ℤ) :
    |(integerWindowCount (arcsineRoundedEta n) a h : ℝ) -
      arcsineWindowMean (arcsineScale n) h a| ≤ 1 := by
  rw [arcsineRoundedWindowCount_sub_mean hn]
  have hfun : arcsineRoundedPerturbation n =
      roundedPerturbation (arcsineRoundedSelection n) :=
    funext (arcsineRoundedPerturbation_eq_roundedPerturbation hn)
  rw [hfun, intervalSum_roundedPerturbation]
  exact abs_arcsineRoundedDiscrepancy_sub_le_one hn _ _

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- A nonempty zero-mass reference window consists entirely of right-vacuum
sites, so its actual rounded count is zero. -/
theorem arcsineRoundedWindowCount_eq_zero_of_mean_zero {n : ℕ} (hn : 1 ≤ n)
    {h : ℕ} (hh : 0 < h) {a : ℤ}
    (hm : arcsineWindowMean (arcsineScale n) h a = 0) :
    integerWindowCount (arcsineRoundedEta n) a h = 0 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have haC : ⌈2 * arcsineScale n⌉ ≤ a := by
    by_contra! ha
    have hp := smoothedArcsine_pos_of_lt_ceil ht ha
    have hsingle : smoothedArcsine (arcsineScale n) a ≤
        arcsineWindowMean (arcsineScale n) h a := by
      unfold arcsineWindowMean
      have H := Finset.single_le_sum
        (s := Finset.range h)
        (f := fun r : ℕ => smoothedArcsine (arcsineScale n) (a + (r : ℤ)))
        (fun r _ => smoothedArcsine_nonneg (arcsineScale n) (a + (r : ℤ)))
        (show 0 ∈ Finset.range h by exact Finset.mem_range.mpr hh)
      simpa using H
    rw [hm] at hsingle
    linarith
  unfold integerWindowCount
  apply Finset.sum_eq_zero
  intro i hi
  have hai : a ≤ i := (Finset.mem_Ico.1 hi).1
  have hiC : ⌈2 * arcsineScale n⌉ ≤ i := haC.trans hai
  rw [arcsineRoundedEta_eq_vacuum_of_ceil_le hn hiC]
  have hC0 : 0 ≤ ⌈2 * arcsineScale n⌉ := Int.ceil_nonneg (by positivity)
  have hi0 : ¬ i < 0 := by omega
  simp [vacuum, hi0]

/-- A full-mass reference window consists entirely of left-vacuum sites, so
its actual rounded count is its length. -/
theorem arcsineRoundedWindowCount_eq_of_mean_eq_length {n : ℕ} (hn : 1 ≤ n)
    {h : ℕ} (hh : 0 < h) {a : ℤ}
    (hm : arcsineWindowMean (arcsineScale n) h a = (h : ℝ)) :
    integerWindowCount (arcsineRoundedEta n) a h = (h : ℤ) := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hend : a + (h : ℤ) ≤ -⌈2 * arcsineScale n⌉ := by
    by_contra! he
    have hl : -⌈2 * arcsineScale n⌉ ≤ a + (h : ℤ) - 1 := by omega
    have hidx : a + ((h - 1 : ℕ) : ℤ) = a + (h : ℤ) - 1 := by
      push_cast
      omega
    have hlast : smoothedArcsine (arcsineScale n) (a + ((h - 1 : ℕ) : ℤ)) < 1 := by
      rw [hidx]
      exact smoothedArcsine_lt_one_of_neg_ceil_le ht hl
    have hsum : arcsineWindowMean (arcsineScale n) h a < (h : ℝ) := by
      unfold arcsineWindowMean
      calc
        _ < ∑ _r ∈ Finset.range h, (1 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro r hr
            exact smoothedArcsine_le_one _ _
          · exact ⟨h - 1, Finset.mem_range.mpr (by omega), hlast⟩
        _ = (h : ℝ) := by simp
    rw [hm] at hsum
    exact (lt_irrefl _ hsum)
  unfold integerWindowCount
  calc
    _ = ∑ _i ∈ Finset.Ico a (a + (h : ℤ)), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiu : i < a + (h : ℤ) := (Finset.mem_Ico.1 hi).2
      have hiC : i < -⌈2 * arcsineScale n⌉ := lt_of_lt_of_le hiu hend
      rw [arcsineRoundedEta_eq_vacuum_of_lt_neg_ceil hn hiC]
      have hC0 : 0 ≤ ⌈2 * arcsineScale n⌉ := Int.ceil_nonneg (by positivity)
      have hi0 : i < 0 := by omega
      simp [vacuum, hi0]
    _ = (h : ℤ) := by simp

/-- Vacuum residual vanishes for the actual rounded configuration. -/
theorem arcsineRounded_vacuumResidual {n : ℕ} (hn : 1 ≤ n) (h : ℕ) (a : ℤ) :
    arcsineWindowMean (arcsineScale n) h a = 0 ∨
      arcsineWindowMean (arcsineScale n) h a = (h : ℝ) →
        roundingResidual (integerWindowCount (arcsineRoundedEta n) a h)
          (arcsineWindowMean (arcsineScale n) h a) = 0 := by
  intro hv
  by_cases hh0 : h = 0
  · subst h
    simp [arcsineWindowMean, integerWindowCount, roundingResidual]
  have hh : 0 < h := Nat.pos_of_ne_zero hh0
  rcases hv with hz | hf
  · rw [arcsineRoundedWindowCount_eq_zero_of_mean_zero hn hh hz, hz]
    simp [roundingResidual]
  · rw [arcsineRoundedWindowCount_eq_of_mean_eq_length hn hh hf, hf]
    simp [roundingResidual]

/-- The padded arcsine radius is linear in the scale, with constant four. -/
theorem arcsineEnergyRadius_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (arcsineEnergyRadius n : ℝ) ≤ 4 * arcsineScale n := by
  have ht : 1 ≤ arcsineScale n := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa [arcsineScale] using H
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * arcsineScale n by positivity)
  change (arcsineRoundingRadius (arcsineScale n) : ℝ) ≤ 4 * arcsineScale n
  unfold arcsineRoundingRadius roundingBoxRadius
  rw [abs_of_nonneg (show 0 ≤ 2 * arcsineScale n by positivity)]
  push_cast
  nlinarith

/-- **Full quarter-root energy estimate for the actual threshold-rounded
configuration.**  This instantiates the accepted full-lag theorem; it is not
another generic configuration estimate. -/
theorem abs_arcsineRounded_totalIntervalEnergy_sub_fullProfile_le_quarter
    {n : ℕ} (hn : 1 ≤ n) :
    |totalIntervalEnergy (arcsineEnergyRadius n) (arcsineRoundedPerturbation n) -
      arcsineScale n * sturmianWeightedProfileEnergy| ≤
        56 * Real.sqrt (arcsineScale n) := by
  have ht : 1 ≤ arcsineScale n := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa [arcsineScale] using H
  have H := abs_arcsine_full_roundedEnergy_sub_fullProfile_le_quarter
    ht (C := 4) (by norm_num) (arcsineEnergyRadius_le_four_mul hn)
    (arcsineRoundedPerturbation n)
    (fun i hi => arcsineRoundedPerturbation_eq_zero_of_notMem hn hi)
    (sum_arcsineRoundedPerturbation hn)
    (fun h a => integerWindowCount (arcsineRoundedEta n) a h)
    (arcsineRoundedWindowCount_sub_mean hn)
    (abs_arcsineRoundedWindowCount_sub_mean_le_one hn)
    (arcsineRounded_vacuumResidual hn)
    (abs_cumulativeDiscrepancy_arcsineRounded_le_one hn)
  convert H using 1 <;> norm_num

end LargestTypicalDegrees
