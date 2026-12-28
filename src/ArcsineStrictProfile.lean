import ReferencePosition

/-!
# Strict bulk values of the smoothed arcsine profile

The accepted API gives the vacuum tails.  This module proves the complementary
strict inequalities on `[-ceil(2t), ceil(2t))`, including the two endpoints.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The unit cell immediately to the left of the right support ceiling has
strictly positive arcsine mass. -/
theorem smoothedArcsine_pos_at_pred_ceil {t : ℝ} (ht : 0 < t) :
    0 < smoothedArcsine t (⌈2 * t⌉ - 1) := by
  let C : ℤ := ⌈2 * t⌉
  let a : ℝ := ((C - 1 : ℤ) : ℝ)
  have hCpos : 0 < C := by
    dsimp [C]
    exact Int.ceil_pos.2 (by positivity)
  have hCa : a < 2 * t := by
    have H := Int.ceil_lt_add_one (2 * t)
    dsimp [a, C]
    push_cast
    linarith
  have hC0 : (0 : ℝ) ≤ a := by
    have hC1 : (1 : ℤ) ≤ C := by omega
    have H : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    dsimp [a]
    push_cast
    linarith
  have hfull : 2 * t ≤ a + 1 := by
    have H := Int.le_ceil (2 * t)
    dsimp [a, C]
    push_cast
    linarith
  let f : ℝ → ℝ := fun y => arcsineDensity (y / t)
  have hfcont : Continuous f := continuous_arcsineDensity.comp (continuous_id.div_const t)
  have hfi : IntervalIntegrable f MeasureTheory.volume a (a + 1) :=
    hfcont.intervalIntegrable _ _
  have hsubpos : 0 < ∫ y in a..(2 * t), f y := by
    apply intervalIntegral.integral_pos hCa hfcont.continuousOn
    · intro y hy
      exact arcsineDensity_nonneg _
    · let c := (a + 2 * t) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hct : c < 2 * t := by dsimp [c]; linarith
      have hc0 : 0 < c := by linarith
      have hcIoo : c / t ∈ Set.Ioo (-2) 2 := by
        constructor
        · have : 0 < c / t := div_pos hc0 ht
          linarith
        · exact (div_lt_iff₀ ht).2 (by linarith)
      refine ⟨c, ⟨hac.le, hct.le⟩, ?_⟩
      dsimp [f]
      rw [arcsineDensity_of_mem_Ioo hcIoo]
      apply div_pos _ Real.pi_pos
      apply Real.arccos_pos.mpr
      have := hcIoo.2
      linarith
  have hmono : (∫ y in a..(2 * t), f y) ≤ ∫ y in a..(a + 1), f y := by
    apply intervalIntegral.integral_mono_interval (c := a) (d := a + 1)
      (a := a) (b := 2 * t) le_rfl hCa.le hfull
    · exact Eventually.of_forall (fun y => arcsineDensity_nonneg _)
    · exact hfi
  have H := hsubpos.trans_le hmono
  simpa only [smoothedArcsine, a, C, f] using H

/-- Positive profile throughout the half-open bulk ending at the right
support ceiling. -/
theorem smoothedArcsine_pos_of_lt_ceil {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : i < ⌈2 * t⌉) : 0 < smoothedArcsine t i := by
  have hend := smoothedArcsine_pos_at_pred_ceil ht
  have hi' : i ≤ ⌈2 * t⌉ - 1 := by omega
  exact hend.trans_le (antitone_smoothedArcsine ht hi')

/-- The cell at the negative support ceiling has profile strictly below one. -/
theorem smoothedArcsine_lt_one_at_neg_ceil {t : ℝ} (ht : 0 < t) :
    smoothedArcsine t (-⌈2 * t⌉) < 1 := by
  have H := smoothedArcsine_reflect t (⌈2 * t⌉ - 1)
  have hidx : -1 - (⌈2 * t⌉ - 1) = -⌈2 * t⌉ := by ring
  rw [hidx] at H
  rw [H]
  linarith [smoothedArcsine_pos_at_pred_ceil ht]

/-- Profile strictly below one from the negative support ceiling onwards. -/
theorem smoothedArcsine_lt_one_of_neg_ceil_le {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : -⌈2 * t⌉ ≤ i) : smoothedArcsine t i < 1 := by
  have hend := smoothedArcsine_lt_one_at_neg_ceil ht
  exact (antitone_smoothedArcsine ht hi).trans_lt hend

/-- Exact characterization of the right vacuum tail. -/
theorem smoothedArcsine_eq_zero_iff {t : ℝ} (ht : 0 < t) (i : ℤ) :
    smoothedArcsine t i = 0 ↔ ⌈2 * t⌉ ≤ i := by
  constructor
  · intro h
    by_contra! hi
    linarith [smoothedArcsine_pos_of_lt_ceil ht hi]
  · exact smoothedArcsine_eq_zero_of_ceil_le ht

/-- Exact characterization of the left vacuum tail. -/
theorem smoothedArcsine_eq_one_iff {t : ℝ} (ht : 0 < t) (i : ℤ) :
    smoothedArcsine t i = 1 ↔ i < -⌈2 * t⌉ := by
  constructor
  · intro h
    by_contra! hi
    linarith [smoothedArcsine_lt_one_of_neg_ceil_le ht hi]
  · exact smoothedArcsine_eq_one_of_lt_neg_ceil ht

/-- Strict profile values on the full non-vacuum range. -/
theorem smoothedArcsine_mem_Ioo_of_bulk {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : -⌈2 * t⌉ ≤ i ∧ i < ⌈2 * t⌉) :
    0 < smoothedArcsine t i ∧ smoothedArcsine t i < 1 :=
  ⟨smoothedArcsine_pos_of_lt_ceil ht hi.2,
    smoothedArcsine_lt_one_of_neg_ceil_le ht hi.1⟩

end LargestTypicalDegrees
