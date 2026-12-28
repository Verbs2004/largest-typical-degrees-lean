import GlobalBootstrappedLower

/-!
# The `floor (t^(1/3))` global cutoff

The truncation and pairing errors now have the same `t^(2/3)` scale.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The cutoff used in the global maximal-degree argument. -/
noncomputable def maximalDegreeCutoff (t : ℝ) : ℕ := ⌊t ^ ((1 : ℝ) / 3)⌋₊

/-- The cutoff is positive and has the expected upper and lower rational-power
bounds. -/
theorem maximalDegreeCutoff_bounds {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ maximalDegreeCutoff t ∧
      ((maximalDegreeCutoff t : ℝ) ≤ t ^ ((1 : ℝ) / 3)) ∧
      t ^ ((1 : ℝ) / 3) < (maximalDegreeCutoff t : ℝ) + 1 := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht0.le _
  have hu1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht (by norm_num)
  have hJpos : 0 < maximalDegreeCutoff t := by
    exact Nat.floor_pos.mpr hu1
  exact ⟨hJpos, Nat.floor_le hu0, Nat.lt_floor_add_one _⟩

/-- The complete truncation error is at most `10*t^(2/3)`. -/
theorem arcsineTruncationError_cutoff_le {t : ℝ} (ht : 1 ≤ t) :
    arcsineTruncationError t (maximalDegreeCutoff t) ≤ 10 * t ^ ((2 : ℝ) / 3) := by
  obtain ⟨hJ, hJupper, hJnext⟩ := maximalDegreeCutoff_bounds ht
  let J := maximalDegreeCutoff t
  let u := t ^ ((1 : ℝ) / 3)
  let v := t ^ ((2 : ℝ) / 3)
  have ht0 : 0 < t := by linarith
  have hu0 : 0 ≤ u := Real.rpow_nonneg ht0.le _
  have hu1 : 1 ≤ u := Real.one_le_rpow ht (by norm_num)
  have hv0 : 0 ≤ v := Real.rpow_nonneg ht0.le _
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have huv : u ≤ v := by
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have htuv : t = u * v := by
    dsimp [u, v]
    rw [← Real.rpow_add ht0]
    norm_num
  have hJtwo : u ≤ 2 * (J : ℝ) := by
    change u < (J : ℝ) + 1 at hJnext
    linarith
  have htJ : t / (J : ℝ) ≤ 2 * v := by
    rw [div_le_iff₀ hJpos]
    have hmul := mul_le_mul_of_nonneg_right hJtwo hv0
    calc
      t = u * v := htuv
      _ ≤ (2 * (J : ℝ)) * v := hmul
      _ = 2 * v * (J : ℝ) := by ring
  have hJplus : 4 * ((J : ℝ) + 1) ≤ 8 * u := by
    change (J : ℝ) ≤ u at hJupper
    nlinarith
  unfold arcsineTruncationError
  change 4 * ((J : ℝ) + 1) + t / (J : ℝ) ≤ 10 * v
  nlinarith

/-- **Global information lower bound with the paper's cutoff.** -/
theorem actual_tableauInformation_lower_cutoff
    (μ : YoungDiagram) {N : ℕ} {Cinfo : ℝ} (hCinfo : 0 < Cinfo)
    (hcard : 0 < μ.card) (ht : 1 ≤ arcsineScale μ.card)
    (hN1 : 1 ≤ N) (hJN : maximalDegreeCutoff (arcsineScale μ.card) ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card)
    (hinfo : tableauInformation μ ≤ Cinfo * arcsineScale μ.card)
    (hLt : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.card) :
    2 * maximalDegreeConstant * arcsineScale μ.card -
      10 * arcsineScale μ.card ^ ((2 : ℝ) / 3) -
      actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) *
        arcsineScale μ.card ^ ((2 : ℝ) / 3) -
      (209 + 9 * Real.log (2 * arcsineScale μ.card)) -
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) - Real.log 2 -
      actualHeightConstant Cinfo *
        √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) *
        √(arcsineScale μ.card) ≤ tableauInformation μ := by
  let t := arcsineScale μ.card
  let J := maximalDegreeCutoff t
  have hJ := (maximalDegreeCutoff_bounds ht).1
  have hJupper := (maximalDegreeCutoff_bounds ht).2.1
  have H := actual_tableauInformation_lower_bootstrapped μ hCinfo hcard ht hJ hN1 hJN
    hJupper hrow hcol hN hNc hinfo hLt
  have hA := arcsineTruncationError_cutoff_le ht
  change 2 * maximalDegreeConstant * t - arcsineTruncationError t J -
    actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) * t ^ ((2 : ℝ) / 3) -
    (209 + 9 * Real.log (2 * t)) -
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) - Real.log 2 -
    actualHeightConstant Cinfo *
      √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) * √t ≤
    tableauInformation μ at H
  change 2 * maximalDegreeConstant * t - 10 * t ^ ((2 : ℝ) / 3) -
    actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) * t ^ ((2 : ℝ) / 3) -
    (209 + 9 * Real.log (2 * t)) -
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) - Real.log 2 -
    actualHeightConstant Cinfo *
      √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) * √t ≤
    tableauInformation μ
  change arcsineTruncationError t J ≤ 10 * t ^ ((2 : ℝ) / 3) at hA
  nlinarith

end LargestTypicalDegrees
