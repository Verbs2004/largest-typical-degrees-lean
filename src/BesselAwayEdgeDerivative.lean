/-
Unified away-from-edge derivative estimate for either sign of `i - 2*t`.
-/
import BesselBelowEdgeDerivative
import BesselAboveEdgeDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma aboveEdgeDerivativeConst_le_belowEdgeDerivativeConst :
    aboveEdgeDerivativeConst ≤ belowEdgeDerivativeConst := by
  dsimp [aboveEdgeDerivativeConst, belowEdgeDerivativeConst]
  have hs : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  linarith [Real.pi_pos]

/-- Away-from-edge derivative estimate with `d = |i-2t|`.  The edge regime
and distances larger than `(pi/8)^2*t` are deliberately not hypothesized away
implicitly: both restrictions appear explicitly in the statement. -/
theorem norm_besselPrimeZ_two_mul_le_away_edge_of_dist (i : ℤ) {t d : ℝ}
    (ht : 1 ≤ t) (hi : |(i : ℝ) - 2 * t| = d) (hd : 0 < d)
    (hdπ : d / t ≤ (Real.pi / 8) ^ 2) (hdaway : t ^ (1 / 3 : ℝ) < d) :
    ‖besselPrimeZ i (2 * t)‖ ≤ belowEdgeDerivativeConst / Real.pi *
      (Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hscale : 0 ≤ Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t := by positivity
  have hC : aboveEdgeDerivativeConst / Real.pi ≤ belowEdgeDerivativeConst / Real.pi :=
    div_le_div_of_nonneg_right aboveEdgeDerivativeConst_le_belowEdgeDerivativeConst Real.pi_pos.le
  rcases le_total (i : ℝ) (2 * t) with hile | hile
  · have hi' : (i : ℝ) = 2 * t - d := by
      rw [abs_of_nonpos (sub_nonpos.mpr hile)] at hi
      linarith
    exact norm_besselPrimeZ_two_mul_le_below_edge_of_dist i ht hi' hd hdπ hdaway
  · have hi' : (i : ℝ) = 2 * t + d := by
      rw [abs_of_nonneg (sub_nonneg.mpr hile)] at hi
      linarith
    exact (norm_besselPrimeZ_two_mul_le_above_edge_of_dist i ht hi' hd hdπ hdaway).trans
      (mul_le_mul_of_nonneg_right hC hscale)

end LargestTypicalDegrees
