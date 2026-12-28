/- The paper's first-variation estimate for the actual smoothed arcsine profile. -/
import LawFirstVariation

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The arcsine mixture expectation of integer log-distance is the rounded
angle potential used in the analytic estimate. -/
theorem expect_arcsineRoundedLaw_logDist (t : ℝ) (i : ℤ) :
    RandomizedRounding.expect (arcsineRoundedLaw t)
        (fun z => Real.log |(i : ℝ) - (z : ℝ)|) =
      LargestTypicalDegrees.angleAverage (roundedPotentialTerm t i) := by
  rw [expect_arcsineRoundedLaw]
  simp_rw [expect_roundLaw]
  rfl

theorem truncPotential_sub_arcsineRoundedLaw (t : ℝ) (L : ℕ) (i : ℤ)
    (hL : |(i : ℝ)| + ((arcsineRoundedLaw t).radius : ℝ) ≤ (L : ℝ)) :
    truncPotential t L (profile (arcsineRoundedLaw t)) i -
        truncPotential t L (profile (arcsineRoundedLaw t)) (i - 1) =
      Real.log t - LargestTypicalDegrees.angleAverage (roundedPotentialTerm t i) := by
  rw [truncPotential_sub_profile (arcsineRoundedLaw t) t L i hL,
    expect_arcsineRoundedLaw_logDist]

theorem truncPotential_sub_smoothedArcsine {t : ℝ} (ht : 0 < t) (L : ℕ) (i : ℤ)
    (hL : |(i : ℝ)| + ((arcsineRoundedLaw t).radius : ℝ) ≤ (L : ℝ)) :
    truncPotential t L (smoothedArcsine t) i -
        truncPotential t L (smoothedArcsine t) (i - 1) =
      Real.log t - LargestTypicalDegrees.angleAverage (roundedPotentialTerm t i) := by
  have hp : profile (arcsineRoundedLaw t) = smoothedArcsine t :=
    funext (profile_arcsineRoundedLaw ht)
  rw [← hp]
  exact truncPotential_sub_arcsineRoundedLaw t L i hL

/-- Exact sign convention for the paper's `ε_i`: the potential difference plus
`γ_i` is the negative of the averaged rounding error. -/
theorem truncPotential_sub_smoothedArcsine_add_correction {t : ℝ} (ht : 0 < t)
    (L : ℕ) (i : ℤ)
    (hL : |(i : ℝ)| + ((arcsineRoundedLaw t).radius : ℝ) ≤ (L : ℝ)) :
    (truncPotential t L (smoothedArcsine t) i -
        truncPotential t L (smoothedArcsine t) (i - 1)) +
        arcsinePotentialCorrection t (i : ℝ) =
      -LargestTypicalDegrees.angleAverage (fullRoundingError t i) := by
  rw [truncPotential_sub_smoothedArcsine ht L i hL,
    angleAverage_fullRoundingError_eq ht i]
  ring

/-- The complete `O(1)` first-variation estimate for the actual smoothed
arcsine profile.  A possibly site-dependent truncation is allowed, provided
it covers the site and the common arcsine-law support. -/
theorem sum_abs_truncPotential_sub_smoothedArcsine_add_correction_le_uniform
    {t : ℝ} (ht : 1 ≤ t) (S : Finset ℤ) (L : ℤ → ℕ)
    (hL : ∀ i ∈ S, |(i : ℝ)| + ((arcsineRoundedLaw t).radius : ℝ) ≤ (L i : ℝ)) :
    (∑ i ∈ S, |(truncPotential t (L i) (smoothedArcsine t) i -
        truncPotential t (L i) (smoothedArcsine t) (i - 1)) +
        arcsinePotentialCorrection t (i : ℝ)|) ≤ uniformFirstVariationBound := by
  have ht0 : 0 < t := by linarith
  calc
    _ = ∑ i ∈ S, |LargestTypicalDegrees.angleAverage (fullRoundingError t i)| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [truncPotential_sub_smoothedArcsine_add_correction ht0 (L i) i (hL i hi), abs_neg]
    _ ≤ uniformFirstVariationBound := sum_abs_angleAverage_fullRoundingError_le_uniform ht S

end LargestTypicalDegrees
