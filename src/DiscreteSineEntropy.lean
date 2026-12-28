/-
The complete exact discrete-sine part of Lemma 5.1: the finite integrated
variance and its hook-coefficient-weighted entropy sum.
-/
import SineInterval
import SineEntropySeries

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- `B_0 = 8 log(π) / π²`. -/
noncomputable def sineB0 : ℝ := 8 / Real.pi ^ 2 * Real.log Real.pi

/-- The entropy constant in the form used in the paper, with the `k = 0` term
included harmlessly in the `tsum` (it vanishes). -/
noncomputable def sineEntropyConstant : ℝ :=
  8 / Real.pi ^ 2 * (Real.log (2 * Real.pi) + ∑' k, entropyLogTerm k)

/-- Scalar form of the exact sine interval evaluation. -/
theorem integratedSineVariance_eq_scale (h : ℕ) :
    integratedSineVariance h = (8 / Real.pi ^ 2) * oddHarmonic h := by
  simpa only [oddHarmonic] using! integratedSineVariance_eval h

/-- Weighting the integrated interval variances by the hook coefficients gives
exactly `log 2` plus the logarithmic entropy series, up to the common scale. -/
theorem tsum_energyCoeff_integratedSineVariance :
    (∑' h, sineEnergyCoeff h * integratedSineVariance h) =
      (8 / Real.pi ^ 2) *
        (Real.log 2 + ∑' k, entropyLogTerm k) := by
  calc
    (∑' h, sineEnergyCoeff h * integratedSineVariance h) =
        ∑' h, (8 / Real.pi ^ 2) * (sineEnergyCoeff h * oddHarmonic h) := by
      apply tsum_congr
      intro h
      rw [integratedSineVariance_eq_scale]
      ring
    _ = (8 / Real.pi ^ 2) * ∑' h, sineEnergyCoeff h * oddHarmonic h :=
      tsum_mul_left
    _ = _ := by rw [tsum_energyCoeff_mul_oddHarmonic]

/-- **Full discrete sine entropy identity** (the second assertion in the
paper's discrete sine lemma). -/
theorem sineB0_add_weighted_variance_eq_entropy :
    sineB0 + (∑' h, sineEnergyCoeff h * integratedSineVariance h) =
      sineEntropyConstant := by
  rw [sineB0, tsum_energyCoeff_integratedSineVariance, sineEntropyConstant,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring

end LargestTypicalDegrees
