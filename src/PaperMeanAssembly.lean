import PlancherelBesselMeanDecomposition
import PaperTypicalKronecker

open scoped BigOperators Topology Nat Real NNReal ENNReal
open Filter MeasureTheory Set

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees LargestTypicalDegrees.PlancherelMaya

/-- Convert the explicit actual-mean estimate into the exact hypothesis used
by the completed energy-tail and typical-Kronecker assembly. -/
theorem exists_paperMeanErrorBound_of_fourier_inputs
    (inputs : ∀ s : ℝ, BesselCorrelationFourierInput s) :
    ∃ meanConst : ℝ, 0 ≤ meanConst ∧
      PaperMeanErrorBound sineEntropyConstant meanConst := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_integral_rankedPaperMayaEnergy_sub_entropy_bound inputs
  refine ⟨9 * C, by positivity, ?_⟩
  intro t ht
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  have ht3 : 3 ≤ (t : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (t : ℝ) := by
    have he : Real.exp 1 ≤ (t : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlog
  have hlog0 : 0 ≤ Real.log (t : ℝ) := by linarith
  apply (hC t ht1).trans
  have hscale : 1 + Real.log (t : ℝ) ≤ 3 * Real.log (t : ℝ) := by linarith
  calc
    C * (1 + Real.log (t : ℝ)) ^ 2 ≤ C * (3 * Real.log (t : ℝ)) ^ 2 := by
      gcongr
    _ = 9 * C * Real.log (t : ℝ) ^ 2 := by ring

end LargestTypicalDegrees.Concentration
