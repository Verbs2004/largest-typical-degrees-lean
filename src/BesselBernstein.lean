/-
Explicit Bernstein capstones for the actual finite-window BOO Bessel law.
-/
import BesselTotalCount
import TotalCountBernstein

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees Concentration

/-- Actual BOO finite-window upper Bernstein bound. -/
theorem measureReal_totalCountPMF_besselWindow_ge_le_bernstein
    (I : Finset ℤ) (x : ℝ) [MeasurableSpace (Finset I)]
    [MeasurableSingletonClass (Finset I)]
    (hμ : 0 < (besselWindowKernel I x).trace) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF I x)).toMeasure.real
      {n | ε ≤ (n : ℝ) - (besselWindowKernel I x).trace} ≤
      Real.exp (-ε ^ 2 / (8 * ((besselWindowKernel I x).trace + ε))) := by
  rw [← totalCountMean_besselWindow_eq_trace I x] at hμ ⊢
  exact measureReal_totalCountPMF_ge_le_bernstein
    (strongRayleighRealPolynomial_besselWindow I x) hμ hε

/-- Actual BOO finite-window lower Bernstein bound. -/
theorem measureReal_totalCountPMF_besselWindow_le_bernstein
    (I : Finset ℤ) (x : ℝ) [MeasurableSpace (Finset I)]
    [MeasurableSingletonClass (Finset I)]
    (hμ : 0 < (besselWindowKernel I x).trace) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF I x)).toMeasure.real
      {n | (n : ℝ) - (besselWindowKernel I x).trace ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (8 * ((besselWindowKernel I x).trace + ε))) := by
  rw [← totalCountMean_besselWindow_eq_trace I x] at hμ ⊢
  exact measureReal_totalCountPMF_le_bernstein
    (strongRayleighRealPolynomial_besselWindow I x) hμ hε

/-- Actual BOO finite-window two-sided Bernstein bound. -/
theorem measureReal_abs_totalCountPMF_besselWindow_le_two_mul_bernstein
    (I : Finset ℤ) (x : ℝ) [MeasurableSpace (Finset I)]
    [MeasurableSingletonClass (Finset I)]
    (hμ : 0 < (besselWindowKernel I x).trace) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF I x)).toMeasure.real
      {n | ε ≤ |(n : ℝ) - (besselWindowKernel I x).trace|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * ((besselWindowKernel I x).trace + ε))) := by
  rw [← totalCountMean_besselWindow_eq_trace I x] at hμ ⊢
  exact measureReal_abs_totalCountPMF_le_two_mul_bernstein
    (strongRayleighRealPolynomial_besselWindow I x) hμ hε

end LargestTypicalDegrees.Concentration.Phase6
