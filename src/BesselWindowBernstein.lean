/-
Variance-sensitive Bernstein bounds for actual Bessel window counts.
-/
import BernoulliVarianceBernstein

noncomputable section

open scoped BigOperators Matrix MatrixOrder ENNReal NNReal ComplexConjugate Classical
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Concentration.Phase6

/-- Eigenvalue parameters of the actual Bessel window contraction. -/
noncomputable def besselBernoulliParameters (I : Finset ℤ) (t : ℝ) :
    I → Set.Icc (0 : ℝ) 1 :=
  fun k =>
    ⟨(besselWindowKernel_posSemidef I (2 * t)).isHermitian.eigenvalues k,
      (besselWindowKernel_posSemidef I (2 * t)).eigenvalues_nonneg k,
      eigenvalues_le_one_of_one_sub_posSemidef
        (besselWindowKernel_posSemidef I (2 * t))
        (one_sub_besselWindowKernel_posSemidef I (2 * t)) k⟩

/-- The spectral Bernoulli count law is exactly the actual Bessel window count
law, by the accepted rank decomposition. -/
theorem independentBernoulliCountPMF_besselWindow (I : Finset ℤ) (t : ℝ) :
    independentBernoulliCountPMF (besselBernoulliParameters I t) =
      totalCountPMF (besselWindowPMF I (2 * t)) := by
  unfold independentBernoulliCountPMF independentBernoulliConfigurationPMF
  rw [totalCountPMF_besselWindow_rankDecomposition]
  rfl

/-- **Bessel-window Bernstein bound with its exact spectral variance.** -/
theorem measureReal_abs_totalCountPMF_besselWindow_le_two_mul_variance_bernstein
    (I : Finset ℤ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF I (2 * t))).toMeasure.real
      {n | ε ≤ |(n : ℝ) - (besselWindowKernel I (2 * t)).trace|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (2 * besselWindowSpectralVariance I t + ε))) := by
  have H := measureReal_abs_independentBernoulliCount_sub_le_exp_bernstein
    (besselBernoulliParameters I t) hε
  rw [independentBernoulliCountPMF_besselWindow] at H
  have htrace : (∑ i, (besselBernoulliParameters I t i : ℝ)) =
      (besselWindowKernel I (2 * t)).trace := by
    exact (besselWindowKernel_posSemidef I (2 * t)).isHermitian.trace_eq_sum_eigenvalues.symm
  rw [← htrace]
  simpa only [besselWindowSpectralVariance, besselBernoulliParameters] using H

/-- The same Bernstein bound with the accepted logarithmic crossing majorant. -/
theorem measureReal_abs_totalCountPMF_besselWindow_le_two_mul_log_bernstein
    {t : ℝ} (ht : 27 ≤ t) (a : ℤ) (h : ℕ) (hh : 1 ≤ h) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF (Finset.Ico a (a + (h : ℤ))) (2 * t))).toMeasure.real
      {n | ε ≤ |(n : ℝ) -
        (besselWindowKernel (Finset.Ico a (a + (h : ℤ))) (2 * t)).trace|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) + ε))) := by
  have H := measureReal_abs_totalCountPMF_besselWindow_le_two_mul_variance_bernstein
    (Finset.Ico a (a + (h : ℤ))) t hε
  have hV : 0 ≤ besselWindowSpectralVariance (Finset.Ico a (a + (h : ℤ))) t := by
    unfold besselWindowSpectralVariance
    apply Finset.sum_nonneg
    intro k _hk
    exact mul_nonneg
      ((besselWindowKernel_posSemidef _ _).eigenvalues_nonneg k)
      (sub_nonneg.mpr (eigenvalues_le_one_of_one_sub_posSemidef
        (besselWindowKernel_posSemidef _ _)
        (one_sub_besselWindowKernel_posSemidef _ _) k))
  have hVW := besselWindowSpectralVariance_le_log ht a h hh
  simpa only [mul_assoc] using H.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (bernstein_exponent_mono hε hV hVW)) (by norm_num))

end LargestTypicalDegrees.Concentration
