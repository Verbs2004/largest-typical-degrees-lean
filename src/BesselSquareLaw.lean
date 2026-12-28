/-
The integer probability law with masses `J_r(2t)^2`.

Normalization comes from the zero-lag bilateral Gram identity.  The Fourier
expectation is the characteristic identity proved by direct termwise
integration, and the tail is expressed as the paper's mean-profile series.
-/
import BesselSecondMoment

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees

/-- Squared Bessel coefficients are summable and normalized. -/
lemma summable_besselJZ_sq (x : ℝ) : Summable (fun r : ℤ => besselJZ r x ^ 2) := by
  simpa only [pow_two, add_zero] using summable_besselGramTerm 0 x

lemma tsum_besselJZ_sq (x : ℝ) : (∑' r : ℤ, besselJZ r x ^ 2) = 1 := by
  have h := besselGram_zero x
  simpa only [besselGram, pow_two, add_zero] using h

/-- The actual integer PMF with mass `J_r(2t)^2` at `r`. -/
noncomputable def besselSquarePMF (t : ℝ) : PMF ℤ := by
  refine ⟨fun r => ENNReal.ofReal (besselJZ r (2 * t) ^ 2), ?_⟩
  have hs := summable_besselJZ_sq (2 * t)
  have heq : (∑' r : ℤ, ENNReal.ofReal (besselJZ r (2 * t) ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => sq_nonneg (besselJZ r (2 * t))) hs,
      tsum_besselJZ_sq, ENNReal.ofReal_one]
  have h := (ENNReal.summable : Summable
    (fun r : ℤ => ENNReal.ofReal (besselJZ r (2 * t) ^ 2))).hasSum
  rw [heq] at h
  exact h

@[simp] lemma besselSquarePMF_apply_toReal (t : ℝ) (r : ℤ) :
    (besselSquarePMF t r).toReal = besselJZ r (2 * t) ^ 2 := by
  change (ENNReal.ofReal (besselJZ r (2 * t) ^ 2)).toReal = _
  exact ENNReal.toReal_ofReal (sq_nonneg _)

/-- Fourier characters are integrable against the squared-Bessel PMF. -/
lemma integrable_exp_int_mul_besselSquarePMF (t u : ℝ) :
    Integrable (fun r : ℤ => Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I))
      (besselSquarePMF t).toMeasure := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with r
  exact (norm_exp_int_mul_ofReal_mul_I r u).le

/-- **Characteristic function as a genuine PMF expectation.** -/
theorem integral_exp_int_mul_besselSquarePMF (t u : ℝ) :
    (∫ r : ℤ, Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)
      ∂(besselSquarePMF t).toMeasure) =
      (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ) := by
  rw [PMF.integral_eq_tsum _ _ (integrable_exp_int_mul_besselSquarePMF t u)]
  simp only [besselSquarePMF_apply_toReal, Complex.real_smul]
  simpa only [Complex.ofReal_pow] using tsum_besselJZ_sq_mul_exp t u

/-- The paper's Poissonized mean profile, written as a tail series. -/
noncomputable def besselMeanProfile (t : ℝ) (i : ℤ) : ℝ :=
  ∑' r : ℤ, if i < r then besselJZ r (2 * t) ^ 2 else 0

/-- The tail of the actual PMF is exactly the mean-profile series. -/
theorem measureReal_tail_besselSquarePMF (t : ℝ) (i : ℤ) :
    (besselSquarePMF t).toMeasure.real {r : ℤ | i < r} = besselMeanProfile t i := by
  have hInt : Integrable ((Set.Ioi i).indicator (fun _ : ℤ => (1 : ℝ)))
      (besselSquarePMF t).toMeasure := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    filter_upwards [] with r
    by_cases hr : r ∈ Set.Ioi i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr]
  change (besselSquarePMF t).toMeasure.real (Set.Ioi i) = _
  rw [← MeasureTheory.integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi i))]
  change (∫ r : ℤ, (Set.Ioi i).indicator (fun _ : ℤ => (1 : ℝ)) r
    ∂(besselSquarePMF t).toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ hInt]
  apply tsum_congr
  intro r
  by_cases hr : i < r <;>
    simp [besselSquarePMF_apply_toReal, Set.indicator_of_mem, Set.indicator_of_notMem, hr]

/-- Exact second moment in PMF-series form. -/
theorem tsum_secondMoment_besselSquarePMF (t : ℝ) :
    (∑' r : ℤ, (r : ℝ) ^ 2 * (besselSquarePMF t r).toReal) = 2 * t ^ 2 := by
  simp_rw [besselSquarePMF_apply_toReal]
  exact tsum_intCast_sq_mul_besselJZ_two_mul_sq t

/-- Zero mean in PMF-series form. -/
theorem tsum_mean_besselSquarePMF (t : ℝ) :
    (∑' r : ℤ, (r : ℝ) * (besselSquarePMF t r).toReal) = 0 := by
  simp_rw [besselSquarePMF_apply_toReal]
  exact tsum_intCast_mul_besselJZ_sq (2 * t)

end LargestTypicalDegrees
