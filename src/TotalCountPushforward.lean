/-
Measure-preserving transport from finite configurations to the cardinality PMF.
-/
import ProjectionTotalCount

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Cardinality is measure preserving from a configuration PMF to its explicit
pushforward PMF. -/
lemma measurePreserving_totalCount (p : PMF (Finset ι)) :
    MeasurePreserving (fun s : Finset ι => s.card) p.toMeasure (totalCountPMF p).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  exact PMF.toMeasure_map (fun s : Finset ι => s.card) p (measurable_of_finite _)

lemma measurable_natCast_real : Measurable (fun n : ℕ => (n : ℝ)) :=
  measurable_of_countable _

/-- Point masses of the pushforward PMF are exactly the coefficients of the
probability generating polynomial. -/
@[simp] lemma totalCountPMF_toReal_apply (p : PMF (Finset ι)) (n : ℕ) :
    (totalCountPMF p n).toReal = (totalCountPolynomial p).coeff n := by
  classical
  rw [totalCountPMF, PMF.map_apply, tsum_fintype, coeff_totalCountPolynomial,
    ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s hs
    by_cases hns : n = s.card <;> simp [hns, configurationWeight]
  · intro s hs
    by_cases hns : n = s.card <;> simp [hns, p.apply_ne_top]

/-- Expectation under the pushforward PMF is the same total-count mean. -/
@[simp] lemma integral_totalCountPMF (p : PMF (Finset ι)) :
    (∫ n, (n : ℝ) ∂(totalCountPMF p).toMeasure) = totalCountMean p := by
  unfold totalCountPMF
  rw [← PMF.toMeasure_map (fun s : Finset ι => s.card) p (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    measurable_natCast_real.aestronglyMeasurable]
  exact integral_totalCount p

/-- MGF under the pushforward PMF is evaluation of the same generating
polynomial. -/
@[simp] lemma mgf_totalCountPMF (p : PMF (Finset ι)) (u : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (totalCountPMF p).toMeasure u =
      (totalCountPolynomial p).eval (Real.exp u) := by
  unfold mgf totalCountPMF
  rw [← PMF.toMeasure_map (fun s : Finset ι => s.card) p (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_natCast_real.const_mul u |>.exp |>.aestronglyMeasurable)]
  exact mgf_totalCount p u

/-- Upper Chernoff bound stated directly for the total-count PMF on `ℕ`. -/
theorem measureReal_totalCountPMF_ge_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (totalCountPMF p).toMeasure.real {n | ε ≤ (n : ℝ) - totalCountMean p} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) := by
  have hmeas : MeasurableSet {n : ℕ | ε ≤ (n : ℝ) - totalCountMean p} :=
    measurableSet_le measurable_const (measurable_natCast_real.sub measurable_const)
  rw [← (measurePreserving_totalCount p).measureReal_preimage hmeas.nullMeasurableSet]
  exact measureReal_centered_totalCount_ge_le_exp hSR hu ε

/-- Lower Chernoff bound stated directly for the total-count PMF on `ℕ`. -/
theorem measureReal_totalCountPMF_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (totalCountPMF p).toMeasure.real {n | (n : ℝ) - totalCountMean p ≤ -ε} ≤
      Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := by
  have hmeas : MeasurableSet {n : ℕ | (n : ℝ) - totalCountMean p ≤ -ε} :=
    measurableSet_le (measurable_natCast_real.sub measurable_const) measurable_const
  rw [← (measurePreserving_totalCount p).measureReal_preimage hmeas.nullMeasurableSet]
  exact measureReal_centered_totalCount_le_exp hSR hu ε

/-- Two-sided Chernoff bound stated directly for the total-count PMF on `ℕ`. -/
theorem measureReal_abs_totalCountPMF_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {n | ε ≤ |(n : ℝ) - totalCountMean p|} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) +
        Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := by
  have hmeas : MeasurableSet {n : ℕ | ε ≤ |(n : ℝ) - totalCountMean p|} :=
    measurableSet_le measurable_const (measurable_natCast_real.sub measurable_const).abs
  rw [← (measurePreserving_totalCount p).measureReal_preimage hmeas.nullMeasurableSet]
  exact measureReal_abs_centered_totalCount_le_exp hSR hu hε

end LargestTypicalDegrees.Concentration.Phase6
