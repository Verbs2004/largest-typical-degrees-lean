/-
Probability-level Chernoff bounds for the total count of a strong-Rayleigh
finite configuration law.

The law on configurations is arbitrary apart from stability of its actual
configuration polynomial. Canonical determinantal contraction instances are
provided below; no covering property is assumed anywhere in this file.
-/
import TotalCount

open scoped BigOperators Matrix ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Cardinality is measurable on the finite configuration space. -/
lemma measurable_totalCount : Measurable (fun s : Finset ι => (s.card : ℝ)) :=
  measurable_of_finite _

@[simp] lemma integral_totalCount (p : PMF (Finset ι)) :
    (∫ s, (s.card : ℝ) ∂p.toMeasure) = totalCountMean p := by
  rw [PMF.integral_eq_sum]
  simp [totalCountMean, configurationWeight, smul_eq_mul]

/-- The ordinary MGF of cardinality is evaluation of its probability
generating polynomial. -/
@[simp] lemma mgf_totalCount (p : PMF (Finset ι)) (u : ℝ) :
    mgf (fun s : Finset ι => (s.card : ℝ)) p.toMeasure u =
      (totalCountPolynomial p).eval (Real.exp u) := by
  rw [mgf, PMF.integral_eq_sum, eval_totalCountPolynomial]
  unfold configurationGenerating configurationWeight
  apply Finset.sum_congr rfl
  intro s hs
  simp only [smul_eq_mul]
  congr 1
  rw [mul_comm u, Real.exp_nat_mul]
  simp

/-- MGF of the cardinality centered by its actual expectation. -/
lemma mgf_centered_totalCount (p : PMF (Finset ι)) (u : ℝ) :
    mgf (fun s : Finset ι => (s.card : ℝ) - totalCountMean p) p.toMeasure u =
      (totalCountPolynomial p).eval (Real.exp u) *
        Real.exp (-u * totalCountMean p) := by
  have hfun : (fun s : Finset ι => (s.card : ℝ) - totalCountMean p) =
      (fun s : Finset ι => (s.card : ℝ) + (-totalCountMean p)) := by
    funext s
    ring
  rw [hfun, mgf_add_const, mgf_totalCount]
  congr 2
  ring

/-- Centered Poissonian MGF majorant at the probability level. -/
theorem mgf_centered_totalCount_le {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) (u : ℝ) :
    mgf (fun s : Finset ι => (s.card : ℝ) - totalCountMean p) p.toMeasure u ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u)) := by
  rw [mgf_centered_totalCount, ← poissonMean_totalCount_eq_mean hSR]
  exact eval_exp_mul_exp_neg_mul_poissonMean_totalCount hSR u

/-- Upper Chernoff bound, with the optimizing exponential parameter left
explicit. -/
theorem measureReal_centered_totalCount_ge_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    p.toMeasure.real {s | ε ≤ (s.card : ℝ) - totalCountMean p} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) := by
  have htail := measure_ge_le_exp_mul_mgf
    (X := fun s : Finset ι => (s.card : ℝ) - totalCountMean p)
    (μ := p.toMeasure) ε hu Integrable.of_finite
  have hmgf := mgf_centered_totalCount_le hSR u
  calc
    p.toMeasure.real {s | ε ≤ (s.card : ℝ) - totalCountMean p} ≤
        Real.exp (-u * ε) *
          mgf (fun s : Finset ι => (s.card : ℝ) - totalCountMean p) p.toMeasure u := htail
    _ ≤ Real.exp (-u * ε) *
        Real.exp (totalCountMean p * (Real.exp u - 1 - u)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Lower Chernoff bound, with reflected nonnegative exponential parameter. -/
theorem measureReal_centered_totalCount_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    p.toMeasure.real {s | (s.card : ℝ) - totalCountMean p ≤ -ε} ≤
      Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := by
  have htail := measure_le_le_exp_mul_mgf
    (X := fun s : Finset ι => (s.card : ℝ) - totalCountMean p)
    (μ := p.toMeasure) (-ε) (neg_nonpos.mpr hu) Integrable.of_finite
  have hmgf := mgf_centered_totalCount_le hSR (-u)
  calc
    p.toMeasure.real {s | (s.card : ℝ) - totalCountMean p ≤ -ε} ≤
        Real.exp (-(-u) * (-ε)) *
          mgf (fun s : Finset ι => (s.card : ℝ) - totalCountMean p) p.toMeasure (-u) := htail
    _ ≤ Real.exp (-(-u) * (-ε)) *
        Real.exp (totalCountMean p * (Real.exp (-u) - 1 - (-u))) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Two-sided Chernoff bound for the centered total count. -/
theorem measureReal_abs_centered_totalCount_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 ≤ ε) :
    p.toMeasure.real {s | ε ≤ |(s.card : ℝ) - totalCountMean p|} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) +
        Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := by
  have hset : {s : Finset ι | ε ≤ |(s.card : ℝ) - totalCountMean p|} =
      {s | ε ≤ (s.card : ℝ) - totalCountMean p} ∪
        {s | (s.card : ℝ) - totalCountMean p ≤ -ε} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_union]
    by_cases hs : 0 ≤ (s.card : ℝ) - totalCountMean p
    · rw [abs_of_nonneg hs]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | h)
        · exact h
        · linarith
    · have hs' : (s.card : ℝ) - totalCountMean p ≤ 0 := le_of_not_ge hs
      rw [abs_of_nonpos hs']
      constructor
      · intro h
        exact Or.inr (by linarith)
      · rintro (h | h)
        · linarith
        · linarith
  rw [hset]
  exact (measureReal_union_le _ _).trans
    (add_le_add (measureReal_centered_totalCount_ge_le_exp hSR hu ε)
      (measureReal_centered_totalCount_le_exp hSR hu ε))

/-- Canonical determinantal contraction instance of the upper Chernoff bound. -/
theorem measureReal_centered_totalCount_ge_le_exp_contraction
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    p.toMeasure.real {s | ε ≤ (s.card : ℝ) - totalCountMean p} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) :=
  measureReal_centered_totalCount_ge_le_exp
    (strongRayleighRealPolynomial_configuration_of_contraction hgen hK hK1) hu ε

/-- Canonical determinantal contraction instance of the two-sided bound. -/
theorem measureReal_abs_centered_totalCount_le_exp_contraction
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 ≤ ε) :
    p.toMeasure.real {s | ε ≤ |(s.card : ℝ) - totalCountMean p|} ≤
      Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) +
        Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) :=
  measureReal_abs_centered_totalCount_le_exp
    (strongRayleighRealPolynomial_configuration_of_contraction hgen hK hK1) hu hε

end LargestTypicalDegrees.Concentration.Phase6
