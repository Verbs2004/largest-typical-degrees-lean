/-
Transport of the finite nonlinear rank MGF bound to the accepted
Poisson-binomial realization of a strong-Rayleigh total-count law.
-/
import TotalCountBernstein
import PoissonBinomial
import RankMGF

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Integration of any scalar rank function through the cardinality
pushforward.  Finite configuration spaces make all these functions
measurable and integrable, but no integrability hypothesis is needed for the
integral-map identity itself. -/
lemma integral_totalCountPMF_fun (p : PMF (Finset ι)) (F : ℕ → ℝ) :
    (∫ n, F n ∂(totalCountPMF p).toMeasure) =
      ∫ T, F T.card ∂p.toMeasure := by
  unfold totalCountPMF
  rw [← PMF.toMeasure_map (fun s : Finset ι => s.card) p (measurable_of_finite _)]
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable

lemma integrable_exp_rank_totalCountPMF (p : PMF (Finset ι)) (φ : ℕ → ℝ) (t : ℝ) :
    Integrable (fun n => Real.exp (t * φ n)) (totalCountPMF p).toMeasure := by
  have hmeas : AEStronglyMeasurable (fun n => Real.exp (t * φ n))
      (totalCountPMF p).toMeasure := (measurable_of_countable _).aestronglyMeasurable
  have h := (measurePreserving_totalCount p).integrable_comp hmeas
  apply h.mp
  simpa only [Function.comp_def] using
    (Integrable.of_finite (μ := p.toMeasure)
      (f := fun T : Finset ι => Real.exp (t * φ T.card)))

/-- The finite-sum expectation on all subsets is the integral under the
accepted independent-Bernoulli configuration PMF. -/
lemma rankExpectation_univ_eq_integral (q : ι → Set.Icc (0 : ℝ) 1) (φ : ℕ → ℝ) :
    rankExpectation Finset.univ (fun i => (q i : ℝ)) φ =
      ∫ T, φ T.card ∂(independentBernoulliConfigurationPMF q).toMeasure := by
  rw [PMF.integral_eq_sum]
  unfold rankExpectation independentBernoulliConfigurationPMF
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro T hT
  rw [bernoulliSubsetPMF_apply, ENNReal.toReal_ofReal]
  · congr 1
  · exact bernoulliSubsetWeight_nonneg (fun i => (q i).property.1)
      (fun i => (q i).property.2) T

/-- The mean used by the induction is exactly the accepted total-count mean. -/
lemma rankMean_univ_eq_totalCountMean (q : ι → Set.Icc (0 : ℝ) 1) :
    rankMean Finset.univ (fun i => (q i : ℝ)) =
      totalCountMean (independentBernoulliConfigurationPMF q) := by
  rw [← rankExpectation_card]
  unfold rankExpectation totalCountMean configurationWeight
    independentBernoulliConfigurationPMF
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro T hT
  rw [bernoulliSubsetPMF_apply, ENNReal.toReal_ofReal]
  · congr 1
  · exact bernoulliSubsetWeight_nonneg (fun i => (q i).property.1)
      (fun i => (q i).property.2) T

/-- Nonlinear rank MGF bound for an explicit independent-Bernoulli
configuration law, stated for its actual count pushforward. -/
theorem mgf_rank_totalCountPMF_independent_le (q : ι → Set.Icc (0 : ℝ) 1)
    (φ : ℕ → ℝ) (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf φ (totalCountPMF (independentBernoulliConfigurationPMF q)).toMeasure t ≤
      Real.exp (t * (∫ n, φ n ∂
          (totalCountPMF (independentBernoulliConfigurationPMF q)).toMeasure) +
        totalCountMean (independentBernoulliConfigurationPMF q) * poissonExpKernel t) := by
  rw [integral_totalCountPMF_fun]
  have hmgf : mgf φ (totalCountPMF (independentBernoulliConfigurationPMF q)).toMeasure t =
      rankExpectation Finset.univ (fun i => (q i : ℝ)) (fun n => Real.exp (t * φ n)) := by
    unfold mgf
    rw [integral_totalCountPMF_fun, rankExpectation_univ_eq_integral]
  have hmean : (∫ T, φ T.card ∂(independentBernoulliConfigurationPMF q).toMeasure) =
      rankExpectation Finset.univ (fun i => (q i : ℝ)) φ :=
    (rankExpectation_univ_eq_integral q φ).symm
  rw [hmgf, hmean, ← rankMean_univ_eq_totalCountMean]
  exact rankExpectation_exp_le Finset.univ (fun i => (q i : ℝ))
    (fun i => (q i).property.1) (fun i => (q i).property.2) φ hφ ht

/-- **Nonlinear rank MGF bound for every finite strong-Rayleigh law.**  The
conclusion is for the original total-count PMF, transported through the
accepted equality with its root-indexed independent-Bernoulli realization. -/
theorem mgf_rank_totalCountPMF_le {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (φ : ℕ → ℝ) (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf φ (totalCountPMF p).toMeasure t ≤
      Real.exp (t * (∫ n, φ n ∂(totalCountPMF p).toMeasure) +
        totalCountMean p * poissonExpKernel t) := by
  let r := rootBernoulliConfigurationPMF hSR
  let q := rootBernoulliParameters hSR
  have h := mgf_rank_totalCountPMF_independent_le q φ hφ ht
  have hcount : totalCountPMF r = totalCountPMF p := by
    exact rootBernoulliCountPMF_eq_totalCountPMF hSR
  have hmean : totalCountMean r = totalCountMean p := by
    rw [← integral_totalCountPMF, ← integral_totalCountPMF, hcount]
  change mgf φ (totalCountPMF r).toMeasure t ≤
    Real.exp (t * (∫ n, φ n ∂(totalCountPMF r).toMeasure) +
      totalCountMean r * poissonExpKernel t) at h
  rwa [hcount, hmean] at h

/-- Chernoff bound for every adjacent-Lipschitz statistic of a strong-Rayleigh
count, centered at its actual expectation. -/
theorem measureReal_rank_totalCountPMF_ge_le_exp {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (φ : ℕ → ℝ) (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    (totalCountPMF p).toMeasure.real
      {n | ε ≤ φ n - (∫ k, φ k ∂(totalCountPMF p).toMeasure)} ≤
    Real.exp (totalCountMean p * poissonExpKernel t - t * ε) := by
  let μ := (totalCountPMF p).toMeasure
  let m := ∫ n, φ n ∂μ
  have hint : Integrable (fun n => Real.exp (t * φ n)) μ :=
    integrable_exp_rank_totalCountPMF p φ t
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := φ) (ε + m) ht hint
  have hset : {n | ε ≤ φ n - m} = {n | ε + m ≤ φ n} := by
    ext n
    simp [le_sub_iff_add_le]
  rw [hset]
  calc
    μ.real {n | ε + m ≤ φ n} ≤ Real.exp (-t * (ε + m)) * mgf φ μ t := hch
    _ ≤ Real.exp (-t * (ε + m)) *
        Real.exp (t * m + totalCountMean p * poissonExpKernel t) := by
      exact mul_le_mul_of_nonneg_left (mgf_rank_totalCountPMF_le hSR φ hφ ht)
        (Real.exp_pos _).le
    _ = Real.exp (totalCountMean p * poissonExpKernel t - t * ε) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Explicit Bernstein-form concentration of any adjacent-Lipschitz rank
statistic of a strong-Rayleigh count. -/
theorem measureReal_rank_totalCountPMF_ge_le_bernstein {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (φ : ℕ → ℝ) (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1)
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real
      {n | ε ≤ φ n - (∫ k, φ k ∂(totalCountPMF p).toMeasure)} ≤
    Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  let u := ε / (4 * (totalCountMean p + ε))
  have hu : 0 ≤ u := (bernstein_parameter_mem_unitInterval hμ hε).1
  have h := measureReal_rank_totalCountPMF_ge_le_exp hSR φ hφ hu ε
  exact h.trans (Real.exp_le_exp.mpr (bernstein_upper_exponent_le hμ hε))


/-- Two-sided Bernstein concentration for any adjacent-Lipschitz rank
statistic. -/
theorem measureReal_abs_rank_totalCountPMF_le_two_mul_bernstein {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (φ : ℕ → ℝ) (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1)
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real
      {n | ε ≤ |φ n - (∫ k, φ k ∂(totalCountPMF p).toMeasure)|} ≤
    2 * Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  let μ := (totalCountPMF p).toMeasure
  let m := ∫ k, φ k ∂μ
  let E := Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε)))
  have hu : μ.real {n | ε ≤ φ n - m} ≤ E :=
    measureReal_rank_totalCountPMF_ge_le_bernstein hSR φ hφ hμ hε
  have hφneg : ∀ k, |(-φ) (k + 1) - (-φ) k| ≤ 1 := by
    intro k
    simp only [Pi.neg_apply]
    rw [show -φ (k + 1) - -φ k = -(φ (k + 1) - φ k) by ring, abs_neg]
    exact hφ k
  have hn := measureReal_rank_totalCountPMF_ge_le_bernstein hSR (-φ) hφneg hμ hε
  have hIntNeg : (∫ k, (-φ) k ∂μ) = -m := by
    dsimp [m]
    exact integral_neg φ
  have hl : μ.real {n | φ n - m ≤ -ε} ≤ E := by
    have hset : {n | φ n - m ≤ -ε} = {n | ε ≤ (-φ) n - (∫ k, (-φ) k ∂μ)} := by
      ext n
      rw [hIntNeg]
      simp only [Pi.neg_apply, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hn
  have hset : {n | ε ≤ |φ n - m|} =
      {n | ε ≤ φ n - m} ∪ {n | φ n - m ≤ -ε} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rcases le_total 0 (φ n - m) with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · rintro (h' | h')
        · exact h'
        · linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro h'
        exact Or.inr (by linarith)
      · rintro (h' | h') <;> linarith
  rw [hset]
  calc
    μ.real ({n | ε ≤ φ n - m} ∪ {n | φ n - m ≤ -ε}) ≤
        μ.real {n | ε ≤ φ n - m} + μ.real {n | φ n - m ≤ -ε} :=
      measureReal_union_le _ _
    _ ≤ E + E := add_le_add hu hl
    _ = 2 * Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
      dsimp [E]
      ring

end LargestTypicalDegrees.Concentration.Phase7
