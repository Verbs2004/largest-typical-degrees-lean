/-
Variance-sensitive Bernstein bounds from Bernoulli generating polynomials.
-/
import BesselWindowVariance
import PoissonBinomial

noncomputable section

open scoped BigOperators Matrix MatrixOrder ENNReal NNReal ComplexConjugate Classical
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centered MGF of one Bernoulli variable, at a tilt of absolute value
at most one, is bounded by its variance. -/
lemma bernoulli_centered_mgf_le {q u : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hu : |u| ≤ 1) :
    (1 - q) * Real.exp (-u * q) + q * Real.exp (u * (1 - q)) ≤
      Real.exp (u ^ 2 * (q * (1 - q))) := by
  let p : ℝ≥0 := ⟨q, hq0⟩
  have hp1 : p ≤ 1 := hq1
  have hpq : (p : ℝ) = q := by exact NNReal.coe_mk q hq0
  let μ := (PMF.bernoulli p hp1).toMeasure
  let X : Bool → ℝ := fun b => cond b 1 0
  have hX : AEMeasurable X μ := (measurable_of_finite _).aemeasurable
  have hb : ∀ᵐ b ∂μ, (X b ∈ Set.Icc (0 : ℝ) 1) := by
    exact Filter.Eventually.of_forall (fun b => by
      cases b <;> simp only [X, cond_false, cond_true, Set.mem_Icc,
        zero_le_one, le_refl, and_self])
  have H := mgf_centered_le_exp_variance_mul_sq_of_mem_unitInterval hX hb hu
  have hmean : (∫ b, X b ∂μ) = q := by
    exact PMF.bernoulli_expectation hp1
  have hvar : variance X μ = q * (1 - q) := by
    rw [variance_eq_integral hX, hmean, PMF.integral_eq_sum]
    simp [X, PMF.bernoulli_apply, p, hp1]
    rw [PMF.bernoulli_apply hp1 true, PMF.bernoulli_apply hp1 false]
    rw [cond_true, cond_false]
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal (1 - p), NNReal.coe_sub hp1]
    norm_num [hpq]
    ring
  have hmgf : mgf (fun b => X b - q) μ u =
      (1 - q) * Real.exp (-u * q) + q * Real.exp (u * (1 - q)) := by
    unfold mgf
    rw [PMF.integral_eq_sum]
    simp [X, PMF.bernoulli_apply, p, hp1]
    rw [PMF.bernoulli_apply hp1 true, PMF.bernoulli_apply hp1 false]
    rw [cond_true, cond_false]
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal (1 - p), NNReal.coe_sub hp1]
    norm_num [hpq]
    ring
  rw [hmean, hvar, hmgf] at H
  exact H

/-- The centered MGF of an independent finite Bernoulli count, bounded by
its variance sum directly from its generating polynomial. -/
theorem mgf_independentBernoulliCount_centered_le
    (q : ι → Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : |u| ≤ 1) :
    mgf (fun n : ℕ => (n : ℝ) - ∑ i, (q i : ℝ))
      (independentBernoulliCountPMF q).toMeasure u ≤
      Real.exp (u ^ 2 * ∑ i, (q i : ℝ) * (1 - (q i : ℝ))) := by
  let M : ℝ := ∑ i, (q i : ℝ)
  let V : ℝ := ∑ i, (q i : ℝ) * (1 - (q i : ℝ))
  have hfun : (fun n : ℕ => (n : ℝ) - M) =
      (fun n : ℕ => (n : ℝ) + (-M)) := by
    funext n
    change (n : ℝ) - M = (n : ℝ) + (-M)
    ring
  have hexp : Real.exp (-u * M) = ∏ i, Real.exp (-u * (q i : ℝ)) := by
    dsimp [M]
    rw [Finset.mul_sum, Real.exp_sum]
  unfold independentBernoulliCountPMF
  rw [hfun, mgf_add_const, mgf_totalCountPMF,
    eval_totalCountPolynomial_independentBernoulliConfiguration,
    show u * -M = -u * M by ring, hexp, ← Finset.prod_mul_distrib]
  change (∏ i, (1 - (q i : ℝ) + (q i : ℝ) * Real.exp u) *
    Real.exp (-u * (q i : ℝ))) ≤ Real.exp (u ^ 2 * V)
  calc
    (∏ i, (1 - (q i : ℝ) + (q i : ℝ) * Real.exp u) *
        Real.exp (-u * (q i : ℝ))) ≤
        ∏ i, Real.exp (u ^ 2 * ((q i : ℝ) * (1 - (q i : ℝ)))) := by
      apply Finset.prod_le_prod
      · intro i _hi
        have hq0 : 0 ≤ (q i : ℝ) := (q i).property.1
        have hq1 : (q i : ℝ) ≤ 1 := (q i).property.2
        positivity
      · intro i _hi
        have H := bernoulli_centered_mgf_le (q i).property.1 (q i).property.2 hu
        calc
          (1 - (q i : ℝ) + (q i : ℝ) * Real.exp u) *
              Real.exp (-u * (q i : ℝ)) =
              (1 - (q i : ℝ)) * Real.exp (-u * (q i : ℝ)) +
                (q i : ℝ) * (Real.exp u * Real.exp (-u * (q i : ℝ))) := by ring
          _ = (1 - (q i : ℝ)) * Real.exp (-u * (q i : ℝ)) +
                (q i : ℝ) * Real.exp (u * (1 - (q i : ℝ))) := by
            rw [← Real.exp_add]
            ring
          _ ≤ _ := H
    _ = Real.exp (u ^ 2 * V) := by
      rw [← Real.exp_sum]
      dsimp [V]
      rw [Finset.mul_sum]

/-- Integrability of a centered exponential for a finite independent Bernoulli
count, transferred back to the finite configuration space. -/
lemma integrable_exp_centered_independentBernoulliCount
    (q : ι → Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (fun n : ℕ => Real.exp (t * ((n : ℝ) - ∑ i, (q i : ℝ))))
      (independentBernoulliCountPMF q).toMeasure := by
  let M : ℝ := ∑ i, (q i : ℝ)
  let p := independentBernoulliConfigurationPMF q
  let g : ℕ → ℝ := fun n => Real.exp (t * ((n : ℝ) - M))
  let C : ℝ := Real.exp ((Fintype.card ι : ℝ) + |M|)
  have hcomp : Integrable (g ∘ fun s : Finset ι => s.card) p.toMeasure := by
    apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable C
    apply ae_of_all
    intro s
    have hk : 0 ≤ (s.card : ℝ) := by positivity
    have hz : |(s.card : ℝ) - M| ≤ (s.card : ℝ) + |M| := by
      apply abs_le.mpr
      constructor <;> dsimp [M] <;> linarith [le_abs_self M, neg_le_abs M]
    have hExp : t * ((s.card : ℝ) - M) ≤ (s.card : ℝ) + |M| := by
      calc
        t * ((s.card : ℝ) - M) ≤ |t * ((s.card : ℝ) - M)| := le_abs_self _
        _ = |t| * |(s.card : ℝ) - M| := abs_mul _ _
        _ ≤ 1 * |(s.card : ℝ) - M| :=
          mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        _ ≤ 1 * ((s.card : ℝ) + |M|) :=
          mul_le_mul_of_nonneg_left hz zero_le_one
        _ = (s.card : ℝ) + |M| := by ring
    change ‖g (s.card)‖ ≤ C
    dsimp [g, C]
    rw [abs_of_pos (Real.exp_pos _)]
    have hcard : (s.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ s
    exact Real.exp_le_exp.mpr (hExp.trans (add_le_add_left hcard |M|))
  have hg : AEStronglyMeasurable g (totalCountPMF p).toMeasure := by
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable g (totalCountPMF p).toMeasure
  exact ((measurePreserving_totalCount p).integrable_comp hg).mp hcomp

/-- Chernoff bound at a prescribed tilt, using only the independent Bernoulli
count's generating polynomial. -/
lemma measureReal_independentBernoulliCount_centered_le_exp_of_tilt
    (q : ι → Set.Icc (0 : ℝ) 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : |t| ≤ 1)
    (ε : ℝ) :
    (independentBernoulliCountPMF q).toMeasure.real
      {n | ε ≤ (n : ℝ) - ∑ i, (q i : ℝ)} ≤
      Real.exp (-t * ε + t ^ 2 * ∑ i, (q i : ℝ) * (1 - (q i : ℝ))) := by
  let M : ℝ := ∑ i, (q i : ℝ)
  let V : ℝ := ∑ i, (q i : ℝ) * (1 - (q i : ℝ))
  have hInt := integrable_exp_centered_independentBernoulliCount q ht₁
  have hchern := measure_ge_le_exp_mul_mgf ε ht₀ hInt
  have hmgf := mgf_independentBernoulliCount_centered_le q ht₁
  change (independentBernoulliCountPMF q).toMeasure.real
      {n | ε ≤ (n : ℝ) - M} ≤ Real.exp (-t * ε + t ^ 2 * V)
  calc
    _ ≤ Real.exp (-t * ε) *
        mgf (fun n : ℕ => (n : ℝ) - M)
          (independentBernoulliCountPMF q).toMeasure t := hchern
    _ ≤ Real.exp (-t * ε) * Real.exp (t ^ 2 * V) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * ε + t ^ 2 * V) := by rw [← Real.exp_add]

/-- The corresponding lower-tail Chernoff bound at a nonnegative tilt. -/
lemma measureReal_independentBernoulliCount_centered_le_exp_of_neg_tilt
    (q : ι → Set.Icc (0 : ℝ) 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : |t| ≤ 1)
    (ε : ℝ) :
    (independentBernoulliCountPMF q).toMeasure.real
      {n | (n : ℝ) - ∑ i, (q i : ℝ) ≤ -ε} ≤
      Real.exp (-t * ε + t ^ 2 * ∑ i, (q i : ℝ) * (1 - (q i : ℝ))) := by
  let M : ℝ := ∑ i, (q i : ℝ)
  let V : ℝ := ∑ i, (q i : ℝ) * (1 - (q i : ℝ))
  have hInt := integrable_exp_centered_independentBernoulliCount
    (t := -t) q (by simpa [abs_neg] using ht₁)
  have hchern := measure_le_le_exp_mul_mgf (-ε) (neg_nonpos.mpr ht₀) hInt
  have hmgf := mgf_independentBernoulliCount_centered_le
    (u := -t) q (by simpa [abs_neg] using ht₁)
  change (independentBernoulliCountPMF q).toMeasure.real
      {n | (n : ℝ) - M ≤ -ε} ≤ Real.exp (-t * ε + t ^ 2 * V)
  calc
    _ ≤ Real.exp (-(-t) * (-ε)) *
        mgf (fun n : ℕ => (n : ℝ) - M)
          (independentBernoulliCountPMF q).toMeasure (-t) := hchern
    _ ≤ Real.exp (-(-t) * (-ε)) * Real.exp ((-t) ^ 2 * V) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * ε + t ^ 2 * V) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Two-sided variance-sensitive Bernstein inequality** for an independent
finite Bernoulli count, proved from its generating polynomial. -/
theorem measureReal_abs_independentBernoulliCount_sub_le_exp_bernstein
    (q : ι → Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (independentBernoulliCountPMF q).toMeasure.real
      {n | ε ≤ |(n : ℝ) - ∑ i, (q i : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i, (q i : ℝ) * (1 - (q i : ℝ)) + ε))) := by
  let M : ℝ := ∑ i, (q i : ℝ)
  let V : ℝ := ∑ i, (q i : ℝ) * (1 - (q i : ℝ))
  by_cases hε0 : ε = 0
  · subst ε
    have hle := measureReal_le_one (μ := (independentBernoulliCountPMF q).toMeasure)
      (s := {n | 0 ≤ |(n : ℝ) - M|})
    have hle' : (independentBernoulliCountPMF q).toMeasure.real
        {n | 0 ≤ |(n : ℝ) - M|} ≤ 2 := hle.trans (by norm_num)
    simpa using hle'
  have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  let D : ℝ := 2 * V + ε
  let t : ℝ := ε / D
  have hV : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro i _hi
    exact mul_nonneg (q i).property.1 (sub_nonneg.mpr (q i).property.2)
  have hD : 0 < D := by dsimp [D]; positivity
  have ht₀ : 0 ≤ t := (div_pos hεpos hD).le
  have ht_le : t ≤ 1 := by
    apply (div_le_one hD).2
    dsimp [D]
    linarith
  have ht₁ : |t| ≤ 1 := by rwa [abs_of_nonneg ht₀]
  have hupper := measureReal_independentBernoulliCount_centered_le_exp_of_tilt
    q ht₀ ht₁ ε
  have hlower := measureReal_independentBernoulliCount_centered_le_exp_of_neg_tilt
    q ht₀ ht₁ ε
  have hexponent : -t * ε + t ^ 2 * V ≤ -ε ^ 2 / (2 * D) := by
    have hid : -t * ε + t ^ 2 * V = -ε ^ 2 / (2 * D) - ε ^ 3 / (2 * D ^ 2) := by
      dsimp [t]
      field_simp [hD.ne']
      ring
    rw [hid]
    have hnonneg : 0 ≤ ε ^ 3 / (2 * D ^ 2) := by positivity
    linarith
  have hupper' := hupper.trans (Real.exp_le_exp.mpr hexponent)
  have hlower' := hlower.trans (Real.exp_le_exp.mpr hexponent)
  have hsubset : {n : ℕ | ε ≤ |(n : ℝ) - M|} ⊆
      {n : ℕ | ε ≤ (n : ℝ) - M} ∪ {n : ℕ | (n : ℝ) - M ≤ -ε} := by
    intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
    rcases le_total 0 ((n : ℝ) - M) with h | h
    · apply Or.inl
      have heq : |(n : ℝ) - M| = (n : ℝ) - M := abs_of_nonneg h
      exact heq ▸ hn
    · apply Or.inr
      have heq : |(n : ℝ) - M| = -((n : ℝ) - M) := abs_of_nonpos h
      linarith [hn, heq]
  calc
    (independentBernoulliCountPMF q).toMeasure.real {n | ε ≤ |(n : ℝ) - M|} ≤
        (independentBernoulliCountPMF q).toMeasure.real
          ({n | ε ≤ (n : ℝ) - M} ∪ {n | (n : ℝ) - M ≤ -ε}) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (independentBernoulliCountPMF q).toMeasure.real {n | ε ≤ (n : ℝ) - M} +
        (independentBernoulliCountPMF q).toMeasure.real {n | (n : ℝ) - M ≤ -ε} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * D)) + Real.exp (-ε ^ 2 / (2 * D)) :=
      add_le_add hupper' hlower'
    _ = 2 * Real.exp (-ε ^ 2 / (2 * D)) := by ring

end LargestTypicalDegrees.Concentration
