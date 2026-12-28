/-
Conditional negative association on finite Boolean configurations and its
one-coordinate stochastic-order consequence.
-/
import HomogeneousCovering

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- A functional depends only on coordinates in `A`. -/
def DependsOn (A : Finset ι) (f : Finset ι → ℝ) : Prop :=
  ∀ S, f S = f (S ∩ A)

/-- Nonnegative monotone functionals on disjoint coordinate sets have
nonpositive covariance. -/
def NegativeAssociation (p : PMF (Finset ι)) : Prop :=
  ∀ A B : Finset ι, Disjoint A B →
    ∀ f g : Finset ι → ℝ, DependsOn A f → DependsOn B g →
      (∀ S, 0 ≤ f S) → (∀ S, 0 ≤ g S) →
      (∀ S T, S ⊆ T → f S ≤ f T) → (∀ S T, S ⊆ T → g S ≤ g T) →
      (∫ S, f S * g S ∂p.toMeasure) ≤
        (∫ S, f S ∂p.toMeasure) * ∫ S, g S ∂p.toMeasure

/-- A law obtained by fixing a cylinder `S ∩ A = x ∩ A`. -/
noncomputable def cylinderConditionPMF (p : PMF (Finset ι)) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support) : PMF (Finset ι) :=
  p.filter {S | S ∩ A = x ∩ A} h

/-- Conditional negative association: every cylinder conditionalization is
negatively associated. -/
def ConditionalNegativeAssociation (p : PMF (Finset ι)) : Prop :=
  ∀ (A x : Finset ι) (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support),
    NegativeAssociation (cylinderConditionPMF p A x h)

/-- Real `0/1` weight of an event. -/
noncomputable def eventWeight (E : Set (Finset ι)) (S : Finset ι) : ℝ := by
  classical
  exact if S ∈ E then 1 else 0

lemma integral_filter_eq_ratio (p : PMF (Finset ι)) (E : Set (Finset ι))
    (h : ∃ S, S ∈ E ∧ S ∈ p.support) (f : Finset ι → ℝ) :
    (∫ S, f S ∂(p.filter E h).toMeasure) =
      (∫ S, eventWeight E S * f S ∂p.toMeasure) /
        ∫ S, eventWeight E S ∂p.toMeasure := by
  classical
  have hden : (∑' S, E.indicator p S).toReal = ∫ S, eventWeight E S ∂p.toMeasure := by
    rw [tsum_fintype, ENNReal.toReal_sum]
    · rw [PMF.integral_eq_sum]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hSE : S ∈ E <;> simp [Set.indicator, eventWeight, hSE]
    · intro S hS
      by_cases hSE : S ∈ E <;> simp [Set.indicator, hSE, p.apply_ne_top]
  have hnum : (∑ S, (E.indicator p S).toReal * f S) =
      ∫ S, eventWeight E S * f S ∂p.toMeasure := by
    rw [PMF.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hSE : S ∈ E <;> simp [Set.indicator, eventWeight, hSE, smul_eq_mul]
  rw [PMF.integral_eq_sum]
  simp_rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul]
  rw [hden]
  rw [div_eq_inv_mul, ← hnum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  ring

lemma integral_eventWeight_pos (p : PMF (Finset ι)) (E : Set (Finset ι))
    (h : ∃ S, S ∈ E ∧ S ∈ p.support) : 0 < ∫ S, eventWeight E S ∂p.toMeasure := by
  classical
  obtain ⟨S, hSE, hS⟩ := h
  rw [PMF.integral_eq_sum]
  apply Finset.sum_pos'
  · intro T hT
    exact mul_nonneg (ENNReal.toReal_nonneg) (by
      dsimp [eventWeight]
      split_ifs <;> norm_num)
  · refine ⟨S, Finset.mem_univ S, ?_⟩
    have hp : 0 < (p S).toReal := ENNReal.toReal_pos
      ((PMF.mem_support_iff _ _).mp hS) (p.apply_ne_top S)
    simp [eventWeight, hSE, hp, smul_eq_mul]

/-- Occupancy of one site. -/
noncomputable def siteOccupancy (i : ι) (S : Finset ι) : ℝ :=
  if i ∈ S then 1 else 0

lemma siteOccupancy_eq_eventWeight_mem (i : ι) (S : Finset ι) :
    siteOccupancy i S = eventWeight {T | i ∈ T} S := by
  simp [siteOccupancy, eventWeight]

lemma one_sub_siteOccupancy_eq_eventWeight_not_mem (i : ι) (S : Finset ι) :
    1 - siteOccupancy i S = eventWeight {T | i ∉ T} S := by
  by_cases hi : i ∈ S <;> simp [siteOccupancy, eventWeight, hi]

lemma dependsOn_siteOccupancy (i : ι) :
    DependsOn {i} (siteOccupancy i) := by
  intro S
  by_cases hi : i ∈ S <;> simp [siteOccupancy, hi]

lemma monotone_siteOccupancy (i : ι) :
    ∀ S T : Finset ι, S ⊆ T → siteOccupancy i S ≤ siteOccupancy i T := by
  intro S T hST
  by_cases hi : i ∈ S
  · simp [siteOccupancy, hi, hST hi]
  · by_cases hiT : i ∈ T <;> simp [siteOccupancy, hi, hiT]

/-- **Negative association gives conditional stochastic order.**  For an
increasing nonnegative functional independent of site `i`, its mean under
`X_i=1` is at most its mean under `X_i=0`. -/
theorem integral_condition_one_le_condition_zero_of_negativeAssociation
    {p : PMF (Finset ι)} (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support)
    (f : Finset ι → ℝ) (hfdep : DependsOn {i}ᶜ f)
    (hf0 : ∀ S, 0 ≤ f S) (hfmono : ∀ S T, S ⊆ T → f S ≤ f T) :
    (∫ S, f S ∂(p.filter {T | i ∈ T} h1).toMeasure) ≤
      ∫ S, f S ∂(p.filter {T | i ∉ T} h0).toMeasure := by
  let g := siteOccupancy i
  let B := ∫ S, f S ∂p.toMeasure
  let A1 := ∫ S, f S * g S ∂p.toMeasure
  let A0 := ∫ S, f S * (1 - g S) ∂p.toMeasure
  let m1 := ∫ S, g S ∂p.toMeasure
  let m0 := ∫ S, (1 - g S) ∂p.toMeasure
  have hgdep : DependsOn {i} g := by
    intro S
    by_cases hi : i ∈ S <;> simp [g, siteOccupancy, hi]
  have hg0 : ∀ S, 0 ≤ g S := by
    intro S
    dsimp [g, siteOccupancy]
    split_ifs <;> norm_num
  have hdisj : Disjoint ({i} : Finset ι)ᶜ {i} := by simp
  have hna : A1 ≤ B * m1 := by
    exact hNA {i}ᶜ {i} hdisj f g hfdep hgdep hf0 hg0 hfmono
      (monotone_siteOccupancy i)
  have hm1 : 0 < m1 := by
    dsimp [m1, g]
    simp_rw [siteOccupancy_eq_eventWeight_mem]
    exact integral_eventWeight_pos p {T | i ∈ T} h1
  have hm0 : 0 < m0 := by
    dsimp [m0, g]
    simp_rw [one_sub_siteOccupancy_eq_eventWeight_not_mem]
    exact integral_eventWeight_pos p {T | i ∉ T} h0
  have hsplitF : A0 + A1 = B := by
    dsimp [A0, A1, B]
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards with S
    dsimp [g, siteOccupancy]
    by_cases hi : i ∈ S <;> simp [hi]
  have hsplitM : m0 + m1 = 1 := by
    dsimp [m0, m1]
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    have hconst : (∫ _S : Finset ι, (1 : ℝ) ∂p.toMeasure) = 1 := by simp
    rw [← hconst]
    apply integral_congr_ae
    filter_upwards with S
    dsimp [g, siteOccupancy]
    by_cases hi : i ∈ S <;> simp [hi]
  have hone : A1 / m1 ≤ B := (div_le_iff₀ hm1).mpr hna
  have hBM : B * m0 + B * m1 = B := by
    rw [← mul_add, hsplitM, mul_one]
  have hzero : B ≤ A0 / m0 := by
    apply (le_div_iff₀ hm0).mpr
    nlinarith
  rw [integral_filter_eq_ratio, integral_filter_eq_ratio]
  have hrewrite1 : (∫ S, eventWeight {T | i ∈ T} S * f S ∂p.toMeasure) = A1 := by
    dsimp [A1, g]
    apply integral_congr_ae
    filter_upwards with S
    rw [← siteOccupancy_eq_eventWeight_mem]
    ring
  have hrewrite0 : (∫ S, eventWeight {T | i ∉ T} S * f S ∂p.toMeasure) = A0 := by
    dsimp [A0, g]
    apply integral_congr_ae
    filter_upwards with S
    rw [← one_sub_siteOccupancy_eq_eventWeight_not_mem]
    ring
  have hmrewrite1 : (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) = m1 := by
    dsimp [m1, g]
    apply integral_congr_ae
    filter_upwards with S
    exact (siteOccupancy_eq_eventWeight_mem i S).symm
  have hmrewrite0 : (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) = m0 := by
    dsimp [m0, g]
    apply integral_congr_ae
    filter_upwards with S
    exact (one_sub_siteOccupancy_eq_eventWeight_not_mem i S).symm
  rw [hrewrite1, hrewrite0, hmrewrite1, hmrewrite0]
  exact hone.trans hzero

end LargestTypicalDegrees.Concentration.Phase7
