/-
Conditional negative association in rank at most one.  This is an elementary
model-specific instance, independent of the general SR-to-CNA theorem.
-/
import CNACovering
import ProjectionTotalCount

open scoped BigOperators ENNReal Matrix
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- A configuration law supported on the empty set and singletons. -/
def RankAtMostOne (p : PMF (Finset ι)) : Prop :=
  ∀ S, p S ≠ 0 → S.card ≤ 1

lemma rankAtMostOne_of_hasFixedRank_one {p : PMF (Finset ι)}
    (hp : HasFixedRank p 1) : RankAtMostOne p := by
  intro S hS
  rw [hp S hS]

lemma rankAtMostOne_cylinderConditionPMF {p : PMF (Finset ι)}
    (hp : RankAtMostOne p) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support) :
    RankAtMostOne (cylinderConditionPMF p A x h) := by
  intro S hS
  have hSp := ((PMF.filter_apply_ne_zero_iff h S).mp hS).2
  exact hp S ((PMF.mem_support_iff _ _).mp hSp)

lemma inter_eq_empty_or_inter_eq_empty_of_disjoint_of_card_le_one
    {S A B : Finset ι} (hAB : Disjoint A B) (hS : S.card ≤ 1) :
    S ∩ A = ∅ ∨ S ∩ B = ∅ := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := h.2
  have haS : a ∈ S := (Finset.mem_inter.mp ha).1
  have hbS : b ∈ S := (Finset.mem_inter.mp hb).1
  have haA : a ∈ A := (Finset.mem_inter.mp ha).2
  have hbB : b ∈ B := (Finset.mem_inter.mp hb).2
  have hab : a ≠ b := by
    intro hab
    subst b
    exact (Finset.disjoint_left.mp hAB haA) hbB
  have habS : ({a, b} : Finset ι) ⊆ S := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact haS
    · exact hbS
  have hc := Finset.card_le_card habS
  simp [hab] at hc
  omega

/-- On rank at most one, the centered increments on disjoint coordinate sets
have disjoint supports. -/
lemma integral_centered_mul_eq_zero_of_rankAtMostOne {p : PMF (Finset ι)}
    (hp : RankAtMostOne p) (A B : Finset ι) (hAB : Disjoint A B)
    (f g : Finset ι → ℝ) (hfdep : DependsOn A f) (hgdep : DependsOn B g) :
    (∫ S, (f S - f ∅) * (g S - g ∅) ∂p.toMeasure) = 0 := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_eq_zero
  intro S _hS
  simp only [smul_eq_mul]
  by_cases hS : p S = 0
  · simp [hS]
  have hcard := hp S hS
  rcases inter_eq_empty_or_inter_eq_empty_of_disjoint_of_card_le_one hAB hcard with hA | hB
  · have hfS : f S = f ∅ := by rw [hfdep S, hA]
    simp [hfS]
  · have hgS : g S = g ∅ := by rw [hgdep S, hB]
    simp [hgS]

/-- **Every rank-at-most-one law is negatively associated.** -/
theorem negativeAssociation_of_rankAtMostOne {p : PMF (Finset ι)}
    (hp : RankAtMostOne p) : NegativeAssociation p := by
  intro A B hAB f g hfdep hgdep _hf0 _hg0 hfmono hgmono
  have hzero := integral_centered_mul_eq_zero_of_rankAtMostOne
    hp A B hAB f g hfdep hgdep
  have hfun : (fun S : Finset ι => (f S - f ∅) * (g S - g ∅)) =
      (fun S => (f S * g S - f ∅ * g S - g ∅ * f S) + f ∅ * g ∅) := by
    funext S
    ring
  rw [hfun] at hzero
  have hexpand :
      (∫ S, (f S * g S - f ∅ * g S - g ∅ * f S) + f ∅ * g ∅ ∂p.toMeasure) =
        (∫ S, f S * g S ∂p.toMeasure) - f ∅ * (∫ S, g S ∂p.toMeasure) -
          g ∅ * (∫ S, f S ∂p.toMeasure) + f ∅ * g ∅ := by
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const]
    simp
  rw [hexpand] at hzero
  have hF : 0 ≤ ∫ S, (f S - f ∅) ∂p.toMeasure := by
    apply integral_nonneg
    intro S
    exact sub_nonneg.mpr (hfmono _ _ (Finset.empty_subset _))
  have hG : 0 ≤ ∫ S, (g S - g ∅) ∂p.toMeasure := by
    apply integral_nonneg
    intro S
    exact sub_nonneg.mpr (hgmono _ _ (Finset.empty_subset _))
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const] at hF
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const] at hG
  simp only [probReal_univ, one_smul] at hF hG
  nlinarith [mul_nonneg hF hG]

/-- **Every rank-at-most-one law is conditionally negatively associated.** -/
theorem conditionalNegativeAssociation_of_rankAtMostOne {p : PMF (Finset ι)}
    (hp : RankAtMostOne p) : ConditionalNegativeAssociation p := by
  intro A x h
  exact negativeAssociation_of_rankAtMostOne
    (rankAtMostOne_cylinderConditionPMF hp A x h)

lemma hasFixedRank_rankOneConfigurationPMF (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    HasFixedRank (rankOneConfigurationPMF v hv) 1 := by
  intro S hS
  obtain ⟨i, _hi, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hS)
  exact Finset.card_singleton i

/-- The explicit squared-amplitude rank-one projection model is CNA. -/
theorem conditionalNegativeAssociation_rankOneConfigurationPMF
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ConditionalNegativeAssociation (rankOneConfigurationPMF v hv) :=
  conditionalNegativeAssociation_of_rankAtMostOne
    (rankAtMostOne_of_hasFixedRank_one (hasFixedRank_rankOneConfigurationPMF v hv))

/-- The explicit rank-one projection model has the full zero/one covering
relation on every cylinder. -/
theorem pmfRelationCoupling_zeroOneCover_cylinder_rankOneConfigurationPMF
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ (rankOneConfigurationPMF v hv).support)
    (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈
      (cylinderConditionPMF (rankOneConfigurationPMF v hv) A x h).support)
    (h0 : ∃ S, i ∉ S ∧ S ∈
      (cylinderConditionPMF (rankOneConfigurationPMF v hv) A x h).support) :
    PMFRelationCoupling (ZeroOneCover i)
      ((cylinderConditionPMF (rankOneConfigurationPMF v hv) A x h).filter
        {S | i ∉ S} h0)
      ((cylinderConditionPMF (rankOneConfigurationPMF v hv) A x h).filter
        {S | i ∈ S} h1) := by
  exact pmfRelationCoupling_zeroOneCover_cylinder_of_CNA
    (conditionalNegativeAssociation_rankOneConfigurationPMF v hv)
    (hasFixedRank_rankOneConfigurationPMF v hv) A x h i h1 h0

end LargestTypicalDegrees.Concentration.Phase12
