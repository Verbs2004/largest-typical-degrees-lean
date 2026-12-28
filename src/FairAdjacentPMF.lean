/-
The fair PMF whose generating polynomial is half the normalized adjacent-rank
mixture.
-/
import RayleighPairwise
import RankConditionPolynomial
import PMFTransportMixture
import OneJumpCover

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10
open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite bind integration in real expectations. -/
lemma integral_bind_fintype {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (F : β → ℝ) :
    (∫ b, F b ∂(p.bind f).toMeasure) =
      ∑ a, (p a).toReal * ∫ b, F b ∂(f a).toMeasure := by
  classical
  have hreal (b : β) :
      ((∑ a, p a * f a b : ℝ≥0∞)).toReal =
        ∑ a, (p a).toReal * (f a b).toReal := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a ha
      exact ENNReal.toReal_mul
    · intro a ha
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)
  simp_rw [PMF.integral_eq_sum, PMF.bind_apply, tsum_fintype]
  simp only [smul_eq_mul, hreal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  simp only [PMF.integral_eq_sum, smul_eq_mul, mul_assoc]

/-- The adjacent rank-`k` branch without `none`. -/
noncomputable def adjacentAbsentPMF (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) : PMF (Finset (Option ι)) :=
  (cardConditionPMF p (k + 1) hk1).map (fun S => S.map Function.Embedding.some)

/-- The adjacent rank-`k` branch with `none` inserted. -/
noncomputable def adjacentPresentPMF (p : PMF (Finset ι)) (k : ℕ)
    (hk0 : HasRankMass p k) : PMF (Finset (Option ι)) :=
  (cardConditionPMF p k hk0).map (fun S => insert none (S.map Function.Embedding.some))

/-- The fair adjacent-rank mixture. -/
noncomputable def fairAdjacentPMF (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) : PMF (Finset (Option ι)) :=
  mixPMF (2⁻¹) (2⁻¹) (by
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    (adjacentAbsentPMF p k hk1) (adjacentPresentPMF p k hk0)

@[simp] lemma configurationGenerating_adjacentAbsent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (z : Option ι → ℝ) :
    configurationGenerating (adjacentAbsentPMF p k hk1) z =
      configurationGenerating (cardConditionPMF p (k + 1) hk1) (z ∘ Option.some) := by
  unfold adjacentAbsentPMF
  rw [configurationGenerating_map]
  unfold configurationGenerating
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_map]
  rfl

@[simp] lemma configurationGenerating_adjacentPresent (p : PMF (Finset ι)) (k : ℕ)
    (hk0 : HasRankMass p k) (z : Option ι → ℝ) :
    configurationGenerating (adjacentPresentPMF p k hk0) z =
      z none * configurationGenerating (cardConditionPMF p k hk0) (z ∘ Option.some) := by
  unfold adjacentPresentPMF
  rw [configurationGenerating_map]
  unfold configurationGenerating
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hn : none ∉ S.map Function.Embedding.some := by simp
  rw [Finset.prod_insert hn, Finset.prod_map]
  simp only [configurationWeight, Function.comp_def]
  ring_nf
  apply congrArg (fun q : ℝ => (cardConditionPMF p k hk0 S).toReal * z none * q)
  apply Finset.prod_congr rfl
  intro i hi
  rfl

lemma configurationGenerating_fairAdjacent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) (z : Option ι → ℝ) :
    configurationGenerating (fairAdjacentPMF p k hk1 hk0) z =
      (2 : ℝ)⁻¹ * (z none * configurationGenerating (cardConditionPMF p k hk0) (z ∘ Option.some) +
        configurationGenerating (cardConditionPMF p (k + 1) hk1) (z ∘ Option.some)) := by
  unfold fairAdjacentPMF mixPMF
  rw [configurationGenerating_bind, Fintype.sum_bool]
  simp [twoPointPMF, configurationGenerating_adjacentAbsent,
    configurationGenerating_adjacentPresent]
  ring

/-- The exact half-mixture generating-polynomial identity. -/
theorem configurationPolynomial_fairAdjacent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)] :
    configurationPolynomial (fairAdjacentPMF p k hk1 hk0) =
      MvPolynomial.C (2 : ℝ)⁻¹ * normalizedAdjacentRankMixture p k hk1 hk0 := by
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_configurationPolynomial,
    configurationGenerating_fairAdjacent, normalizedAdjacentRankMixture_eq_cardCondition]
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_rename, eval_configurationPolynomial]

lemma hasFixedRank_adjacentAbsent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) :
    HasFixedRank (adjacentAbsentPMF p k hk1) (k + 1) := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hT)
  rw [Finset.card_map]
  exact ((PMF.filter_apply_ne_zero_iff hk1 S).mp hS).1

lemma hasFixedRank_adjacentPresent (p : PMF (Finset ι)) (k : ℕ)
    (hk0 : HasRankMass p k) :
    HasFixedRank (adjacentPresentPMF p k hk0) (k + 1) := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hT)
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hc : S.card = k := ((PMF.filter_apply_ne_zero_iff hk0 S).mp hS).1
  omega

lemma hasFixedRank_fairAdjacent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    HasFixedRank (fairAdjacentPMF p k hk1 hk0) (k + 1) := by
  intro T hT
  unfold fairAdjacentPMF mixPMF at hT
  obtain ⟨b, hb, hT⟩ := (PMF.mem_support_bind_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hT)
  cases b with
  | false => exact hasFixedRank_adjacentAbsent p k hk1 T hT
  | true => exact hasFixedRank_adjacentPresent p k hk0 T hT

lemma weightFixedRank_fairAdjacent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    WeightFixedRank (k + 1) (configurationWeight (fairAdjacentPMF p k hk1 hk0)) := by
  intro S hS
  apply hasFixedRank_fairAdjacent p k hk1 hk0 S
  intro hzero
  simp [configurationWeight, hzero] at hS

/-- Full NA of the fair mixture, given stability of the actual normalized
adjacent-rank polynomial. -/
theorem negativeAssociation_fairAdjacent_of_normalized_stable (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (hstable : StrongRayleighRealPolynomial (normalizedAdjacentRankMixture p k hk1 hk0)) :
    NegativeAssociation (fairAdjacentPMF p k hk1 hk0) := by
  apply negativeAssociation_of_strongRayleigh_fixedRank _ (weightFixedRank_fairAdjacent p k hk1 hk0)
  rw [configurationPolynomial_fairAdjacent]
  exact strongRayleighRealPolynomial_C_mul hstable (by norm_num)

end LargestTypicalDegrees.Concentration.Phase16
