/-
Negative association of the fair adjacent mixture gives adjacent-rank covering.
-/
import FairAdjacentPMF
import PMFStrassen

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forget the auxiliary `none` coordinate. -/
noncomputable def optionDrop (S : Finset (Option ι)) : Finset ι :=
  (S.erase none).preimage Option.some (Option.some_injective ι).injOn

@[simp] lemma mem_optionDrop {i : ι} {S : Finset (Option ι)} :
    i ∈ optionDrop S ↔ Option.some i ∈ S := by
  simp [optionDrop]

@[simp] lemma optionDrop_map (S : Finset ι) :
    optionDrop (S.map Function.Embedding.some) = S := by
  ext i
  simp

@[simp] lemma optionDrop_insert (S : Finset ι) :
    optionDrop (insert none (S.map Function.Embedding.some)) = S := by
  ext i
  simp

lemma optionDrop_subset {S T : Finset (Option ι)} (h : S ⊆ T) :
    optionDrop S ⊆ optionDrop T := by
  intro i hi
  rw [mem_optionDrop] at hi ⊢
  exact h hi

@[simp] lemma optionDrop_inter_compl (S : Finset (Option ι)) :
    optionDrop (S ∩ ({none} : Finset (Option ι))ᶜ) = optionDrop S := by
  ext i
  simp

/-- Lift a functional on original configurations to the auxiliary space. -/
noncomputable def optionLift (f : Finset ι → ℝ) (S : Finset (Option ι)) : ℝ :=
  f (optionDrop S)

lemma dependsOn_optionLift (f : Finset ι → ℝ) :
    DependsOn ({none} : Finset (Option ι))ᶜ (optionLift f) := by
  intro S
  simp [optionLift]

lemma optionLift_nonneg {f : Finset ι → ℝ} (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ optionLift f S := fun S => hf _

lemma optionLift_mono {f : Finset ι → ℝ}
    (hf : ∀ S T, S ⊆ T → f S ≤ f T) :
    ∀ S T, S ⊆ T → optionLift f S ≤ optionLift f T := by
  intro S T hST
  exact hf _ _ (optionDrop_subset hST)

lemma integral_adjacentAbsent_optionLift (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1))
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (f : Finset ι → ℝ) :
    (∫ T, optionLift f T ∂(adjacentAbsentPMF p k hk1).toMeasure) =
      ∫ S, f S ∂(cardConditionPMF p (k + 1) hk1).toMeasure := by
  unfold adjacentAbsentPMF
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with S
  simp [optionLift]

lemma integral_adjacentPresent_optionLift (p : PMF (Finset ι)) (k : ℕ)
    (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (f : Finset ι → ℝ) :
    (∫ T, optionLift f T ∂(adjacentPresentPMF p k hk0).toMeasure) =
      ∫ S, f S ∂(cardConditionPMF p k hk0).toMeasure := by
  unfold adjacentPresentPMF
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with S
  simp [optionLift]

lemma integral_adjacentAbsent_occupancy (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1))
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))] :
    (∫ T, siteOccupancy none T ∂(adjacentAbsentPMF p k hk1).toMeasure) = 0 := by
  unfold adjacentAbsentPMF
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp [siteOccupancy]

lemma integral_adjacentPresent_occupancy (p : PMF (Finset ι)) (k : ℕ)
    (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))] :
    (∫ T, siteOccupancy none T ∂(adjacentPresentPMF p k hk0).toMeasure) = 1 := by
  unfold adjacentPresentPMF
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp [siteOccupancy]

lemma integral_fairAdjacent (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (F : Finset (Option ι) → ℝ) :
    (∫ T, F T ∂(fairAdjacentPMF p k hk1 hk0).toMeasure) =
      (2 : ℝ)⁻¹ * ((∫ T, F T ∂(adjacentAbsentPMF p k hk1).toMeasure) +
        ∫ T, F T ∂(adjacentPresentPMF p k hk0).toMeasure) := by
  unfold fairAdjacentPMF mixPMF
  rw [integral_bind_fintype, Fintype.sum_bool]
  simp [twoPointPMF]
  ring

lemma integral_fair_optionLift (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (f : Finset ι → ℝ) :
    (∫ T, optionLift f T ∂(fairAdjacentPMF p k hk1 hk0).toMeasure) =
      (2 : ℝ)⁻¹ * ((∫ S, f S ∂(cardConditionPMF p (k + 1) hk1).toMeasure) +
        ∫ S, f S ∂(cardConditionPMF p k hk0).toMeasure) := by
  rw [integral_fairAdjacent, integral_adjacentAbsent_optionLift,
    integral_adjacentPresent_optionLift]

lemma integral_fair_optionLift_mul_occupancy (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (f : Finset ι → ℝ) :
    (∫ T, optionLift f T * siteOccupancy none T ∂(fairAdjacentPMF p k hk1 hk0).toMeasure) =
      (2 : ℝ)⁻¹ * ∫ S, f S ∂(cardConditionPMF p k hk0).toMeasure := by
  rw [integral_fairAdjacent]
  have hA : (∫ T, optionLift f T * siteOccupancy none T
      ∂(adjacentAbsentPMF p k hk1).toMeasure) = 0 := by
    unfold adjacentAbsentPMF
    rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
    rw [integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    simp [siteOccupancy]
  have hP : (∫ T, optionLift f T * siteOccupancy none T
      ∂(adjacentPresentPMF p k hk0).toMeasure) =
      ∫ S, f S ∂(cardConditionPMF p k hk0).toMeasure := by
    unfold adjacentPresentPMF
    rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
    rw [integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with S
    simp [optionLift, siteOccupancy]
  rw [hA, hP]
  ring

lemma integral_fair_occupancy (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))] :
    (∫ T, siteOccupancy none T ∂(fairAdjacentPMF p k hk1 hk0).toMeasure) = (2 : ℝ)⁻¹ := by
  rw [integral_fairAdjacent, integral_adjacentAbsent_occupancy,
    integral_adjacentPresent_occupancy]
  ring

/-- The adjacent-rank stochastic order induced by NA of the fair mixture. -/
theorem integral_rankCondition_le_of_normalized_stable (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (hstable : StrongRayleighRealPolynomial (normalizedAdjacentRankMixture p k hk1 hk0))
    {f : Finset ι → ℝ} (hf0 : ∀ S, 0 ≤ f S)
    (hfmono : ∀ S T, S ⊆ T → f S ≤ f T) :
    (∫ S, f S ∂(cardConditionPMF p k hk0).toMeasure) ≤
      ∫ S, f S ∂(cardConditionPMF p (k + 1) hk1).toMeasure := by
  have hNA := negativeAssociation_fairAdjacent_of_normalized_stable p k hk1 hk0 hstable
  have hdisj : Disjoint ({none} : Finset (Option ι))ᶜ {none} := by simp
  have hg0 : ∀ S : Finset (Option ι), 0 ≤ siteOccupancy none S := by
    intro S
    dsimp [siteOccupancy]
    split_ifs <;> norm_num
  have H := hNA ({none} : Finset (Option ι))ᶜ {none} hdisj
    (optionLift f) (siteOccupancy none) (dependsOn_optionLift f)
    (dependsOn_siteOccupancy none) (optionLift_nonneg hf0) hg0
    (optionLift_mono hfmono) (monotone_siteOccupancy none)
  rw [integral_fair_optionLift_mul_occupancy, integral_fair_optionLift,
    integral_fair_occupancy] at H
  nlinarith

/-- **Normalized adjacent-rank stability implies `AdjacentRankCover`.** -/
theorem adjacentRankCover_of_normalized_stable (p : PMF (Finset ι))
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (hstable : ∀ (k : ℕ) (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k),
      StrongRayleighRealPolynomial (normalizedAdjacentRankMixture p k hk1 hk0)) :
    AdjacentRankCover p := by
  intro k hk1 hk0
  apply pmfCovering_of_integral_monotone_of_fixedRanks
    (by
      intro S hS
      exact ((PMF.filter_apply_ne_zero_iff hk1 S).mp hS).1)
    (by
      intro S hS
      exact ((PMF.filter_apply_ne_zero_iff hk0 S).mp hS).1)
  intro f hf
  let F : Finset ι → ℝ := fun S => f S - f ∅
  have hF0 : ∀ S, 0 ≤ F S := by
    intro S
    exact sub_nonneg.mpr (hf _ _ (Finset.empty_subset _))
  have hFmono : ∀ S T, S ⊆ T → F S ≤ F T := by
    intro S T hST
    exact sub_le_sub_right (hf _ _ hST) _
  have H := integral_rankCondition_le_of_normalized_stable p k hk1 hk0 (hstable k hk1 hk0) hF0 hFmono
  dsimp [F] at H
  rw [integral_sub Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite (integrable_const _)] at H
  simp only [integral_const, probReal_univ, one_smul] at H
  linarith

end LargestTypicalDegrees.Concentration.Phase16
