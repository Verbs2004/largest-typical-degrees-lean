/-
A fully discharged rank-one projection instance of the sharper three-event
concentration assembly.
-/
import OneJumpCover
import NonhomogeneousConcentration

open scoped BigOperators ENNReal Matrix
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strong Rayleigh for the explicit rank-one outer-product projection law. -/
theorem strongRayleighRealPolynomial_rankOneConfigurationPMF
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    StrongRayleighRealPolynomial
      (configurationPolynomial (rankOneConfigurationPMF v hv)) := by
  apply strongRayleighRealPolynomial_configuration_of_contraction
    (hasProjectionGenerating_rankOne v hv)
  · simpa using Matrix.posSemidef_vecMulVec_self_star v
  · exact one_sub_posSemidef_of_real_projection
      (vecMulVec_self_transpose v) (vecMulVec_self_mul_self v hv)

/-- A fixed-rank law has no two distinct positive rank strata, so its adjacent
rank covering condition is vacuous. -/
theorem adjacentRankCover_of_hasFixedRank {p : PMF (Finset ι)} {r : ℕ}
    (hp : HasFixedRank p r) : AdjacentRankCover p := by
  intro k hk1 hk0
  obtain ⟨S, hScard, hS⟩ := hk0
  obtain ⟨T, hTcard, hT⟩ := hk1
  have hS' := hp S ((PMF.mem_support_iff _ _).mp hS)
  have hT' := hp T ((PMF.mem_support_iff _ _).mp hT)
  omega

lemma totalCountMean_of_hasFixedRank {p : PMF (Finset ι)} {r : ℕ}
    (hp : HasFixedRank p r) : totalCountMean p = r := by
  unfold totalCountMean
  calc
    (∑ S : Finset ι, configurationWeight p S * S.card) =
        ∑ S : Finset ι, configurationWeight p S * r := by
      apply Finset.sum_congr rfl
      intro S _hS
      by_cases hS : p S = 0
      · simp [configurationWeight, hS]
      · rw [hp S hS]
    _ = r := by
      rw [← Finset.sum_mul, sum_configurationWeight, one_mul]

/-- **Rank-one projection instance of the Gauss--Poisson assembly.**  All
strong-Rayleigh, adjacent-rank, and homogeneous-cover inputs are proved. -/
theorem measureReal_largeDeviation_rankOneConfigurationPMF
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    [StandardBorelSpace (Finset ι)] {f : Finset ι → ℝ}
    (hf : Measurable[mι] f) {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) :
    (rankOneConfigurationPMF v hv).toMeasure.real
      {S | a ≤ f S - (∫ T, f T ∂(rankOneConfigurationPMF v hv).toMeasure)} ≤
        3 * Real.exp (-a ^ 2 / (16 * (a + 2))) := by
  let p := rankOneConfigurationPMF v hv
  have hp : HasFixedRank p 1 := hasFixedRank_rankOneConfigurationPMF v hv
  have hmean : totalCountMean p = 1 := by
    simpa using totalCountMean_of_hasFixedRank hp
  have hmain := measureReal_largeDeviation_le_three_mul_exp_of_coverData
    (p := p) (f := f) (mι := mι)
    (strongRayleighRealPolynomial_rankOneConfigurationPMF v hv)
    (adjacentRankCover_of_hasFixedRank hp)
    (homogeneousCoverData_of_hasFixedRank_one hp hfLip)
    hf hB hfLip (by rw [hmean]; norm_num) ha
  rw [hmean] at hmain
  simpa [p] using hmain

end LargestTypicalDegrees.Concentration.Phase12
