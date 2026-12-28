/-
Nonhomogeneous rank decomposition for canonical determinantal contractions.

The total-count mean is the kernel trace. Mapping cardinality through the
accepted Bernoulli/projection mixture gives an explicit PMF bind of point
masses at the selected ranks. No stochastic-covering hypothesis is used.
-/
import TotalCountPushforward

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total weight of configurations containing a fixed site. -/
noncomputable def siteWeight (p : PMF (Finset ι)) (i : ι) : ℝ :=
  ∑ s : Finset ι, if i ∈ s then configurationWeight p s else 0

lemma siteWeight_eq_mixedConfigurationWeight (p : PMF (Finset ι)) (i : ι) :
    siteWeight p i = mixedConfigurationWeight p {i} ∅ := by
  unfold siteWeight mixedConfigurationWeight
  apply Finset.sum_congr rfl
  intro s hs
  simp

/-- The mean cardinality is the sum of the site occupation probabilities. -/
lemma totalCountMean_eq_sum_siteWeight (p : PMF (Finset ι)) :
    totalCountMean p = ∑ i : ι, siteWeight p i := by
  classical
  unfold totalCountMean siteWeight
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_ite_mem]
  simp

/-- Determinantal correlations identify the total-count mean with the trace. -/
theorem totalCountMean_eq_trace {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) : totalCountMean p = K.trace := by
  calc
    totalCountMean p = ∑ i : ι, siteWeight p i := totalCountMean_eq_sum_siteWeight p
    _ = ∑ i : ι, mixedConfigurationWeight p {i} ∅ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact siteWeight_eq_mixedConfigurationWeight p i
    _ = ∑ i : ι, principalMinor K {i} := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mixedConfigurationWeight_eq_principalMinor hgen {i}
    _ = K.trace := by simp [principalMinor_singleton, Matrix.trace]

/-- The Bernoulli-factor mean parameter is exactly the kernel trace. -/
theorem poissonMean_totalCount_eq_trace {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    poissonMean (totalCountPolynomial p) = K.trace := by
  rw [poissonMean_totalCount_eq_mean
    (strongRayleighRealPolynomial_configuration_of_contraction hgen hK hK1)]
  exact totalCountMean_eq_trace hgen

/-- A cardinality-pushforward PMF is a point mass if every other cardinality
has zero mass. -/
theorem totalCountPMF_eq_pure_of_card_ne {p : PMF (Finset ι)} {r : ℕ}
    (hp : ∀ S : Finset ι, S.card ≠ r → p S = 0) : totalCountPMF p = PMF.pure r := by
  classical
  apply PMF.ext
  intro n
  by_cases hn : n = r
  · subst n
    rw [PMF.pure_apply, if_pos rfl]
    calc
      totalCountPMF p r = ∑' n, totalCountPMF p n := by
        symm
        apply tsum_eq_single
        intro n hn
        rw [totalCountPMF, PMF.map_apply]
        apply ENNReal.tsum_eq_zero.mpr
        intro S
        by_cases hns : n = S.card
        · rw [if_pos hns, hp S]
          intro hr
          apply hn
          exact hns.trans hr
        · simp [hns]
      _ = 1 := (totalCountPMF p).tsum_coe
  · rw [totalCountPMF, PMF.map_apply, PMF.pure_apply, if_neg hn]
    apply ENNReal.tsum_eq_zero.mpr
    intro S
    by_cases hns : n = S.card
    · subst n
      rw [if_pos rfl, hp S hn]
    · simp [hns]

section Factored

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- Arbitrary-index factored projection laws vanish away from their rank. -/
lemma factoredProjectionPMF_apply_of_card_ne_phase6
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1)
    (S : Finset ι) (hS : S.card ≠ Fintype.card ρ) :
    factoredProjectionPMF B hB S = 0 := by
  classical
  let e := finSiteEquiv ι
  rw [factoredProjectionPMF, PMF.map_apply]
  rw [ENNReal.tsum_eq_zero]
  intro T
  by_cases h : S = T.map e.toEmbedding
  · rw [if_pos h]
    apply finFactoredProjectionPMF_apply_of_card_ne
    intro hcard
    apply hS
    rw [h, Finset.card_map, hcard]
  · simp [e, h]

/-- The count law of a factored projection is the point mass at its rank. -/
theorem totalCountPMF_factoredProjection
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) :
    totalCountPMF (factoredProjectionPMF B hB) = PMF.pure (Fintype.card ρ) :=
  totalCountPMF_eq_pure_of_card_ne (factoredProjectionPMF_apply_of_card_ne_phase6 B hB)

/-- Exact nonhomogeneous rank decomposition of the canonical Bernoulli
projection mixture. -/
theorem totalCountPMF_bernoulliProjectionMixture
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (r : ρ → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    totalCountPMF (bernoulliProjectionMixturePMF B hB r hr0 hr1) =
      (bernoulliSubsetPMF r hr0 hr1).bind (fun T => PMF.pure T.card) := by
  classical
  unfold totalCountPMF bernoulliProjectionMixturePMF
  rw [PMF.map_bind]
  congr 1
  funext T
  change totalCountPMF (factoredProjectionPMF (selectedColumns B T)
    (selectedColumns_gram B hB T)) = PMF.pure T.card
  simpa using totalCountPMF_factoredProjection
    (selectedColumns B T) (selectedColumns_gram B hB T)

/-- In particular, the count law of every canonical symmetric contraction is
an explicit mixture of point masses selected by its spectral Bernoulli law. -/
theorem totalCountPMF_contraction
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    totalCountPMF (contractionPMF K hK hK1) =
      (bernoulliSubsetPMF hK.isHermitian.eigenvalues hK.eigenvalues_nonneg
        (eigenvalues_le_one_of_one_sub_posSemidef hK hK1)).bind
          (fun T => PMF.pure T.card) := by
  exact totalCountPMF_bernoulliProjectionMixture
    (positiveSpectralFactor K hK) (positiveSpectralFactor_gram K hK)
    hK.isHermitian.eigenvalues hK.eigenvalues_nonneg
    (eigenvalues_le_one_of_one_sub_posSemidef hK hK1)

/-- Trace formula for the canonical varying-rank contraction law. -/
theorem totalCountMean_contraction_eq_trace
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    totalCountMean (contractionPMF K hK hK1) = K.trace :=
  totalCountMean_eq_trace (hasProjectionGenerating_contraction K hK hK1)

end Factored

end LargestTypicalDegrees.Concentration.Phase6
