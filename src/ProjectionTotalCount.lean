/-
Fixed-rank orthogonal-projection instances of stability and total-count
concentration. The projection is proved to be a symmetric contraction, so the
more general contraction argument applies without any added hypothesis.
-/
import TotalCountChernoff

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric idempotent is positive semidefinite. -/
lemma posSemidef_of_real_projection {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) : K.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self K
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hKsymm, hKidem] at h
  exact h

/-- The complementary projection is symmetric. -/
lemma transpose_one_sub_of_real_projection {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) : (1 - K)ᵀ = 1 - K := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hKsymm]

/-- The complementary projection is idempotent. -/
lemma mul_one_sub_self_of_real_projection {K : Matrix ι ι ℝ}
    (hKidem : K * K = K) : (1 - K) * (1 - K) = 1 - K := by
  calc
    (1 - K) * (1 - K) = 1 - K - K + K * K := by noncomm_ring
    _ = 1 - K := by rw [hKidem]; abel

/-- A real symmetric idempotent is a symmetric contraction. -/
lemma one_sub_posSemidef_of_real_projection {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) : (1 - K).PosSemidef :=
  posSemidef_of_real_projection (transpose_one_sub_of_real_projection hKsymm)
    (mul_one_sub_self_of_real_projection hKidem)

/-- Strong-Rayleigh stability of the accepted canonical fixed-rank
orthogonal-projection law. -/
theorem strongRayleighRealPolynomial_orthogonalProjectionPMF
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    StrongRayleighRealPolynomial
      (configurationPolynomial (orthogonalProjectionPMF K hKsymm)) :=
  strongRayleighRealPolynomial_configuration_of_contraction
    (hasProjectionGenerating_orthogonalProjection K hKsymm hKidem)
    (posSemidef_of_real_projection hKsymm hKidem)
    (one_sub_posSemidef_of_real_projection hKsymm hKidem)

/-- Diagonal real-rootedness for the actual canonical projection law. -/
theorem noUpperHalfPlaneRoots_totalCountPolynomial_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    NoUpperHalfPlaneRoots
      (totalCountPolynomial (orthogonalProjectionPMF K hKsymm)) :=
  noUpperHalfPlaneRoots_totalCountPolynomial
    (strongRayleighRealPolynomial_orthogonalProjectionPMF K hKsymm hKidem)

/-- Chernoff upper tail for the actual canonical projection law. Although its
cardinality is deterministic, this is the same general statement used for
varying-rank contractions and is useful in uniformly assembled arguments. -/
theorem measureReal_centered_totalCount_ge_le_exp_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (orthogonalProjectionPMF K hKsymm).toMeasure.real
      {s | ε ≤ (s.card : ℝ) -
        totalCountMean (orthogonalProjectionPMF K hKsymm)} ≤
      Real.exp (totalCountMean (orthogonalProjectionPMF K hKsymm) *
        (Real.exp u - 1 - u) - u * ε) :=
  measureReal_centered_totalCount_ge_le_exp
    (strongRayleighRealPolynomial_orthogonalProjectionPMF K hKsymm hKidem) hu ε

/-- Two-sided Chernoff tail for the actual canonical projection law. -/
theorem measureReal_abs_centered_totalCount_le_exp_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 ≤ ε) :
    (orthogonalProjectionPMF K hKsymm).toMeasure.real
      {s | ε ≤ |(s.card : ℝ) - totalCountMean (orthogonalProjectionPMF K hKsymm)|} ≤
      Real.exp (totalCountMean (orthogonalProjectionPMF K hKsymm) *
        (Real.exp u - 1 - u) - u * ε) +
      Real.exp (totalCountMean (orthogonalProjectionPMF K hKsymm) *
        (Real.exp (-u) - 1 + u) - u * ε) :=
  measureReal_abs_centered_totalCount_le_exp
    (strongRayleighRealPolynomial_orthogonalProjectionPMF K hKsymm hKidem) hu hε

/-- Chernoff upper tail for the canonical varying-rank contraction law. -/
theorem measureReal_centered_totalCount_ge_le_exp_contractionPMF
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (contractionPMF K hK hK1).toMeasure.real
      {s | ε ≤ (s.card : ℝ) - totalCountMean (contractionPMF K hK hK1)} ≤
      Real.exp (totalCountMean (contractionPMF K hK hK1) *
        (Real.exp u - 1 - u) - u * ε) :=
  measureReal_centered_totalCount_ge_le_exp
    (strongRayleighRealPolynomial_contractionPMF K hK hK1) hu ε

/-- The total count of a fixed-rank projection law is supported at its rank. -/
lemma totalCountPMF_apply_orthogonalProjection_of_ne
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    (n : ℕ) (hn : n ≠ (projectionOneEigenindices K hKsymm).card) :
    totalCountPMF (orthogonalProjectionPMF K hKsymm) n = 0 := by
  classical
  rw [totalCountPMF, PMF.map_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro s
  by_cases hns : n = s.card
  · subst n
    have hs : s.card ≠ (projectionOneEigenindices K hKsymm).card := hn
    rw [if_pos rfl, orthogonalProjectionPMF_apply_of_card_ne (K := K) hKsymm s hs]
  · simp [hns]

/-- The cardinality pushforward of a fixed-rank projection law is exactly the
point mass at its rank. -/
theorem totalCountPMF_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    totalCountPMF (orthogonalProjectionPMF K hKsymm) =
      PMF.pure (projectionOneEigenindices K hKsymm).card := by
  classical
  apply PMF.ext
  intro n
  by_cases hn : n = (projectionOneEigenindices K hKsymm).card
  · subst n
    rw [PMF.pure_apply, if_pos rfl]
    calc
      totalCountPMF (orthogonalProjectionPMF K hKsymm)
          (projectionOneEigenindices K hKsymm).card =
          ∑' n, totalCountPMF (orthogonalProjectionPMF K hKsymm) n := by
        symm
        apply tsum_eq_single
        intro n hn
        exact totalCountPMF_apply_orthogonalProjection_of_ne K hKsymm hKidem n hn
      _ = 1 := (totalCountPMF (orthogonalProjectionPMF K hKsymm)).tsum_coe
  · rw [totalCountPMF_apply_orthogonalProjection_of_ne K hKsymm hKidem n hn]
    simp [PMF.pure_apply, hn]

end LargestTypicalDegrees.Concentration.Phase6
