/-
Every finite real symmetric idempotent matrix has a canonical determinantal
configuration law.  The spectral theorem supplies an orthonormal range factor;
the factored-projection construction supplies the rest.
-/
import GeneralFactoredProjectionLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_of_transpose_eq_self {K : Matrix ι ι ℝ} (hK : Kᵀ = K) :
    K.IsHermitian := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK

/-- Eigenvalues of a real symmetric idempotent matrix are zero or one. -/
lemma eigenvalues_eq_zero_or_one_of_projection
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hKidem : K * K = K) (i : ι) :
    (isHermitian_of_transpose_eq_self hKsymm).eigenvalues i = 0 ∨
      (isHermitian_of_transpose_eq_self hKsymm).eigenvalues i = 1 := by
  let hH := isHermitian_of_transpose_eq_self hKsymm
  let v := ⇑(hH.eigenvectorBasis i)
  let a := hH.eigenvalues i
  have hv : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have heig : K *ᵥ v = a • v := hH.mulVec_eigenvectorBasis i
  have h := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ v) hKidem
  rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig] at h
  have hsq : a ^ 2 • v = a • v := by
    simpa only [pow_two, smul_smul] using h
  have hz : (a ^ 2 - a) • v = 0 := by
    rw [sub_smul, hsq, sub_self]
  have ha : a ^ 2 - a = 0 := (smul_eq_zero.mp hz).resolve_right hv
  have hfac : a * (a - 1) = 0 := by
    rw [← ha]
    ring
  rcases mul_eq_zero.mp hfac with ha0 | ha1
  · exact Or.inl ha0
  · exact Or.inr (sub_eq_zero.mp ha1)

/-- The eigenvalue-one indices of a real symmetric matrix. -/
noncomputable def projectionOneEigenindices
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) : Finset ι :=
  univ.filter fun i => (isHermitian_of_transpose_eq_self hKsymm).eigenvalues i = 1

/-- The eigenvectors spanning the range of a real symmetric idempotent. -/
noncomputable def projectionSpectralFactor
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) :
    Matrix ι (projectionOneEigenindices K hKsymm) ℝ :=
  ((isHermitian_of_transpose_eq_self hKsymm).eigenvectorUnitary :
    Matrix ι ι ℝ).submatrix id Subtype.val

lemma projectionSpectralFactor_gram
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) :
    (projectionSpectralFactor K hKsymm)ᵀ * projectionSpectralFactor K hKsymm = 1 := by
  let hH := isHermitian_of_transpose_eq_self hKsymm
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU : (star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) * U = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  change Uᵀ * U = 1 at hU
  change Uᵀ.submatrix Subtype.val (Equiv.refl ι) *
    U.submatrix (Equiv.refl ι) Subtype.val = 1
  rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl ι), hU]
  exact Matrix.submatrix_one _ Subtype.val_injective

/-- Entrywise real spectral expansion of a Hermitian matrix. -/
lemma isHermitian_apply_eq_sum_eigenvalues
    (K : Matrix ι ι ℝ) (hH : K.IsHermitian) (i j : ι) :
    K i j = ∑ k, (hH.eigenvectorUnitary : Matrix ι ι ℝ) i k *
      hH.eigenvalues k * (hH.eigenvectorUnitary : Matrix ι ι ℝ) j k := by
  classical
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp [Matrix.mul_apply, Matrix.diagonal]

/-- The spectral factor really is a factor of the projection. -/
lemma projectionSpectralFactor_mul
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    projectionSpectralFactor K hKsymm * (projectionSpectralFactor K hKsymm)ᵀ = K := by
  let hH := isHermitian_of_transpose_eq_self hKsymm
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  ext i j
  calc
    (projectionSpectralFactor K hKsymm * (projectionSpectralFactor K hKsymm)ᵀ) i j =
        ∑ k : projectionOneEigenindices K hKsymm, U i k * U j k := by
      simp [projectionSpectralFactor, U, Matrix.mul_apply]
    _ = ∑ k ∈ projectionOneEigenindices K hKsymm, U i k * U j k :=
      Finset.sum_coe_sort (projectionOneEigenindices K hKsymm) (fun k => U i k * U j k)
    _ = ∑ k, U i k * hH.eigenvalues k * U j k := by
      unfold projectionOneEigenindices
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hEval : hH.eigenvalues k = 1
      · simp [hEval]
      · have h0 : hH.eigenvalues k = 0 :=
          (eigenvalues_eq_zero_or_one_of_projection hKsymm hKidem k).resolve_right hEval
        simp [h0]
    _ = K i j := (isHermitian_apply_eq_sum_eigenvalues K hH i j).symm

/-- The canonical determinantal configuration law of an arbitrary finite real
symmetric matrix, supported by its eigenvalue-one range.  Idempotence is used
in the theorems identifying its kernel with `K`. -/
noncomputable def orthogonalProjectionPMF
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) : PMF (Finset ι) :=
  factoredProjectionPMF (projectionSpectralFactor K hKsymm)
    (projectionSpectralFactor_gram K hKsymm)

/-- **Canonical determinantal law of every finite real orthogonal projection.** -/
theorem hasProjectionGenerating_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    HasProjectionGenerating (orthogonalProjectionPMF K hKsymm) K := by
  have h := hasProjectionGenerating_factoredProjection
    (projectionSpectralFactor K hKsymm) (projectionSpectralFactor_gram K hKsymm)
  rw [projectionSpectralFactor_mul hKsymm hKidem] at h
  exact h

/-- Every required-site probability is the principal minor of the original
orthogonal projection matrix. -/
theorem pmfMeasureReal_required_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (A : Finset ι) :
    (orthogonalProjectionPMF K hKsymm).toMeasure.real {s | A ⊆ s} =
      principalMinor K A := by
  have h := pmfMeasureReal_required_factoredProjection
    (projectionSpectralFactor K hKsymm) (projectionSpectralFactor_gram K hKsymm) A
  rw [projectionSpectralFactor_mul hKsymm hKidem] at h
  exact h

/-- Mixed required/avoided probabilities of the canonical law. -/
theorem pmfMeasureReal_mixed_orthogonalProjection
    (K : Matrix ι ι ℝ) (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {A B : Finset ι} (hAB : Disjoint A B) :
    (orthogonalProjectionPMF K hKsymm).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix K A B).det :=
  pmfMeasureReal_mixed_eq_det
    (hasProjectionGenerating_orthogonalProjection K hKsymm hKidem) hAB

/-- The number of eigenvalue-one indices is the real trace of the projection. -/
lemma card_projectionOneEigenindices_eq_trace
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    ((projectionOneEigenindices K hKsymm).card : ℝ) = K.trace := by
  let hH := isHermitian_of_transpose_eq_self hKsymm
  calc
    ((projectionOneEigenindices K hKsymm).card : ℝ) =
        ∑ i ∈ projectionOneEigenindices K hKsymm, (1 : ℝ) := by simp
    _ = ∑ i, hH.eigenvalues i := by
      unfold projectionOneEigenindices
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hEval : hH.eigenvalues i = 1
      · simp [hEval]
      · have h0 : hH.eigenvalues i = 0 :=
          (eigenvalues_eq_zero_or_one_of_projection hKsymm hKidem i).resolve_right hEval
        simp [h0]
    _ = K.trace := hH.trace_eq_sum_eigenvalues.symm

/-- Exact mass of a rank-cardinality configuration under the canonical law. -/
theorem orthogonalProjectionPMF_apply_of_card
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hKidem : K * K = K)
    (S : Finset ι) (hS : S.card = (projectionOneEigenindices K hKsymm).card) :
    orthogonalProjectionPMF K hKsymm S = ENNReal.ofReal (principalMinor K S) := by
  have h := factoredProjectionPMF_apply_of_card
    (projectionSpectralFactor K hKsymm) (projectionSpectralFactor_gram K hKsymm) S
      (by simpa using hS)
  rw [projectionSpectralFactor_mul hKsymm hKidem] at h
  exact h

/-- The canonical projection law assigns zero mass to every cardinality other
than the rank (the number of eigenvalue-one indices). -/
lemma orthogonalProjectionPMF_apply_of_card_ne
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K)
    (S : Finset ι) (hS : S.card ≠ (projectionOneEigenindices K hKsymm).card) :
    orthogonalProjectionPMF K hKsymm S = 0 := by
  classical
  let B := projectionSpectralFactor K hKsymm
  let hB := projectionSpectralFactor_gram K hKsymm
  let e := finSiteEquiv ι
  rw [orthogonalProjectionPMF, factoredProjectionPMF, PMF.map_apply]
  rw [ENNReal.tsum_eq_zero]
  intro T
  by_cases h : S = T.map e.toEmbedding
  · rw [if_pos h]
    apply finFactoredProjectionPMF_apply_of_card_ne
    intro hcard
    apply hS
    rw [h, Finset.card_map, hcard, Fintype.card_coe]
  · simp [e, h]

end LargestTypicalDegrees.Concentration
