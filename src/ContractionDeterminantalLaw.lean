/-
Canonical determinantal probability law of every finite real symmetric
contraction.  The spectral decomposition turns the matrix into a diagonal
contraction, and `bernoulliProjectionMixturePMF` supplies the varying-cardinality
law.  Eigenvalues zero and one need no special treatment.
-/
import BernoulliProjectionMixture
import OrthogonalProjectionLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full orthonormal eigenvector matrix of a positive-semidefinite matrix. -/
noncomputable def positiveSpectralFactor (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    Matrix ι ι ℝ := hK.isHermitian.eigenvectorUnitary

lemma positiveSpectralFactor_gram (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (positiveSpectralFactor K hK)ᵀ * positiveSpectralFactor K hK = 1 := by
  let hH := hK.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU : (star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) * U = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  change Uᵀ * U = 1 at hU
  exact hU

lemma positiveSpectralFactor_reconstruction (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    positiveSpectralFactor K hK * Matrix.diagonal hK.isHermitian.eigenvalues *
      (positiveSpectralFactor K hK)ᵀ = K := by
  let hH := hK.isHermitian
  ext i j
  calc
    (positiveSpectralFactor K hK * Matrix.diagonal hK.isHermitian.eigenvalues *
        (positiveSpectralFactor K hK)ᵀ) i j =
        ∑ k, (hH.eigenvectorUnitary : Matrix ι ι ℝ) i k * hH.eigenvalues k *
          (hH.eigenvectorUnitary : Matrix ι ι ℝ) j k := by
      simp [positiveSpectralFactor, Matrix.mul_apply, Matrix.diagonal]
    _ = K i j := (isHermitian_apply_eq_sum_eigenvalues K hH i j).symm

/-- Upper eigenvalue bound from positivity of the complementary matrix. -/
lemma eigenvalues_le_one_of_one_sub_posSemidef {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (i : ι) :
    hK.isHermitian.eigenvalues i ≤ 1 := by
  let hH := hK.isHermitian
  let v : ι → ℝ := (hH.eigenvectorBasis i).ofLp
  have heig : K *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hsum : ∑ j, v j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
  have hp := hK1.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub, dotProduct_smul] at hp
  have hvv : v ⬝ᵥ v = 1 := by
    simpa only [dotProduct, pow_two] using hsum
  simp only [star_trivial, hvv, smul_eq_mul, mul_one] at hp
  linarith

/-- A real symmetric contraction in the positive-semidefinite order. -/
def IsRealSymmetricContraction (K : Matrix ι ι ℝ) : Prop :=
  K.PosSemidef ∧ (1 - K).PosSemidef

/-- **Canonical varying-cardinality determinantal law of a finite contraction.**
No idempotence, invertibility, or strict-contractivity hypothesis is used. -/
noncomputable def contractionPMF (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hK1 : (1 - K).PosSemidef) : PMF (Finset ι) :=
  bernoulliProjectionMixturePMF (positiveSpectralFactor K hK)
    (positiveSpectralFactor_gram K hK) hK.isHermitian.eigenvalues
    hK.eigenvalues_nonneg (eigenvalues_le_one_of_one_sub_posSemidef hK hK1)

/-- **Generating determinant of every finite real symmetric contraction.** -/
theorem hasProjectionGenerating_contraction (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    HasProjectionGenerating (contractionPMF K hK hK1) K := by
  have h := hasProjectionGenerating_bernoulliProjectionMixture
    (positiveSpectralFactor K hK) (positiveSpectralFactor_gram K hK)
    hK.isHermitian.eigenvalues hK.eigenvalues_nonneg
    (eigenvalues_le_one_of_one_sub_posSemidef hK hK1)
  rw [positiveSpectralFactor_reconstruction K hK] at h
  exact h

/-- Required-site probabilities are principal minors of the original kernel. -/
theorem pmfMeasureReal_required_contraction (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)] (A : Finset ι) :
    (contractionPMF K hK hK1).toMeasure.real {s | A ⊆ s} = principalMinor K A :=
  pmfMeasureReal_required_eq_principalMinor (hasProjectionGenerating_contraction K hK hK1) A

/-- Mixed required/avoided probabilities for the original contraction kernel. -/
theorem pmfMeasureReal_mixed_contraction (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {A B : Finset ι} (hAB : Disjoint A B) :
    (contractionPMF K hK hK1).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix K A B).det :=
  pmfMeasureReal_mixed_eq_det (hasProjectionGenerating_contraction K hK hK1) hAB


end LargestTypicalDegrees.Concentration
