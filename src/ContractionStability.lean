/-
Strong-Rayleigh stability for finite real symmetric contractions.

The proof is direct linear algebra, and is used through the accepted
`HasProjectionGenerating` interface. In particular it applies both to the
canonical fixed-rank orthogonal-projection laws and to varying-rank
contraction laws. This file does not assert the separate stochastic covering
theorem.
-/
import ContractionDeterminantalLaw

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate ComplexOrder
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix viewed as a complex matrix (local name, avoiding the
Phase-3 strong-Rayleigh namespace collision). -/
noncomputable def contractionComplexMatrix (K : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  K.map Complex.ofRealHom

/-- Real multivariate generating polynomial of a finite configuration law. -/
noncomputable def configurationPolynomial (p : PMF (Finset ι)) : MvPolynomial ι ℝ :=
  ∑ s : Finset ι, MvPolynomial.C (configurationWeight p s) *
    ∏ i ∈ s, MvPolynomial.X i

/-- Real polynomial whose complex evaluations are projection tilts. -/
noncomputable def contractionGeneratingPolynomial (K : Matrix ι ι ℝ) :
    MvPolynomial ι ℝ :=
  (1 + Matrix.diagonal (fun i => MvPolynomial.X i - 1) *
    K.map (fun x : ℝ => MvPolynomial.C x)).det

/-- Strong Rayleigh for a real multivariate polynomial: no zero when every
variable lies in the open upper half-plane. -/
def StrongRayleighRealPolynomial {α : Type*} (p : MvPolynomial α ℝ) : Prop :=
  ∀ z : α → ℂ, (∀ i, 0 < (z i).im) →
    MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

@[simp] lemma eval_configurationPolynomial (p : PMF (Finset ι)) (z : ι → ℝ) :
    MvPolynomial.eval z (configurationPolynomial p) = configurationGenerating p z := by
  simp [configurationPolynomial, configurationGenerating]

@[simp] lemma eval_contractionGeneratingPolynomial (K : Matrix ι ι ℝ) (z : ι → ℝ) :
    MvPolynomial.eval z (contractionGeneratingPolynomial K) =
      (realProjectionTilt K z).det := by
  unfold contractionGeneratingPolynomial realProjectionTilt
  rw [(MvPolynomial.eval z).map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij]

/-- The accepted real generating-determinant interface identifies the exact
configuration polynomial, including all of its complex evaluations. -/
theorem configurationPolynomial_eq_contractionGeneratingPolynomial
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K) :
    configurationPolynomial p = contractionGeneratingPolynomial K := by
  apply MvPolynomial.funext
  intro z
  rw [eval_configurationPolynomial, eval_contractionGeneratingPolynomial, hgen]

/-- The complex projection tilt used in the stability proof. -/
noncomputable def contractionComplexTilt (K : Matrix ι ι ℝ) (z : ι → ℂ) :
    Matrix ι ι ℂ :=
  1 + Matrix.diagonal (fun i => z i - 1) * contractionComplexMatrix K

@[simp] lemma eval₂_contractionGeneratingPolynomial (K : Matrix ι ι ℝ) (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (contractionGeneratingPolynomial K) =
      (contractionComplexTilt K z).det := by
  unfold contractionGeneratingPolynomial contractionComplexTilt contractionComplexMatrix
  change (MvPolynomial.eval₂Hom Complex.ofRealHom z)
    ((1 + Matrix.diagonal (fun i => MvPolynomial.X i - 1) *
      K.map (fun x : ℝ => MvPolynomial.C x)).det) = _
  rw [(MvPolynomial.eval₂Hom Complex.ofRealHom z).map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [RingHom.mapMatrix_apply, MvPolynomial.coe_eval₂Hom, hij]

omit [Fintype ι] [DecidableEq ι] in
lemma contractionComplexMatrix_conjTranspose {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) : (contractionComplexMatrix K)ᴴ = contractionComplexMatrix K := by
  have hs := hK.isHermitian
  have hmap := hs.map (fun x : ℝ => (x : ℂ)) (by
    intro x
    simp)
  exact hmap

/-- The real-to-complex map preserves positive semidefiniteness. We use a
real C*-square-root factorization, rather than comparing two spectral
decompositions. -/
lemma posSemidef_contractionComplexMatrix {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) : (contractionComplexMatrix K).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  let C := B.map Complex.ofRealHom
  have hC : (Bᴴ * B).map Complex.ofRealHom = Cᴴ * C := by
    rw [Matrix.map_mul]
    congr 1
    exact Matrix.conjTranspose_map Complex.ofRealHom (by intro x; simp)
  have hmap : contractionComplexMatrix K = Cᴴ * C := by
    rw [contractionComplexMatrix, hB, Matrix.star_eq_conjTranspose]
    exact hC
  rw [hmap]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- The product `K(I-K)` of a symmetric contraction is positive semidefinite. -/
lemma posSemidef_mul_one_sub_of_contraction {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    (K * (1 - K)).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  apply Commute.mul_nonneg hK.nonneg hK1.nonneg
  exact (Commute.one_left K).sub_left (Commute.refl K) |>.symm

/-- Alternate tilt formula: `v` is split into its `K`-image and residual. -/
lemma contractionComplexTilt_mulVec_eq (K : Matrix ι ι ℝ) (z : ι → ℂ) (v : ι → ℂ) :
    contractionComplexTilt K z *ᵥ v =
      v - contractionComplexMatrix K *ᵥ v +
        Matrix.diagonal z *ᵥ (contractionComplexMatrix K *ᵥ v) := by
  have hdiag : Matrix.diagonal (fun i => z i - 1) = Matrix.diagonal z - 1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  unfold contractionComplexTilt
  rw [hdiag]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- Kernel vectors of a contraction tilt vanish in the open upper
half-plane. -/
theorem eq_zero_of_contractionComplexTilt_mulVec_eq_zero {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (z : ι → ℂ)
    (hz : ∀ i, 0 < (z i).im) {v : ι → ℂ}
    (hv : contractionComplexTilt K z *ᵥ v = 0) : v = 0 := by
  let Kc := contractionComplexMatrix K
  let A : Matrix ι ι ℝ := K * (1 - K)
  let Ac := contractionComplexMatrix A
  let y := Kc *ᵥ v
  have hherm : Kcᴴ = Kc := contractionComplexMatrix_conjTranspose hK
  have hA : Ac.PosSemidef :=
    posSemidef_contractionComplexMatrix (posSemidef_mul_one_sub_of_contraction hK hK1)
  have hAc : Ac = Kc * (1 - Kc) := by
    dsimp [Ac, A, Kc, contractionComplexMatrix]
    rw [Matrix.map_mul]
    congr 2
    rw [Matrix.map_sub Complex.ofRealHom (by intro a b; simp)]
    simp
  have hsplit : contractionComplexTilt K z *ᵥ v =
      (v - y) + Matrix.diagonal z *ᵥ y := by
    exact contractionComplexTilt_mulVec_eq K z v
  have hquad : star y ⬝ᵥ (v - y) = star v ⬝ᵥ (Ac *ᵥ v) := by
    calc
      star y ⬝ᵥ (v - y) = star y ⬝ᵥ ((1 - Kc) *ᵥ v) := by
        congr 1
        dsimp [y]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = (star v ᵥ* Kcᴴ) ⬝ᵥ ((1 - Kc) *ᵥ v) := by
        dsimp [y]
        rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((Kcᴴ * (1 - Kc)) *ᵥ v) := by
        simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star v ⬝ᵥ (Ac *ᵥ v) := by rw [hherm, hAc]
  have hinner : (star v ⬝ᵥ (Ac *ᵥ v)) +
      star y ⬝ᵥ (Matrix.diagonal z *ᵥ y) = 0 := by
    have hzero := congrArg (fun w : ι → ℂ => star y ⬝ᵥ w) hv
    rw [hsplit, dotProduct_add, hquad, dotProduct_zero] at hzero
    exact hzero
  have hAnonneg : 0 ≤ star v ⬝ᵥ (Ac *ᵥ v) := hA.dotProduct_mulVec_nonneg v
  have hAim : (star v ⬝ᵥ (Ac *ᵥ v)).im = 0 := (Complex.nonneg_iff.mp hAnonneg).2.symm
  have hterm (i : ι) :
      (star (y i) * (z i * y i)).im = (z i).im * Complex.normSq (y i) := by
    rw [show star (y i) * (z i * y i) = z i * (star (y i) * y i) by ring]
    have hn : star (y i) * y i = (Complex.normSq (y i) : ℂ) := by
      simpa only [Complex.star_def] using
        (Complex.normSq_eq_conj_mul_self (z := y i)).symm
    rw [hn]
    simp [Complex.mul_im]
  have hsum : (∑ i, (z i).im * Complex.normSq (y i)) = 0 := by
    have hi := congrArg Complex.im hinner
    rw [Complex.add_im, hAim, zero_add] at hi
    simpa only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal,
      Complex.im_sum, hterm, Complex.zero_im] using hi
  have hy : y = 0 := by
    by_contra hy
    have hpos : 0 < ∑ i, (z i).im * Complex.normSq (y i) := by
      apply Finset.sum_pos'
      · intro i hi
        exact mul_nonneg (hz i).le (Complex.normSq_nonneg _)
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
        exact ⟨i, Finset.mem_univ i,
          mul_pos (hz i) (Complex.normSq_pos.mpr (by simpa using hi))⟩
    exact (ne_of_gt hpos) hsum
  rw [hsplit, hy, Matrix.mulVec_zero, add_zero, sub_eq_zero] at hv
  exact hv

/-- Every contraction tilt determinant is nonzero in the open upper
half-plane. -/
theorem det_contractionComplexTilt_ne_zero {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (z : ι → ℂ)
    (hz : ∀ i, 0 < (z i).im) : (contractionComplexTilt K z).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (eq_zero_of_contractionComplexTilt_mulVec_eq_zero hK hK1 z hz hv)

/-- Strong-Rayleigh stability of every real symmetric contraction determinant. -/
theorem strongRayleighRealPolynomial_contraction {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    StrongRayleighRealPolynomial (contractionGeneratingPolynomial K) := by
  intro z hz
  rw [eval₂_contractionGeneratingPolynomial]
  exact det_contractionComplexTilt_ne_zero hK hK1 z hz

/-- Strong-Rayleigh property of the actual configuration polynomial for any
law with the accepted contraction generating determinant. -/
theorem strongRayleighRealPolynomial_configuration_of_contraction
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    StrongRayleighRealPolynomial (configurationPolynomial p) := by
  rw [configurationPolynomial_eq_contractionGeneratingPolynomial hgen]
  exact strongRayleighRealPolynomial_contraction hK hK1

/-- The canonical finite contraction law is strong Rayleigh. -/
theorem strongRayleighRealPolynomial_contractionPMF
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    StrongRayleighRealPolynomial (configurationPolynomial (contractionPMF K hK hK1)) :=
  strongRayleighRealPolynomial_configuration_of_contraction
    (hasProjectionGenerating_contraction K hK hK1) hK hK1

end LargestTypicalDegrees.Concentration.Phase6
