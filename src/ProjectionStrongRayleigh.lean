/-
Strong-Rayleigh stability of the generating determinant of a finite real
orthogonal projection.  The proof is self-contained linear algebra: if a
vector is in the kernel, its projection and residual are orthogonal.  Taking
imaginary parts in the upper half-plane forces both pieces to vanish.
-/
import StrongRayleigh

open scoped BigOperators Topology ComplexConjugate Matrix
open Finset

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix, viewed as a complex matrix. -/
noncomputable def complexMatrix (K : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  K.map Complex.ofRealHom

/-- The matrix whose determinant is evaluated at a point of `ℂ^ι`. -/
noncomputable def projectionTilt (K : Matrix ι ι ℝ) (z : ι → ℂ) : Matrix ι ι ℂ :=
  1 + Matrix.diagonal (fun i => z i - 1) * complexMatrix K

/-- The multivariate generating determinant `det(1 + diag(X-1)K)`. -/
noncomputable def projectionGeneratingPolynomial (K : Matrix ι ι ℝ) :
    MvPolynomial ι ℂ :=
  (1 + Matrix.diagonal (fun i => MvPolynomial.X i - 1) *
    K.map (fun x : ℝ => MvPolynomial.C (x : ℂ))).det

@[simp] lemma eval_projectionGeneratingPolynomial (K : Matrix ι ι ℝ) (z : ι → ℂ) :
    MvPolynomial.eval z (projectionGeneratingPolynomial K) = (projectionTilt K z).det := by
  unfold projectionGeneratingPolynomial projectionTilt complexMatrix
  rw [(MvPolynomial.eval z).map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [RingHom.mapMatrix_apply, hij]

lemma projectionTilt_eq (K : Matrix ι ι ℝ) (z : ι → ℂ) :
    projectionTilt K z = Matrix.diagonal z * complexMatrix K + (1 - complexMatrix K) := by
  unfold projectionTilt
  have hd : Matrix.diagonal (fun i => z i - 1) = Matrix.diagonal z - 1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rw [hd]
  noncomm_ring

omit [Fintype ι] [DecidableEq ι] in
lemma complexMatrix_conjTranspose {K : Matrix ι ι ℝ} (hK : Kᵀ = K) :
    (complexMatrix K)ᴴ = complexMatrix K := by
  ext i j
  have hij : K i j = K j i := by
    have h := congrFun (congrFun hK j) i
    exact h
  simpa [complexMatrix, Matrix.conjTranspose_apply] using
    congrArg (fun x : ℝ => (x : ℂ)) hij.symm

omit [DecidableEq ι] in
lemma complexMatrix_mul_self {K : Matrix ι ι ℝ} (hK : K * K = K) :
    complexMatrix K * complexMatrix K = complexMatrix K := by
  unfold complexMatrix
  rw [← Matrix.map_mul, hK]

/-- Kernel vectors of the projection tilt vanish in the open upper
half-plane. -/
theorem eq_zero_of_projectionTilt_mulVec_eq_zero {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) (z : ι → ℂ)
    (hz : ∀ i, 0 < (z i).im) {v : ι → ℂ}
    (hv : projectionTilt K z *ᵥ v = 0) : v = 0 := by
  let Kc := complexMatrix K
  have hherm : Kcᴴ = Kc := complexMatrix_conjTranspose hKsymm
  have hidem : Kc * Kc = Kc := complexMatrix_mul_self hKidem
  let y := Kc *ᵥ v
  let w := v - y
  have hKw : Kc *ᵥ w = 0 := by
    calc
      Kc *ᵥ w = Kc *ᵥ v - Kc *ᵥ (Kc *ᵥ v) := by
        dsimp [w, y]
        rw [Matrix.mulVec_sub]
      _ = Kc *ᵥ v - (Kc * Kc) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hidem, sub_self]
  have hsplit : projectionTilt K z *ᵥ v = Matrix.diagonal z *ᵥ y + w := by
    rw [projectionTilt_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    rfl
  have hDy : Matrix.diagonal z *ᵥ y + w = 0 := by
    rw [← hsplit]
    exact hv
  have hw : w = -(Matrix.diagonal z *ᵥ y) :=
    eq_neg_of_add_eq_zero_right hDy
  have hyw : star y ⬝ᵥ w = 0 := by
    calc
      star y ⬝ᵥ w = (star v ᵥ* Kcᴴ) ⬝ᵥ w := by
        change star (Kc *ᵥ v) ⬝ᵥ w = _
        rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Kcᴴ *ᵥ w) := (Matrix.dotProduct_mulVec (star v) Kcᴴ w).symm
      _ = 0 := by rw [hherm, hKw, dotProduct_zero]
  have hinner : star y ⬝ᵥ (Matrix.diagonal z *ᵥ y) = 0 := by
    have h := hyw
    rw [hw, dotProduct_neg, neg_eq_zero] at h
    exact h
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
  have hw0 : w = 0 := by
    rw [hy] at hDy
    simpa using hDy
  calc
    v = y + w := by dsimp [w]; abel
    _ = 0 := by rw [hy, hw0, add_zero]

/-- The projection generating determinant has no zero when every coordinate
has positive imaginary part. -/
theorem det_projectionTilt_ne_zero {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) (z : ι → ℂ)
    (hz : ∀ i, 0 < (z i).im) : (projectionTilt K z).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (eq_zero_of_projectionTilt_mulVec_eq_zero hKsymm hKidem z hz hv)

/-- **Finite determinantal projection measures are strong Rayleigh**, at the
level of their generating determinants. -/
theorem strongRayleighPolynomial_projection {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) :
    StrongRayleighPolynomial (projectionGeneratingPolynomial K) := by
  intro z hz
  rw [eval_projectionGeneratingPolynomial]
  exact det_projectionTilt_ne_zero hKsymm hKidem z hz

end LargestTypicalDegrees.Concentration
