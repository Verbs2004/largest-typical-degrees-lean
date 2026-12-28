/-
Finite skew-symmetric resolvents are contractions.
-/
import BooFullResolvent

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `L` is real skew-symmetric and `K = L (1 + L)⁻¹`, then both
`1 - K Kᵀ` and `1 - Kᵀ K` equal the same positive-definite inverse. -/
theorem skewResolvent_one_sub_products (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) :
    let K := L * (1 + L)⁻¹
    1 - K * Kᵀ = ((1 + L) * (1 + L)ᵀ)⁻¹ ∧
      1 - Kᵀ * K = ((1 + L) * (1 + L)ᵀ)⁻¹ := by
  let A : Matrix ι ι ℝ := 1 + L
  let B : Matrix ι ι ℝ := Aᵀ
  have hAB : A * B = 1 + L * Lᵀ := by
    dsimp [A, B]
    simp only [Matrix.transpose_add, Matrix.transpose_one, hL]
    noncomm_ring
  have hP : (A * B).PosDef := by
    rw [hAB]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  have hprod : 0 < A.det * A.det := by
    simpa only [Matrix.det_mul, B, Matrix.det_transpose] using hP.det_pos
  have hdet : A.det ≠ 0 := by
    intro h
    rw [h] at hprod
    simp at hprod
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hdet)
  have hB : IsUnit B := by
    apply (Matrix.isUnit_iff_isUnit_det B).2
    dsimp [B]
    exact Matrix.isUnit_det_transpose A ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  have hcommA : Commute L A := by
    change L * A = A * L
    dsimp [A]
    noncomm_ring
  have hcommB : Commute L B := by
    change L * B = B * L
    dsimp [A, B]
    simp only [Matrix.transpose_add, Matrix.transpose_one, hL]
    noncomm_ring
  letI := hA.invertible
  letI := hB.invertible
  have hinvA : L * A⁻¹ = A⁻¹ * L := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hcommA.invOf_right.eq
  have hinvB : L * B⁻¹ = B⁻¹ * L := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hcommB.invOf_right.eq
  have hABcomm : Commute A B := by
    change A * B = B * A
    dsimp [A, B]
    simp only [Matrix.transpose_add, Matrix.transpose_one, hL]
    noncomm_ring
  have hinvAB : A⁻¹ * B⁻¹ = (A * B)⁻¹ := by
    rw [hABcomm.eq, ← Matrix.mul_inv_rev]
  change (1 - (L * A⁻¹) * (L * A⁻¹)ᵀ = (A * B)⁻¹ ∧
    1 - (L * A⁻¹)ᵀ * (L * A⁻¹) = (A * B)⁻¹)
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hL]
  have hKK : (L * A⁻¹) * (B⁻¹ * -L) = -(L * L * (A * B)⁻¹) := by
    rw [show B⁻¹ * -L = -(B⁻¹ * L) by noncomm_ring, ← hinvB]
    calc
      (L * A⁻¹) * -(L * B⁻¹) = -(L * A⁻¹ * (L * B⁻¹)) := by noncomm_ring
      _ = -(L * L * (A⁻¹ * B⁻¹)) := by
        congr 1
        calc
          L * A⁻¹ * (L * B⁻¹) = L * (A⁻¹ * L) * B⁻¹ := by noncomm_ring
          _ = L * (L * A⁻¹) * B⁻¹ := by rw [hinvA]
          _ = L * L * (A⁻¹ * B⁻¹) := by noncomm_ring
      _ = -(L * L * (A * B)⁻¹) := by rw [hinvAB]
  have hKT : (B⁻¹ * -L) * (L * A⁻¹) = -(L * L * (A * B)⁻¹) := by
    rw [show B⁻¹ * -L = -(B⁻¹ * L) by noncomm_ring, ← hinvB]
    calc
      -(L * B⁻¹) * (L * A⁻¹) = -(L * B⁻¹ * (L * A⁻¹)) := by noncomm_ring
      _ = -(L * L * (B⁻¹ * A⁻¹)) := by
        congr 1
        calc
          L * B⁻¹ * (L * A⁻¹) = L * (B⁻¹ * L) * A⁻¹ := by noncomm_ring
          _ = L * (L * B⁻¹) * A⁻¹ := by rw [← hinvB]
          _ = L * L * (B⁻¹ * A⁻¹) := by noncomm_ring
      _ = -(L * L * (A * B)⁻¹) := by rw [Matrix.mul_inv_rev]
  have hinvP : (A * B)⁻¹ * (A * B) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit)
  constructor
  · rw [hKK]
    simp only [sub_neg_eq_add]
    letI := hP.isUnit.invertible
    apply (Matrix.mul_left_injective_of_invertible (A * B)).eq_iff.mp
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (L * L), hinvP,
      Matrix.mul_one, hAB, hL]
    noncomm_ring
  · rw [hKT]
    simp only [sub_neg_eq_add]
    letI := hP.isUnit.invertible
    apply (Matrix.mul_left_injective_of_invertible (A * B)).eq_iff.mp
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (L * L), hinvP,
      Matrix.mul_one, hAB, hL]
    noncomm_ring

/-- Positive semidefiniteness of the two defect matrices of a skew resolvent. -/
theorem skewResolvent_posSemidef_defects (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) :
    (1 - (L * (1 + L)⁻¹) * (L * (1 + L)⁻¹)ᵀ).PosSemidef ∧
      (1 - (L * (1 + L)⁻¹)ᵀ * (L * (1 + L)⁻¹)).PosSemidef := by
  have h := skewResolvent_one_sub_products L hL
  dsimp only at h
  rw [h.1, h.2]
  have hP : ((1 + L) * (1 + L)ᵀ).PosDef := by
    rw [show (1 + L) * (1 + L)ᵀ = 1 + L * Lᵀ by
      simp only [Matrix.transpose_add, Matrix.transpose_one, hL]
      noncomm_ring]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  exact ⟨hP.posSemidef.inv, hP.posSemidef.inv⟩

/-- Every row of a finite skew resolvent has squared `ℓ²` norm at most one. -/
theorem skewResolvent_row_sq_sum_le_one (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) (i : ι) :
    ∑ k, (L * (1 + L)⁻¹) i k ^ 2 ≤ 1 := by
  let K : Matrix ι ι ℝ := L * (1 + L)⁻¹
  change ∑ k, K i k ^ 2 ≤ 1
  have hd := (skewResolvent_posSemidef_defects L hL).1
  change (1 - K * Kᵀ).PosSemidef at hd
  have h := hd.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.one_apply, if_true, Matrix.mul_apply,
    Matrix.transpose_apply] at h
  simp only [pow_two]
  linarith

/-- Every column of a finite skew resolvent has squared `ℓ²` norm at most one. -/
theorem skewResolvent_col_sq_sum_le_one (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) (j : ι) :
    ∑ k, (L * (1 + L)⁻¹) k j ^ 2 ≤ 1 := by
  let K : Matrix ι ι ℝ := L * (1 + L)⁻¹
  change ∑ k, K k j ^ 2 ≤ 1
  have hd := (skewResolvent_posSemidef_defects L hL).2
  change (1 - Kᵀ * K).PosSemidef at hd
  have h := hd.diag_nonneg (i := j)
  simp only [Matrix.sub_apply, Matrix.one_apply, if_true, Matrix.mul_apply,
    Matrix.transpose_apply] at h
  simp only [pow_two]
  linarith

/-- The BOO `L` matrix is skew-symmetric on every finite site subtype. -/
theorem booLSite_submatrix_transpose (F : Finset ℤ) (t : ℝ) :
    ((booLSiteMatrix t).submatrix (fun i : F => i.1) (fun i : F => i.1))ᵀ =
      -(booLSiteMatrix t).submatrix (fun i : F => i.1) (fun i : F => i.1) := by
  ext i j
  exact booLSite_skew t j.1 i.1

end LargestTypicalDegrees
