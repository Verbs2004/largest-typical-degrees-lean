import MatrixSkewResolvent

/-!
# Error estimates for finite skew resolvents

The main estimate is purely algebraic.  If `L` is skew-symmetric and
`D + D * L = B`, then every row of `D` has squared norm at most that of the
corresponding row of `B`.  This is exactly the contraction estimate needed
when comparing a finite resolvent with a compression of its infinite-volume
limit.
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertibility of `1 + L` for a real finite skew-symmetric matrix. -/
theorem skew_one_add_det_ne_zero (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) :
    (1 + L).det ≠ 0 := by
  have hP : ((1 + L) * (1 + L)ᵀ).PosDef := by
    rw [show (1 + L) * (1 + L)ᵀ = 1 + L * Lᵀ by
      simp only [Matrix.transpose_add, Matrix.transpose_one, hL]
      noncomm_ring]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  have hprod : 0 < (1 + L).det * (1 + L).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using hP.det_pos
  intro h
  rw [h] at hprod
  simp at hprod

/-- The defining equation of a finite matrix resolvent. -/
theorem resolvent_add_mul_of_det_ne_zero (L : Matrix ι ι ℝ)
    (h : (1 + L).det ≠ 0) :
    let K := L * (1 + L)⁻¹
    K + K * L = L := by
  dsimp only
  have hA : IsUnit (1 + L).det := isUnit_iff_ne_zero.mpr h
  have hinv : (1 + L)⁻¹ * (1 + L) = 1 := Matrix.nonsing_inv_mul _ hA
  calc
    L * (1 + L)⁻¹ + L * (1 + L)⁻¹ * L = L * ((1 + L)⁻¹ * (1 + L)) := by
      noncomm_ring
    _ = L := by rw [hinv, Matrix.mul_one]

/-- The defining equation of a finite skew resolvent. -/
theorem skewResolvent_add_mul (L : Matrix ι ι ℝ) (hL : Lᵀ = -L) :
    let K := L * (1 + L)⁻¹
    K + K * L = L :=
  resolvent_add_mul_of_det_ne_zero L (skew_one_add_det_ne_zero L hL)

/-- Row contraction for an additive perturbation of a skew-resolvent equation. -/
theorem row_sq_sum_le_of_add_mul_eq {L D B : Matrix ι ι ℝ}
    (hL : Lᵀ = -L) (h : D + D * L = B) (i : ι) :
    ∑ j, D i j ^ 2 ≤ ∑ j, B i j ^ 2 := by
  have hid : B * Bᵀ = D * Dᵀ + (D * L) * (D * L)ᵀ := by
    rw [← h]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hL]
    noncomm_ring
  have hdiag := congrFun (congrFun hid i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply] at hdiag
  have hnonneg : 0 ≤ ∑ x, ((D * L) i x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg ((D * L) i x))
  simp only [pow_two]
  simp only [pow_two, Matrix.mul_apply] at hnonneg
  nlinarith

/-- Entrywise consequence of the row contraction estimate. -/
theorem entry_sq_le_of_add_mul_eq {L D B : Matrix ι ι ℝ}
    (hL : Lᵀ = -L) (h : D + D * L = B) (i j : ι) :
    D i j ^ 2 ≤ ∑ k, B i k ^ 2 := by
  calc
    D i j ^ 2 ≤ ∑ k, D i k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (D i k)) (Finset.mem_univ j)
    _ ≤ ∑ k, B i k ^ 2 := row_sq_sum_le_of_add_mul_eq hL h i

end LargestTypicalDegrees
