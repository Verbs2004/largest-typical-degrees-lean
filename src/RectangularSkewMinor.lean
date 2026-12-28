import BlockDeterminant
import Mathlib

/-!
# Determinants of off-diagonal real skew block matrices
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees

variable {P N : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]

/-- An off-diagonal skew block matrix with unequal block sizes is singular. -/
theorem det_offdiag_skew_eq_zero_of_card_ne (C : Matrix P N ℝ)
    (h : Fintype.card P ≠ Fintype.card N) :
    (Matrix.fromBlocks 0 C (-Cᵀ) (0 : Matrix N N ℝ)).det = 0 := by
  rcases lt_or_gt_of_ne h with hPN | hNP
  · -- A nonzero vector in the kernel of `C` supplies a null vector on `N`.
    have hfin : Module.finrank ℝ (P → ℝ) < Module.finrank ℝ (N → ℝ) := by
      simpa only [Module.finrank_pi] using hPN
    have hk : C.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
    letI : Nontrivial C.mulVecLin.ker := Submodule.nontrivial_iff_ne_bot.mpr hk
    obtain ⟨q, hq⟩ := exists_ne (0 : C.mulVecLin.ker)
    have hq0 : C *ᵥ q.1 = 0 := by
      have hh := LinearMap.mem_ker.mp q.2
      simpa only [Matrix.mulVecLin_apply] using hh
    have hqne : q.1 ≠ 0 := by
      intro hh
      exact hq (Subtype.ext hh)
    let w : P ⊕ N → ℝ := Sum.elim 0 q.1
    have hw : w ≠ 0 := by
      intro hh
      apply hqne
      funext y
      have hy := congrFun hh (Sum.inr y)
      simpa only [w, Sum.elim_inr, Pi.zero_apply] using hy
    have hM : (Matrix.fromBlocks 0 C (-Cᵀ) (0 : Matrix N N ℝ)) *ᵥ w = 0 := by
      rw [Matrix.fromBlocks_mulVec]
      simp [w, hq0]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hM⟩
  · -- A nonzero vector in the kernel of `Cᵀ` supplies a null vector on `P`.
    have hfin : Module.finrank ℝ (N → ℝ) < Module.finrank ℝ (P → ℝ) := by
      simpa only [Module.finrank_pi] using hNP
    have hk : Cᵀ.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
    letI : Nontrivial Cᵀ.mulVecLin.ker := Submodule.nontrivial_iff_ne_bot.mpr hk
    obtain ⟨p, hp⟩ := exists_ne (0 : Cᵀ.mulVecLin.ker)
    have hp0 : Cᵀ *ᵥ p.1 = 0 := by
      have hh := LinearMap.mem_ker.mp p.2
      simpa only [Matrix.mulVecLin_apply] using hh
    have hp0' : (-Cᵀ) *ᵥ p.1 = 0 := by
      rw [Matrix.neg_mulVec, hp0, neg_zero]
    have hpne : p.1 ≠ 0 := by
      intro hh
      exact hp (Subtype.ext hh)
    let w : P ⊕ N → ℝ := Sum.elim p.1 0
    have hw : w ≠ 0 := by
      intro hh
      apply hpne
      funext x
      have hx := congrFun hh (Sum.inl x)
      simpa only [w, Sum.elim_inl, Pi.zero_apply] using hx
    have hM : (Matrix.fromBlocks 0 C (-Cᵀ) (0 : Matrix N N ℝ)) *ᵥ w = 0 := by
      rw [Matrix.fromBlocks_mulVec]
      simp [w, hp0, hp0']
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hM⟩

/-- With equal block sizes, an off-diagonal skew determinant is a square. -/
theorem det_offdiag_skew_eq_sq_of_card_eq (C : Matrix P N ℝ)
    (h : Fintype.card P = Fintype.card N) :
    ∃ D : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ,
      (Matrix.fromBlocks 0 C (-Cᵀ) (0 : Matrix N N ℝ)).det = D.det ^ 2 := by
  let d := Fintype.card P
  let eP : P ≃ Fin d := Fintype.equivFin P
  let eN : N ≃ Fin d := Fintype.equivOfCardEq (by simp [d, h])
  let E : P ⊕ N ≃ Fin d ⊕ Fin d := Equiv.sumCongr eP eN
  let M : Matrix (P ⊕ N) (P ⊕ N) ℝ := Matrix.fromBlocks 0 C (-Cᵀ) 0
  let D : Matrix (Fin d) (Fin d) ℝ := C.submatrix eP.symm eN.symm
  have hre : M.submatrix E.symm E.symm = booBlock D := by
    ext (a | a) (b | b)
    · rfl
    · rfl
    · rfl
    · rfl
  refine ⟨D, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self E.symm M, hre, det_booBlock]

/-- Every off-diagonal real skew block determinant is nonnegative. -/
theorem det_offdiag_skew_nonneg (C : Matrix P N ℝ) :
    0 ≤ (Matrix.fromBlocks 0 C (-Cᵀ) (0 : Matrix N N ℝ)).det := by
  by_cases h : Fintype.card P = Fintype.card N
  · obtain ⟨D, hD⟩ := det_offdiag_skew_eq_sq_of_card_eq C h
    rw [hD]
    exact sq_nonneg _
  · rw [det_offdiag_skew_eq_zero_of_card_ne C h]

end LargestTypicalDegrees
