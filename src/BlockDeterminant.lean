/- Determinant of an off-diagonal skew block matrix. -/
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open scoped BigOperators Matrix

namespace LargestTypicalDegrees

variable {K : Type*} [CommRing K] {d : ℕ}

/-- Off-diagonal skew block matrix used by the BOO `L`-kernel. -/
def booBlock (A : Matrix (Fin d) (Fin d) K) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) K :=
  Matrix.fromBlocks 0 A (-Aᵀ) 0

private lemma det_offdiag_unit {d : ℕ} :
    (Matrix.fromBlocks 0 (1 : Matrix (Fin d) (Fin d) K)
      (-1) 0).det = 1 := by
  let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) K :=
    Matrix.fromBlocks 1 1 0 1
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) K :=
    Matrix.fromBlocks 1 0 (-1) 1
  have hJ : Matrix.fromBlocks 0 (1 : Matrix (Fin d) (Fin d) K) (-1) 0 = U * L * U := by
    simp [U, L, Matrix.fromBlocks_multiply]
  rw [hJ, Matrix.det_mul, Matrix.det_mul]
  simp [U, L]

/-- **Off-diagonal block determinant.** -/
theorem det_booBlock (A : Matrix (Fin d) (Fin d) K) :
    (booBlock A).det = A.det ^ 2 := by
  have hM : booBlock A =
      Matrix.fromBlocks 1 0 0 Aᵀ *
        Matrix.fromBlocks 0 (1 : Matrix (Fin d) (Fin d) K) (-1) 0 *
        Matrix.fromBlocks 1 0 0 A := by
    simp [booBlock, Matrix.fromBlocks_multiply]
  rw [hM, Matrix.det_mul, Matrix.det_mul, det_offdiag_unit]
  simp [pow_two]

end LargestTypicalDegrees
