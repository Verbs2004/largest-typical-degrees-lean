/-
Finite compressions of infinite Gram matrices.  Absolute summability of each
pairwise row product lets finite sums be interchanged with the infinite sum.
-/
import Mathlib

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees.Concentration

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite Gram matrix of rows in an arbitrary infinite-dimensional real
sequence space. -/
noncomputable def infiniteGramMatrix (f : ι → ρ → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑' a, f i a * f j a

lemma infiniteGramMatrix_comm (f : ι → ρ → ℝ) (i j : ι) :
    infiniteGramMatrix f i j = infiniteGramMatrix f j i := by
  apply tsum_congr
  intro a
  ring

lemma infiniteGramMatrix_isHermitian (f : ι → ρ → ℝ) :
    (infiniteGramMatrix f).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply,
    star_trivial]
  exact infiniteGramMatrix_comm f j i

lemma summable_weighted_infiniteGramTerm {f : ι → ρ → ℝ}
    (hf : ∀ i j, Summable (fun a => f i a * f j a)) (x : ι → ℝ) (i j : ι) :
    Summable (fun a => (x i * f i a) * (x j * f j a)) := by
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    (hf i j).mul_left (x i * x j)

/-- The quadratic form of an infinite Gram matrix is a sum of squares. -/
theorem dotProduct_mulVec_infiniteGramMatrix {f : ι → ρ → ℝ}
    (hf : ∀ i j, Summable (fun a => f i a * f j a)) (x : ι → ℝ) :
    x ⬝ᵥ (infiniteGramMatrix f) *ᵥ x = ∑' a, (∑ i, x i * f i a) ^ 2 := by
  have hterm := summable_weighted_infiniteGramTerm hf x
  symm
  calc
    (∑' a, (∑ i, x i * f i a) ^ 2) =
        ∑' a, ∑ i, ∑ j, (x i * f i a) * (x j * f j a) := by
      apply tsum_congr
      intro a
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i, ∑' a, ∑ j, (x i * f i a) * (x j * f j a) := by
      rw [Summable.tsum_finsetSum]
      intro i hi
      exact summable_sum (fun j hj => hterm i j)
    _ = ∑ i, ∑ j, ∑' a, (x i * f i a) * (x j * f j a) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Summable.tsum_finsetSum]
      intro j hj
      exact hterm i j
    _ = x ⬝ᵥ (infiniteGramMatrix f) *ᵥ x := by
      simp only [Matrix.mulVec, dotProduct, infiniteGramMatrix]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (∑' a, (x i * f i a) * (x j * f j a)) =
            ∑' a, (x i * x j) * (f i a * f j a) := by
          apply tsum_congr
          intro a
          ring
        _ = (x i * x j) * ∑' a, f i a * f j a := tsum_mul_left
        _ = x i * ((∑' a, f i a * f j a) * x j) := by ring

/-- Every finite compression of an infinite Gram matrix is positive
semidefinite. -/
theorem infiniteGramMatrix_posSemidef {f : ι → ρ → ℝ}
    (hf : ∀ i j, Summable (fun a => f i a * f j a)) :
    (infiniteGramMatrix f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (infiniteGramMatrix_isHermitian f)
  intro x
  simp only [star_trivial]
  rw [dotProduct_mulVec_infiniteGramMatrix hf]
  exact tsum_nonneg fun a => sq_nonneg _

end LargestTypicalDegrees.Concentration
