import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cauchy--Schwarz for unconditionally summable real sequences
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The product of two square-summable real sequences is absolutely summable. -/
theorem summable_mul_of_summable_sq {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => f i * g i) := by
  have hmajorant : Summable (fun i => (f i ^ 2 + g i ^ 2) / 2) := by
    exact (hf.add hg).div_const 2
  apply Summable.of_norm_bounded hmajorant
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  have h := sq_nonneg (|f i| - |g i|)
  rw [sub_sq, sq_abs, sq_abs] at h
  linarith

/-- Squared Cauchy--Schwarz inequality for real `tsum`s. -/
theorem tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have hprod : Summable (fun i => f i * g i) := summable_mul_of_summable_sq hf hg
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i * g i) atTop
      (𝓝 (∑' i, f i * g i)) := hprod.hasSum
  have hlimsq : Tendsto (fun s : Finset ι => (∑ i ∈ s, f i * g i) ^ 2) atTop
      (𝓝 ((∑' i, f i * g i) ^ 2)) := hlim.pow 2
  apply le_of_tendsto hlimsq
  apply Filter.Eventually.of_forall
  intro s
  calc
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s f g
    _ ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
      apply mul_le_mul
      · exact hf.sum_le_tsum s (fun i _ => sq_nonneg (f i))
      · exact hg.sum_le_tsum s (fun i _ => sq_nonneg (g i))
      · exact Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
      · exact tsum_nonneg (fun i => sq_nonneg (f i))

end LargestTypicalDegrees
