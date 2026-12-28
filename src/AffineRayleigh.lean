/-
Leading-coefficient consequences of the Rayleigh inequality along an affine
coordinate.
-/
import WeightRayleigh

open scoped BigOperators
open Filter

namespace LargestTypicalDegrees.Concentration.Phase6

/-- If a quadratic comparison is nonnegative on the positive real line, its
quadratic leading coefficient is nonnegative. -/
theorem leading_sub_nonneg_of_affine_mul_le
    {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      (a0 + t * a1) * (d0 + t * d1) ≤ (b0 + t * b1) * (c0 + t * c1)) :
    0 ≤ b1 * c1 - a1 * d1 := by
  let L := b1 * c1 - a1 * d1
  let K := b0 * c1 + b1 * c0 - a0 * d1 - a1 * d0
  let N := b0 * c0 - a0 * d0
  let F : ℝ → ℝ := fun t =>
    ((b0 + t * b1) * (c0 + t * c1) - (a0 + t * a1) * (d0 + t * d1)) / t ^ 2
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hK : Tendsto (fun t : ℝ => K * t⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hinv :
      Tendsto (fun t : ℝ => K * t⁻¹) atTop (nhds (K * 0)))
  have hN : Tendsto (fun t : ℝ => N * (t⁻¹) ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hinv.pow 2) :
      Tendsto (fun t : ℝ => N * (t⁻¹) ^ 2) atTop (nhds (N * 0 ^ 2)))
  have hR : Tendsto (fun t : ℝ => L + K * t⁻¹ + N * (t⁻¹) ^ 2) atTop (nhds L) := by
    simpa only [add_zero, add_assoc] using (tendsto_const_nhds.add (hK.add hN) :
      Tendsto (fun t : ℝ => L + (K * t⁻¹ + N * (t⁻¹) ^ 2)) atTop (nhds (L + (0 + 0))))
  have hF : Tendsto F atTop (nhds L) := by
    apply hR.congr'
    filter_upwards [eventually_atTop.2 ⟨1, fun t ht => lt_of_lt_of_le zero_lt_one ht⟩]
      with t ht
    dsimp [F, L, K, N]
    field_simp [ne_of_gt ht]
    ring
  have hnonneg : ∀ᶠ t : ℝ in atTop, 0 ≤ F t := by
    filter_upwards [eventually_atTop.2 ⟨1, fun t ht => lt_of_lt_of_le zero_lt_one ht⟩]
      with t ht
    exact div_nonneg (sub_nonneg.mpr (h t ht.le)) (sq_nonneg t)
  exact ge_of_tendsto hF hnonneg

end LargestTypicalDegrees.Concentration.Phase6
