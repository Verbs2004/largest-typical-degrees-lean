import Mathlib.NumberTheory.ZetaValues

/-!
# The inverse-square cosine series

The even Bernoulli--Fourier series in Mathlib gives, on `[-π, π]`,
`∑' n : ℕ, cos (nθ) / n² = π²/6 - π|θ|/2 + θ²/4`.
The zero term is harmless because Lean's division by zero is zero.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace LargestTypicalDegrees

/-- The absolutely convergent inverse-square cosine kernel. -/
noncomputable def cosineSquareKernel (θ : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ)

/-- The second Bernoulli polynomial evaluates the inverse-square cosine
series on the fundamental interval. -/
theorem hasSum_cosineSquareKernel {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ))
      (Real.pi ^ 2 / 6 - Real.pi * |θ| / 2 + θ ^ 2 / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : |θ| / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
  have H := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  convert H using 1
  · ext n
    norm_num only [Nat.cast_one, mul_one, pow_one]
    congr 1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have heq : 2 * Real.pi * (n : ℝ) * (|θ| / (2 * Real.pi)) =
        |(n : ℝ) * θ| := by
      rw [abs_mul, abs_of_nonneg hn]
      field_simp [Real.pi_ne_zero]
    rw [heq, Real.cos_abs]
  · norm_num only [Nat.cast_one, Nat.factorial_one, Nat.cast_ofNat, pow_one,
      mul_one, one_mul, neg_one_sq, one_div]
    change _ = (2 * Real.pi) ^ 2 / 2 / 2 * bernoulliFun 2 (|θ| / (2 * Real.pi))
    rw [bernoulliFun_two]
    field_simp [Real.pi_ne_zero]
    ring_nf
    rw [sq_abs]

/-- The defining `tsum` of the cosine kernel has the same closed form. -/
theorem cosineSquareKernel_eq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    cosineSquareKernel θ = Real.pi ^ 2 / 6 - Real.pi * |θ| / 2 + θ ^ 2 / 4 := by
  exact (hasSum_cosineSquareKernel hθ).tsum_eq

/-- The inverse-square cosine coefficients are summable at every angle. -/
theorem summable_cosineSquareKernel_terms (θ : ℝ) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ)) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- The kernel associated with squared shifts of a sequence. -/
noncomputable def shiftSquareKernel (θ : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (n : ℝ) ^ 2 * (2 - 2 * Real.cos ((n : ℝ) * θ))

/-- On the fundamental interval the shift kernel is
`π|θ| - θ²/2`. -/
theorem hasSum_shiftSquareKernel {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * (2 - 2 * Real.cos ((n : ℝ) * θ)))
      (Real.pi * |θ| - θ ^ 2 / 2) := by
  have H0 := hasSum_cosineSquareKernel (θ := 0)
    (by simpa using Real.pi_pos.le : |(0 : ℝ)| ≤ Real.pi)
  have Hθ := hasSum_cosineSquareKernel hθ
  have H := (H0.sub Hθ).mul_left 2
  have hval : Real.pi * |θ| - θ ^ 2 / 2 =
      2 * (Real.pi ^ 2 / 6 - Real.pi * |(0 : ℝ)| / 2 + (0 : ℝ) ^ 2 / 4 -
        (Real.pi ^ 2 / 6 - Real.pi * |θ| / 2 + θ ^ 2 / 4)) := by
    simp only [abs_zero, Real.cos_zero, mul_zero, zero_pow, Nat.cast_ofNat]
    ring
  rw [hval]
  apply H.congr_fun
  intro n
  simp only [mul_zero, Real.cos_zero]
  ring

/-- Closed form of the defining `tsum` for the shift kernel. -/
theorem shiftSquareKernel_eq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    shiftSquareKernel θ = Real.pi * |θ| - θ ^ 2 / 2 :=
  (hasSum_shiftSquareKernel hθ).tsum_eq

/-- Summability of the shift-kernel coefficients at every angle. -/
theorem summable_shiftSquareKernel_terms (θ : ℝ) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2 * (2 - 2 * Real.cos ((n : ℝ) * θ))) := by
  have hs : Summable (fun n : ℕ => 4 * (1 / (n : ℝ) ^ 2)) := by
    have h := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
    exact h.mul_left 4
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)]
  have hc : |2 - 2 * Real.cos ((n : ℝ) * θ)| ≤ 4 := by
    rw [show (2 : ℝ) - 2 * Real.cos ((n : ℝ) * θ) =
      2 * (1 - Real.cos ((n : ℝ) * θ)) by ring, abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hnon : 0 ≤ 1 - Real.cos ((n : ℝ) * θ) := by linarith [Real.cos_le_one ((n : ℝ) * θ)]
    rw [abs_of_nonneg hnon]
    linarith [Real.neg_one_le_cos ((n : ℝ) * θ)]
  calc
    1 / (n : ℝ) ^ 2 * |2 - 2 * Real.cos ((n : ℝ) * θ)| ≤
        1 / (n : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * (1 / (n : ℝ) ^ 2) := by ring

end LargestTypicalDegrees
