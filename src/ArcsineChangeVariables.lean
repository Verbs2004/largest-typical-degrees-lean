/- The arcsine cosine average in density coordinates. -/
import Mathlib

open scoped BigOperators Topology Real
open Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The unnormalized arcsine density on `[-2t,2t]`. -/
noncomputable def scaledArcsineDensity (t y : ℝ) : ℝ := √(4 * t ^ 2 - y ^ 2)⁻¹

theorem scaledArcsineDensity_def (t y : ℝ) :
    scaledArcsineDensity t y = √(4 * t ^ 2 - y ^ 2)⁻¹ := rfl

/-- Rescale the standard Chebyshev/arcsine density from `[-1,1]` to
`[-2t,2t]`. -/
theorem integral_scaledArcsine_density {F : ℝ → ℝ} {t i : ℝ} (ht : 0 < t) :
    (∫ x in -1..1, F (i - 2 * t * x) * √(1 - x ^ 2)⁻¹) =
      ∫ y in -2 * t..2 * t, F (i - y) * scaledArcsineDensity t y := by
  let H : ℝ → ℝ := fun y => F (i - y) * scaledArcsineDensity t y
  have hsub := intervalIntegral.integral_comp_mul_left
    (a := -1) (b := 1) (c := 2 * t) H (by positivity)
  have hpoint (x : ℝ) : H (2 * t * x) =
      (2 * t)⁻¹ * (F (i - 2 * t * x) * √(1 - x ^ 2)⁻¹) := by
    have hs : √(4 * t ^ 2 - (2 * t * x) ^ 2) = (2 * t) * √(1 - x ^ 2) := by
      rw [show 4 * t ^ 2 - (2 * t * x) ^ 2 = (2 * t) ^ 2 * (1 - x ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg (2 * t)), Real.sqrt_sq (by positivity)]
    simp only [H, scaledArcsineDensity, Real.sqrt_inv]
    rw [hs, mul_inv]
    ring
  have hsub' : (2 * t)⁻¹ * (∫ x in -1..1,
        F (i - 2 * t * x) * √(1 - x ^ 2)⁻¹) =
      (2 * t)⁻¹ * ∫ y in -2 * t..2 * t, F (i - y) * scaledArcsineDensity t y := by
    calc
      _ = ∫ x in -1..1, H (2 * t * x) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        exact (hpoint x).symm
      _ = (2 * t)⁻¹ • ∫ y in (2 * t) * (-1)..(2 * t) * 1, H y := hsub
      _ = _ := by simp only [smul_eq_mul]; congr 2 <;> ring
  exact mul_left_cancel₀ (inv_ne_zero (by positivity : (2 * t) ≠ 0)) hsub'

/-- Exact change of variables for the arcsine law. -/
theorem integral_cos_eq_scaledArcsine_density {F : ℝ → ℝ} {t i : ℝ} (ht : 0 < t) :
    (∫ θ in 0..Real.pi, F (i - 2 * t * Real.cos θ)) =
      ∫ y in -2 * t..2 * t, F (i - y) * scaledArcsineDensity t y := by
  calc
    _ = ∫ x, F (i - 2 * t * x) ∂Polynomial.Chebyshev.measureT :=
      Polynomial.Chebyshev.integral_measureT_eq_integral_cos.symm
    _ = ∫ x in -1..1, F (i - 2 * t * x) * √(1 - x ^ 2)⁻¹ :=
      Polynomial.Chebyshev.integral_measureT _
    _ = _ := integral_scaledArcsine_density ht

/-- Normalized form of the arcsine change of variables. -/
theorem angleAverage_eq_scaledArcsine_density {F : ℝ → ℝ} {t i : ℝ} (ht : 0 < t) :
    (1 / Real.pi) * ∫ θ in 0..Real.pi, F (i - 2 * t * Real.cos θ) =
      (1 / Real.pi) * ∫ y in -2 * t..2 * t,
        F (i - y) * scaledArcsineDensity t y := by
  rw [integral_cos_eq_scaledArcsine_density ht]

end LargestTypicalDegrees
