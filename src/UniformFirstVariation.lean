/- A single scale-independent numerical bound for the first variation. -/
import FirstVariationEstimate

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The constant inside the logarithmic near-field bound. -/
noncomputable def uniformEndpointPart : ℝ :=
  2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)

/-- Scale-independent logarithmic near-field bound. -/
noncomputable def uniformDensityNearFirstVariationBound : ℝ :=
  (1 / Real.pi) * (32 * √3 * Real.log 2 + 12 * uniformEndpointPart)

/-- One explicit constant valid for every `t ≥ 1`. -/
noncomputable def uniformFirstVariationBound : ℝ :=
  farFirstVariationBound + roundedNearFirstVariationBound +
    uniformDensityNearFirstVariationBound

theorem endpointNearFieldBound_le_uniform {t : ℝ} (ht : 1 ≤ t) :
    endpointNearFieldBound t ≤ uniformEndpointPart := by
  have ht0 : 0 < t := by linarith
  have hroot1 : 1 ≤ √(2 * t) := by
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * t)
    have hnon := Real.sqrt_nonneg (2 * t)
    nlinarith
  have hinv : (√(2 * t))⁻¹ ≤ 1 :=
    (inv_le_one₀ (Real.sqrt_pos.2 (by positivity : 0 < 2 * t))).2 hroot1
  have hM : 0 ≤ uniformEndpointPart := by
    have hm : 0 ≤ endpointSingularMass := by dsimp [endpointSingularMass]; positivity
    dsimp [uniformEndpointPart]
    positivity
  calc
    endpointNearFieldBound t = (√(2 * t))⁻¹ * uniformEndpointPart := rfl
    _ ≤ 1 * uniformEndpointPart := mul_le_mul_of_nonneg_right hinv hM
    _ = uniformEndpointPart := one_mul _

theorem bulkNearFieldBound_le_uniform {t : ℝ} (ht : 1 ≤ t) :
    bulkNearFieldBound t ≤ 32 * √3 * Real.log 2 := by
  have ht0 : 0 < t := by linarith
  have hN : ((⌈2 * t⌉₊ : ℕ) : ℝ) ≤ 4 * t := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * t by positivity)
    linarith
  have hsqrt2 : √2 ≤ (2 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnon := Real.sqrt_nonneg 2
    nlinarith
  have hsqrt : √((⌈2 * t⌉₊ : ℕ) : ℝ) ≤ 2 * √(2 * t) := by
    calc
      _ ≤ √(4 * t) := Real.sqrt_le_sqrt hN
      _ = √2 * √(2 * t) := by
        rw [show 4 * t = 2 * (2 * t) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * √(2 * t) := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  have hroot : √(2 * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have hratio : (√(2 * t))⁻¹ * √((⌈2 * t⌉₊ : ℕ) : ℝ) ≤ 2 := by
    calc
      _ = √((⌈2 * t⌉₊ : ℕ) : ℝ) * (√(2 * t))⁻¹ := by ring
      _ ≤ (2 * √(2 * t)) * (√(2 * t))⁻¹ :=
        mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = 2 := by field_simp [hroot]
  have hA : 0 ≤ (4 * Real.log 2) * (4 * √3) := by
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  calc
    bulkNearFieldBound t = ((4 * Real.log 2) * (4 * √3)) *
        ((√(2 * t))⁻¹ * √((⌈2 * t⌉₊ : ℕ) : ℝ)) := by
      unfold bulkNearFieldBound
      ring
    _ ≤ ((4 * Real.log 2) * (4 * √3)) * 2 :=
      mul_le_mul_of_nonneg_left hratio hA
    _ = 32 * √3 * Real.log 2 := by ring

theorem densityNearFirstVariationBound_le_uniform {t : ℝ} (ht : 1 ≤ t) :
    densityNearFirstVariationBound t ≤ uniformDensityNearFirstVariationBound := by
  unfold densityNearFirstVariationBound uniformDensityNearFirstVariationBound
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
  exact add_le_add (bulkNearFieldBound_le_uniform ht)
    (mul_le_mul_of_nonneg_left (endpointNearFieldBound_le_uniform ht)
      (by norm_num : (0 : ℝ) ≤ 12))

/-- The explicit first-variation bound is uniform for all `t ≥ 1`. -/
theorem firstVariationBound_le_uniform {t : ℝ} (ht : 1 ≤ t) :
    firstVariationBound t ≤ uniformFirstVariationBound := by
  unfold firstVariationBound uniformFirstVariationBound
  linarith [densityNearFirstVariationBound_le_uniform ht]

/-- Uniform `O(1)` form of the randomized-rounding first variation. -/
theorem sum_abs_angleAverage_fullRoundingError_le_uniform {t : ℝ} (ht : 1 ≤ t)
    (S : Finset ℤ) :
    (∑ i ∈ S, |angleAverage (fullRoundingError t i)|) ≤ uniformFirstVariationBound :=
  (sum_abs_angleAverage_fullRoundingError_le (by linarith) S).trans
    (firstVariationBound_le_uniform ht)

end LargestTypicalDegrees
