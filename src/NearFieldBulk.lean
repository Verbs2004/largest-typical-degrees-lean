/- Bulk near-field estimates against the scaled arcsine density. -/
import ArcsineChangeVariables
import SingularBounds

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The logarithm on the length-four interval around `i`. -/
noncomputable def nearWindowLog (i y : ℝ) : ℝ := |Real.log (i - y)|

/-- The exact translated logarithmic integral. -/
theorem integral_nearWindowLog (i : ℝ) :
    (∫ y in i - 2..i + 2, nearWindowLog i y) = 4 * Real.log 2 := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := i - 2) (b := i + 2) (fun s : ℝ => |Real.log s|) i
  calc
    _ = ∫ s in i - (i + 2)..i - (i - 2), |Real.log s| := by
      simpa only [nearWindowLog] using h
    _ = ∫ s in -2..2, |Real.log s| := by congr 2 <;> ring
    _ = 4 * Real.log 2 := by simpa only [Real.log_abs] using integral_abs_log_abs_neg_two_two

theorem intervalIntegrable_nearWindowLog (i : ℝ) :
    IntervalIntegrable (nearWindowLog i) volume (i - 2) (i + 2) := by
  have h : IntervalIntegrable (fun s : ℝ => |Real.log s|) volume (-2) 2 :=
    intervalIntegral.intervalIntegrable_log'.abs
  change IntervalIntegrable (fun y => |Real.log (i - y)|) volume (i - 2) (i + 2)
  convert (h.comp_sub_left i).symm using 1
  ring

/-- Elementary distance bounds used throughout the bulk region. -/
theorem bulk_near_distance_bounds {t i y : ℝ}
    (hi : 3 ≤ 2 * t - |i|) (hy : |i - y| ≤ 2) :
    1 ≤ 2 * t - |y| ∧ (2 * t - |i|) / 3 ≤ 2 * t - |y| := by
  have habs : |y| - |i| ≤ 2 := by
    calc
      |y| - |i| ≤ |y - i| := abs_sub_abs_le_abs_sub y i
      _ = |i - y| := abs_sub_comm y i
      _ ≤ 2 := hy
  have hmain : 2 * t - |i| - 2 ≤ 2 * t - |y| := by linarith
  constructor
  · linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith

/-- The scaled arcsine density has the paper's bulk inverse-square-root bound. -/
theorem scaledArcsineDensity_le_bulk {t i y : ℝ} (ht : 0 < t)
    (hi : 3 ≤ 2 * t - |i|) (hy : |i - y| ≤ 2) :
    scaledArcsineDensity t y ≤
      (√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹ := by
  have hb := bulk_near_distance_bounds hi hy
  have hu : 0 < 2 * t - |y| := lt_of_lt_of_le zero_lt_one hb.1
  have hv : 0 < 2 * t + |y| := by positivity
  have hk : 0 < (2 * t - |i|) / 3 := by positivity
  have hfactor : 4 * t ^ 2 - y ^ 2 = (2 * t - |y|) * (2 * t + |y|) := by
    rw [← sq_abs y]
    ring
  have huK : √(2 * t - |y|) ≥ √((2 * t - |i|) / 3) :=
    Real.sqrt_le_sqrt hb.2
  have hvT : √(2 * t + |y|) ≥ √(2 * t) :=
    Real.sqrt_le_sqrt (by linarith [abs_nonneg y])
  have huInv : (√(2 * t - |y|))⁻¹ ≤ (√((2 * t - |i|) / 3))⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hk)).2 huK
  have hvInv : (√(2 * t + |y|))⁻¹ ≤ (√(2 * t))⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 (by positivity : 0 < 2 * t))).2 hvT
  rw [scaledArcsineDensity_def, Real.sqrt_inv, hfactor, Real.sqrt_mul hu.le, mul_inv]
  rw [mul_comm ((√(2 * t))⁻¹) ((√((2 * t - |i|) / 3))⁻¹)]
  exact mul_le_mul huInv hvInv (by positivity) (by positivity)

/-- A fully explicit bulk near-window estimate. -/
theorem integral_nearWindowLog_mul_density_le_bulk {t i : ℝ} (ht : 0 < t)
    (hi : 3 ≤ 2 * t - |i|) :
    (∫ y in i - 2..i + 2, nearWindowLog i y * scaledArcsineDensity t y) ≤
      (√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹ * (4 * Real.log 2) := by
  have hd : ContinuousOn (scaledArcsineDensity t)
      (Set.uIcc (i - 2) (i + 2)) := by
    rw [Set.uIcc_of_le (by linarith : i - 2 ≤ i + 2)]
    unfold scaledArcsineDensity
    simp only [Real.sqrt_inv]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y hy
    have hy' : |i - y| ≤ 2 := by
      apply abs_le.mpr
      constructor <;> linarith [hy.1, hy.2]
    have hb := bulk_near_distance_bounds hi hy'
    have hfactor : 4 * t ^ 2 - y ^ 2 = (2 * t - |y|) * (2 * t + |y|) := by
      rw [← sq_abs y]
      ring
    apply Real.sqrt_ne_zero'.2
    rw [hfactor]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hb.1) (by positivity)
  have hlog := intervalIntegrable_nearWindowLog i
  have hprod : IntervalIntegrable
      (fun y => nearWindowLog i y * scaledArcsineDensity t y) volume (i - 2) (i + 2) :=
    hlog.mul_continuousOn hd
  have hmaj : IntervalIntegrable (fun y =>
      (√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹ * nearWindowLog i y)
      volume (i - 2) (i + 2) := hlog.const_mul _
  calc
    _ ≤ ∫ y in i - 2..i + 2,
        (√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹ * nearWindowLog i y := by
      apply intervalIntegral.integral_mono_on (by linarith) hprod hmaj
      intro y hy
      have hy' : |i - y| ≤ 2 := by
        apply abs_le.mpr
        constructor <;> linarith [hy.1, hy.2]
      calc
        _ ≤ nearWindowLog i y * ((√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹) :=
          mul_le_mul_of_nonneg_left (scaledArcsineDensity_le_bulk ht hi hy')
            (abs_nonneg _)
        _ = _ := by ring
    _ = (√(2 * t))⁻¹ * (√((2 * t - |i|) / 3))⁻¹ *
        ∫ y in i - 2..i + 2, nearWindowLog i y := by
      rw [intervalIntegral.integral_const_mul]
    _ = _ := by rw [integral_nearWindowLog]

end LargestTypicalDegrees
