/- Algebra and order properties of normalized angle averages. -/
import NearWindowChange

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

theorem angleAverage_add {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 Real.pi)
    (hG : IntervalIntegrable G volume 0 Real.pi) :
    angleAverage (fun θ => F θ + G θ) = angleAverage F + angleAverage G := by
  unfold angleAverage
  rw [intervalIntegral.integral_add hF hG]
  ring

theorem angleAverage_sub {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 Real.pi)
    (hG : IntervalIntegrable G volume 0 Real.pi) :
    angleAverage (fun θ => F θ - G θ) = angleAverage F - angleAverage G := by
  unfold angleAverage
  rw [intervalIntegral.integral_sub hF hG]
  ring

theorem abs_angleAverage_le (F : ℝ → ℝ) :
    |angleAverage F| ≤ angleAverage (fun θ => |F θ|) := by
  unfold angleAverage
  have hc : 0 ≤ 1 / Real.pi := by positivity
  calc
    _ = (1 / Real.pi) * |∫ θ in 0..Real.pi, F θ| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ (1 / Real.pi) * ∫ θ in 0..Real.pi, |F θ| :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le) hc

theorem angleAverage_mono {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 Real.pi)
    (hG : IntervalIntegrable G volume 0 Real.pi)
    (h : ∀ θ ∈ Set.Icc 0 Real.pi, F θ ≤ G θ) :
    angleAverage F ≤ angleAverage G := by
  unfold angleAverage
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
  exact intervalIntegral.integral_mono_on Real.pi_pos.le hF hG h

theorem angleAverage_nonneg {F : ℝ → ℝ}
    (h : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ F θ) : 0 ≤ angleAverage F := by
  unfold angleAverage
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg Real.pi_pos.le h

theorem angleAverage_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, IntervalIntegrable (F i) volume 0 Real.pi) :
    angleAverage (fun θ => ∑ i ∈ S, F i θ) = ∑ i ∈ S, angleAverage (F i) := by
  unfold angleAverage
  rw [intervalIntegral.integral_finset_sum hF, Finset.mul_sum]

end LargestTypicalDegrees
