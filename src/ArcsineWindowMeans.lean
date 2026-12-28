import LargestTypicalDegreesIntegration
import ArcsineHookEnergy

/-!
# The actual arcsine window means

This module defines the window means `m_{a,h}` from Section 4.4 of the paper
as sums of the accepted smoothed arcsine profile. It proves their integral
formula, monotonicity, endpoint sandwich, and vacuum stabilization. These are
coefficient-specific inputs; no asymptotic statement is asserted here.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The particle mass of the smoothed arcsine profile in the integer window
`[a,a+h)`. This is the paper's `m_{a,h} = P_{a+h}-P_a`. -/
noncomputable def arcsineWindowMean (t : ℝ) (h : ℕ) (a : ℤ) : ℝ :=
  ∑ r ∈ Finset.range h, smoothedArcsine t (a + (r : ℤ))

/-- The window mean is the integral of the scaled arcsine density over the
corresponding real interval. -/
theorem arcsineWindowMean_eq_integral (t : ℝ) (h : ℕ) (a : ℤ) :
    arcsineWindowMean t h a =
      ∫ y in (a : ℝ)..((a : ℝ) + (h : ℝ)), arcsineDensity (y / t) := by
  unfold arcsineWindowMean smoothedArcsine
  let b : ℕ → ℝ := fun r => (a : ℝ) + (r : ℝ)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun y : ℝ => arcsineDensity (y / t)) (a := b) (n := h)
    (fun k _ => intervalIntegrable_arcsineDensity_div t _ _)
  have hcell (r : ℕ) :
      (∫ y in (b r)..(b (r + 1)), arcsineDensity (y / t)) =
        ∫ y in ((a + (r : ℤ) : ℤ) : ℝ)..(((a + (r : ℤ) : ℤ) : ℝ) + 1),
          arcsineDensity (y / t) := by
    dsimp [b]
    push_cast
    congr 1 <;> ring
  simp_rw [← hcell]
  simpa only [b, Nat.cast_zero, add_zero] using hsum

/-- Every arcsine window mean is nonnegative. -/
theorem arcsineWindowMean_nonneg (t : ℝ) (h : ℕ) (a : ℤ) :
    0 ≤ arcsineWindowMean t h a := by
  unfold arcsineWindowMean
  exact Finset.sum_nonneg fun _ _ => smoothedArcsine_nonneg _ _

/-- Every length-`h` window mean is at most `h`. -/
theorem arcsineWindowMean_le (t : ℝ) (h : ℕ) (a : ℤ) :
    arcsineWindowMean t h a ≤ (h : ℝ) := by
  calc
    arcsineWindowMean t h a ≤ ∑ _r ∈ Finset.range h, (1 : ℝ) := by
      exact Finset.sum_le_sum fun _ _ => smoothedArcsine_le_one _ _
    _ = (h : ℝ) := by simp

/-- For positive scale, the window means are nonincreasing as the window
start increases. -/
theorem antitone_arcsineWindowMean {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Antitone (arcsineWindowMean t h) := by
  intro a b hab
  unfold arcsineWindowMean
  apply Finset.sum_le_sum
  intro r _
  exact antitone_smoothedArcsine ht (by omega)

/-- The exact monotone endpoint sandwich used in both the reference-window
error and the Riemann-sum argument. -/
theorem arcsineWindowMean_endpoint_sandwich {t : ℝ} (ht : 0 < t)
    (h : ℕ) (a : ℤ) :
    (h : ℝ) * arcsineDensity (((a : ℝ) + (h : ℝ)) / t) ≤
        arcsineWindowMean t h a ∧
      arcsineWindowMean t h a ≤ (h : ℝ) * arcsineDensity ((a : ℝ) / t) := by
  rw [arcsineWindowMean_eq_integral]
  have hab : (a : ℝ) ≤ (a : ℝ) + (h : ℝ) := by
    have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  constructor
  · have H := intervalIntegral.integral_mono_on hab
      (f := fun _y : ℝ => arcsineDensity (((a : ℝ) + (h : ℝ)) / t))
      (g := fun y : ℝ => arcsineDensity (y / t))
      intervalIntegrable_const (intervalIntegrable_arcsineDensity_div t _ _)
      (fun y hy => antitone_arcsineDensity
        (div_le_div_of_nonneg_right hy.2 ht.le))
    simpa [hab, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      mul_comm] using H
  · have H := intervalIntegral.integral_mono_on hab
      (f := fun y : ℝ => arcsineDensity (y / t))
      (g := fun _y : ℝ => arcsineDensity ((a : ℝ) / t))
      (intervalIntegrable_arcsineDensity_div t _ _) intervalIntegrable_const
      (fun y hy => antitone_arcsineDensity
        (div_le_div_of_nonneg_right hy.1 ht.le))
    simpa [hab, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      mul_comm] using H

/-- A window wholly to the right of the arcsine support has zero reference
mass. -/
theorem arcsineWindowMean_eq_zero_of_support_le {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : ⌈2 * t⌉ ≤ a) : arcsineWindowMean t h a = 0 := by
  unfold arcsineWindowMean
  apply Finset.sum_eq_zero
  intro r _
  exact smoothedArcsine_eq_zero_of_ceil_le ht (ha.trans (by omega))

/-- A window wholly to the left of the arcsine support has reference mass
exactly `h`. -/
theorem arcsineWindowMean_eq_of_add_le_neg_support {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : a + (h : ℤ) ≤ -⌈2 * t⌉) :
    arcsineWindowMean t h a = (h : ℝ) := by
  unfold arcsineWindowMean
  calc
    _ = ∑ _r ∈ Finset.range h, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply smoothedArcsine_eq_one_of_lt_neg_ceil ht
      have hr' : r < h := Finset.mem_range.mp hr
      omega
    _ = (h : ℝ) := by simp

/-- At integer multiples of the vacuum density, the rounding quadratic
vanishes. -/
theorem roundingQ_arcsineDensity_mul_eq_zero_of_le_neg_two
    (h : ℕ) {x : ℝ} (hx : x ≤ -2) :
    roundingQ ((h : ℝ) * arcsineDensity x) = 0 := by
  rw [arcsineDensity_of_le_neg_two hx, mul_one]
  simp [roundingQ]

theorem roundingQ_arcsineDensity_mul_eq_zero_of_two_le
    (h : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    roundingQ ((h : ℝ) * arcsineDensity x) = 0 := by
  rw [arcsineDensity_of_two_le hx, mul_zero]
  simp [roundingQ]

end LargestTypicalDegrees
