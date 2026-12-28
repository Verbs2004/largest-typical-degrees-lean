/-
Elementary fourth-root comparisons used by the uniform Bessel estimates.
-/
import Mathlib

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma sqrt_sqrt_le_two_sqrt_sqrt_of_le_two {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ 2 * x) :
    Real.sqrt (Real.sqrt y) ≤ 2 * Real.sqrt (Real.sqrt x) := by
  have hinner : Real.sqrt y ≤ 4 * Real.sqrt x := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hx]
      norm_num
      nlinarith
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
    norm_num
    exact hinner

lemma div_sqrt_sqrt_le_two_div_sqrt_sqrt_of_le_two {C x y : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ 2 * x) :
    C / Real.sqrt (Real.sqrt x) ≤
      (2 * C) / Real.sqrt (Real.sqrt y) := by
  have hq := sqrt_sqrt_le_two_sqrt_sqrt_of_le_two hx.le hy.le hxy
  have hxq : 0 < Real.sqrt (Real.sqrt x) := by positivity
  have hyq : 0 < Real.sqrt (Real.sqrt y) := by positivity
  calc
    C / Real.sqrt (Real.sqrt x) = (2 * C) / (2 * Real.sqrt (Real.sqrt x)) := by
      field_simp [hxq.ne']
    _ ≤ (2 * C) / Real.sqrt (Real.sqrt y) :=
      div_le_div_of_nonneg_left (by positivity) hyq hq

lemma sqrt_sqrt_mul_le_self_of_cube {t d : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (htd : t ≤ d ^ 3) :
    Real.sqrt (Real.sqrt (t * d)) ≤ d := by
  have hmul : t * d ≤ d ^ 4 := by
    have h := mul_le_mul_of_nonneg_right htd hd.le
    nlinarith
  have hinner : Real.sqrt (t * d) ≤ d ^ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith
  apply (Real.sqrt_le_iff).2
  constructor
  · exact hd.le
  · nlinarith

lemma cube_root_rpow_cube {t : ℝ} (ht : 0 < t) :
    (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num

lemma sqrt_sqrt_mul_cube_root_rpow {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.sqrt (t * t ^ (1 / 3 : ℝ))) = t ^ (1 / 3 : ℝ) := by
  let u : ℝ := t ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu3 : u ^ 3 = t := cube_root_rpow_cube ht
  have hinner : Real.sqrt (t * u) = u ^ 2 := by
    rw [show t * u = (u ^ 2) ^ 2 by nlinarith [hu3]]
    exact Real.sqrt_sq (sq_nonneg u)
  rw [hinner, Real.sqrt_sq hu.le]

end LargestTypicalDegrees
