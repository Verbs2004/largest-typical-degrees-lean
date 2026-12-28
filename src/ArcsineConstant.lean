import Mathlib

/-!
# Exact evaluation of the Sturmian reference constants

This file develops the finite trigonometric/integral part of Lemma 4.3 of
"The largest and typical degrees of the symmetric group".  It is independent
of the global rounding argument.
-/

open scoped BigOperators Real Nat
open Finset Filter Topology
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The elementary integral occurring after splitting the arcsine profile into
`h` fractional-part intervals. -/
theorem integral_quadratic_sin (alpha beta : ℝ) (hbeta : beta ≠ 0) :
    (∫ v in (0 : ℝ)..1, v * (1 - v) * sin (alpha + beta * v)) =
      -(sin (alpha + beta) + sin alpha) / beta ^ 2 +
        2 * (cos alpha - cos (alpha + beta)) / beta ^ 3 := by
  let F : ℝ → ℝ := fun v =>
    -(v * (1 - v)) * cos (alpha + beta * v) / beta +
      (1 - 2 * v) * sin (alpha + beta * v) / beta ^ 2 -
        2 * cos (alpha + beta * v) / beta ^ 3
  have hderiv : ∀ v : ℝ, HasDerivAt F
      (v * (1 - v) * sin (alpha + beta * v)) v := by
    intro v
    dsimp [F]
    convert! (((((hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub
      (hasDerivAt_id v))).neg.mul
        ((hasDerivAt_const v alpha).add
          ((hasDerivAt_const v beta).mul (hasDerivAt_id v))).cos).div_const beta).add
      (((((hasDerivAt_const v (1 : ℝ)).sub
        ((hasDerivAt_const v (2 : ℝ)).mul (hasDerivAt_id v))).mul
        ((hasDerivAt_const v alpha).add
          ((hasDerivAt_const v beta).mul (hasDerivAt_id v))).sin).div_const
            (beta ^ 2)))).sub
      (((hasDerivAt_const v (2 : ℝ)).mul
        ((hasDerivAt_const v alpha).add
          ((hasDerivAt_const v beta).mul (hasDerivAt_id v))).cos).div_const
            (beta ^ 3)) using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, id_eq]
    field_simp [hbeta]
    simp [id]
    ring
  have hcont : ContinuousOn (fun v : ℝ => v * (1 - v) * sin (alpha + beta * v))
      (Set.uIcc (0 : ℝ) 1) := by fun_prop
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hderiv v) hcont.intervalIntegrable
  rw [heq]
  dsimp [F]
  norm_num
  field_simp [hbeta]
  ring

/-- The finite sine sum behind the cotangent term in `A_h`. -/
theorem sum_sin_pi_div (h : ℕ) (hh : 1 ≤ h) :
    (∑ k ∈ range h, sin (π / (h : ℝ) * (k : ℝ))) = cot (π / (2 * (h : ℝ))) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  have hhalfpos : 0 < π / (2 * (h : ℝ)) := div_pos pi_pos (by positivity)
  have hhalf_le : π / (2 * (h : ℝ)) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_pos]
  have hhalfpi : π / (2 * (h : ℝ)) < π :=
    hhalf_le.trans_lt (by linarith [pi_pos])
  have hsne : sin (π / (2 * (h : ℝ))) ≠ 0 :=
    ne_of_gt (sin_pos_of_pos_of_lt_pi hhalfpos hhalfpi)
  have hs := Real.sin_mul_sum_sin h (π / (h : ℝ)) 0
  simp only [add_zero] at hs
  rw [show (h : ℝ) * (π / (h : ℝ)) / 2 = π / 2 by field_simp,
    show ((h : ℝ) - 1) * (π / (h : ℝ)) / 2 = π / 2 - π / (2 * (h : ℝ)) by
      field_simp,
    Real.sin_pi_div_two, Real.sin_pi_div_two_sub, one_mul] at hs
  rw [Real.cot_eq_cos_div_sin]
  apply (eq_div_iff hsne).2
  simpa [mul_comm, div_eq_mul_inv, mul_assoc] using hs

/-- One rescaled fractional-part cell in the arcsine-profile integral. -/
noncomputable def sturmianCellIntegral (h : ℕ) (k : ℕ) : ℝ :=
  ∫ v in (0 : ℝ)..1,
    v * (1 - v) * sin (π / (h : ℝ) * (k : ℝ) + π / (h : ℝ) * v)

/-- The finite sum in the paper's evaluation of `A_h`, before the two
trigonometric telescoping steps. -/
noncomputable def sturmianCellSum (h : ℕ) : ℝ :=
  (2 * π / (h : ℝ)) * ∑ k ∈ range h, sturmianCellIntegral h k

theorem sturmianCellIntegral_eq (h : ℕ) (hh : 1 ≤ h) (k : ℕ) :
    sturmianCellIntegral h k =
      -(sin (π / (h : ℝ) * ((k : ℝ) + 1)) + sin (π / (h : ℝ) * (k : ℝ))) /
          (π / (h : ℝ)) ^ 2 +
        2 * (cos (π / (h : ℝ) * (k : ℝ)) -
          cos (π / (h : ℝ) * ((k : ℝ) + 1))) / (π / (h : ℝ)) ^ 3 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have ha : π / (h : ℝ) ≠ 0 := ne_of_gt (div_pos pi_pos hh0)
  rw [sturmianCellIntegral, integral_quadratic_sin _ _ ha]
  have hk : π / (h : ℝ) * (k : ℝ) + π / (h : ℝ) =
      π / (h : ℝ) * ((k : ℝ) + 1) := by ring
  rw [hk]

/-- Exact closed form of the finite cell sum in Lemma 4.3(1). -/
theorem sturmianCellSum_eq (h : ℕ) (hh : 1 ≤ h) :
    sturmianCellSum h =
      8 * (h : ℝ) ^ 2 / π ^ 2 - 4 * (h : ℝ) / π * cot (π / (2 * (h : ℝ))) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  unfold sturmianCellSum
  simp_rw [sturmianCellIntegral_eq h hh]
  set a : ℝ := π / (h : ℝ) with ha_def
  have ha0 : a ≠ 0 := by dsimp [a]; positivity
  have hah : a * (h : ℝ) = π := by dsimp [a]; field_simp
  have hs := sum_sin_pi_div h hh
  change (∑ k ∈ range h, sin (a * (k : ℝ))) = cot (π / (2 * (h : ℝ))) at hs
  have hcos : (∑ k ∈ range h,
      (cos (a * (k : ℝ)) - cos (a * ((k : ℝ) + 1)))) = 2 := by
    have ht := Finset.sum_range_sub' (fun k : ℕ => cos (a * (k : ℝ))) h
    simpa [Nat.cast_add, Nat.cast_one, hah, one_add_one_eq_two] using ht
  have hshift : (∑ k ∈ range h, sin (a * ((k : ℝ) + 1))) =
      ∑ k ∈ range h, sin (a * (k : ℝ)) := by
    have ht := Finset.sum_range_sub (fun k : ℕ => sin (a * (k : ℝ))) h
    have ht0 : (∑ k ∈ range h,
        (sin (a * ((k : ℝ) + 1)) - sin (a * (k : ℝ)))) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one, hah] using ht
    rw [Finset.sum_sub_distrib] at ht0
    exact sub_eq_zero.mp ht0
  have hpair : (∑ k ∈ range h,
      (sin (a * ((k : ℝ) + 1)) + sin (a * (k : ℝ)))) =
      2 * cot (π / (2 * (h : ℝ))) := by
    rw [Finset.sum_add_distrib, hshift, hs]
    ring
  have hsum : (∑ k ∈ range h,
      (-(sin (a * ((k : ℝ) + 1)) + sin (a * (k : ℝ))) / a ^ 2 +
        2 * (cos (a * (k : ℝ)) - cos (a * ((k : ℝ) + 1))) / a ^ 3)) =
      -(2 * cot (π / (2 * (h : ℝ)))) / a ^ 2 + 2 * 2 / a ^ 3 := by
    calc
      _ = -(∑ k ∈ range h,
          (sin (a * ((k : ℝ) + 1)) + sin (a * (k : ℝ)))) / a ^ 2 +
          2 * (∑ k ∈ range h,
            (cos (a * (k : ℝ)) - cos (a * ((k : ℝ) + 1)))) / a ^ 3 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_div, Finset.mul_sum, neg_div, Finset.sum_neg_distrib]
      _ = _ := by rw [hpair, hcos]
  rw [hsum]
  dsimp [a]
  field_simp [hhne, pi_ne_zero]
  ring

/-- The periodic rounding quadratic `q(x) = {x}(1-{x})`. -/
noncomputable def periodicRoundingQ (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

/-- The rounding integral after the substitution `x = 2 cos (πu)` in the
paper's definition of `A_h`. -/
noncomputable def sturmianRoundingIntegral (h : ℕ) : ℝ :=
  2 * π * ∫ u in (0 : ℝ)..1, periodicRoundingQ ((h : ℝ) * u) * sin (π * u)

lemma periodicRoundingQ_nonneg (x : ℝ) : 0 ≤ periodicRoundingQ x := by
  exact mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

lemma periodicRoundingQ_le_one (x : ℝ) : periodicRoundingQ x ≤ 1 := by
  unfold periodicRoundingQ
  nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]

lemma intervalIntegrable_periodicRoundingQ_mul_sin (h : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => periodicRoundingQ ((h : ℝ) * u) * sin (π * u))
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (show MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => periodicRoundingQ ((h : ℝ) * u) * sin (π * u)) MeasureTheory.volume by
        unfold periodicRoundingQ
        fun_prop)
  filter_upwards [] with u
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (periodicRoundingQ_nonneg ((h : ℝ) * u))]
  calc
    periodicRoundingQ ((h : ℝ) * u) * |sin (π * u)| ≤ 1 * 1 :=
      mul_le_mul (periodicRoundingQ_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On the `k`-th cell, the periodic rounding quadratic is the ordinary
quadratic in the shifted variable.  This also holds at both endpoints. -/
lemma periodicRoundingQ_on_cell {h k : ℕ} (hh : 1 ≤ h) {u : ℝ}
    (hu : u ∈ Set.Icc ((k : ℝ) / (h : ℝ)) (((k : ℝ) + 1) / (h : ℝ))) :
    periodicRoundingQ ((h : ℝ) * u) =
      ((h : ℝ) * u - (k : ℝ)) * (1 - ((h : ℝ) * u - (k : ℝ))) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hl := (div_le_iff₀ hh0).mp hu.1
  have hr := (le_div_iff₀ hh0).mp hu.2
  have hy0 : 0 ≤ (h : ℝ) * u - (k : ℝ) := by nlinarith
  have hy1 : (h : ℝ) * u - (k : ℝ) ≤ 1 := by nlinarith
  have hfrac : Int.fract ((h : ℝ) * u - (k : ℝ)) = Int.fract ((h : ℝ) * u) :=
    Int.fract_sub_natCast _ k
  by_cases hy : (h : ℝ) * u - (k : ℝ) = 1
  · have hf : Int.fract ((h : ℝ) * u) = 0 := by
      rw [← hfrac, hy]
      simp
    simp [periodicRoundingQ, hf, hy]
  · have hylt : (h : ℝ) * u - (k : ℝ) < 1 := lt_of_le_of_ne hy1 hy
    have hf : Int.fract ((h : ℝ) * u - (k : ℝ)) = (h : ℝ) * u - (k : ℝ) :=
      Int.fract_eq_self.mpr ⟨hy0, hylt⟩
    unfold periodicRoundingQ
    rw [← hfrac, hf]

lemma integral_affine_cell {h : ℕ} (hh : 1 ≤ h) (k : ℕ) (G : ℝ → ℝ) :
    (∫ v in (0 : ℝ)..1, G ((h : ℝ)⁻¹ * v + (k : ℝ) / (h : ℝ))) =
      (h : ℝ) * ∫ u in (k : ℝ) / (h : ℝ)..(((k : ℝ) + 1) / (h : ℝ)), G u := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  have hm := intervalIntegral.integral_comp_mul_left
    (fun x => G (x + (k : ℝ) / (h : ℝ))) (a := (0 : ℝ)) (b := 1)
    (c := (h : ℝ)⁻¹) (inv_ne_zero hhne)
  rw [intervalIntegral.integral_comp_add_right] at hm
  simp only [inv_inv, smul_eq_mul, mul_zero, mul_one, zero_add] at hm
  convert hm using 1
  all_goals ring_nf

lemma sturmianCellIntegral_eq_mul_rounding {h k : ℕ} (hh : 1 ≤ h) :
    sturmianCellIntegral h k =
      (h : ℝ) * ∫ u in (k : ℝ) / (h : ℝ)..(((k : ℝ) + 1) / (h : ℝ)),
        periodicRoundingQ ((h : ℝ) * u) * sin (π * u) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  let G : ℝ → ℝ := fun u =>
    ((h : ℝ) * u - (k : ℝ)) * (1 - ((h : ℝ) * u - (k : ℝ))) * sin (π * u)
  have hleft : (∫ v in (0 : ℝ)..1,
      G ((h : ℝ)⁻¹ * v + (k : ℝ) / (h : ℝ))) = sturmianCellIntegral h k := by
    apply intervalIntegral.integral_congr
    intro v _
    have hy : (h : ℝ) * ((h : ℝ)⁻¹ * v + (k : ℝ) / (h : ℝ)) - (k : ℝ) = v := by
      field_simp [hhne]
      ring
    have htrig : π * ((h : ℝ)⁻¹ * v + (k : ℝ) / (h : ℝ)) =
        π / (h : ℝ) * (k : ℝ) + π / (h : ℝ) * v := by
      field_simp [hhne]
      ring
    dsimp [G, sturmianCellIntegral]
    rw [hy, htrig]
  have hcell : (k : ℝ) / (h : ℝ) ≤ ((k : ℝ) + 1) / (h : ℝ) := by
    gcongr
    norm_num
  calc
    sturmianCellIntegral h k = ∫ v in (0 : ℝ)..1,
        G ((h : ℝ)⁻¹ * v + (k : ℝ) / (h : ℝ)) := hleft.symm
    _ = (h : ℝ) * ∫ u in (k : ℝ) / (h : ℝ)..(((k : ℝ) + 1) / (h : ℝ)),
        G u := integral_affine_cell hh k G
    _ = (h : ℝ) * ∫ u in (k : ℝ) / (h : ℝ)..(((k : ℝ) + 1) / (h : ℝ)),
        periodicRoundingQ ((h : ℝ) * u) * sin (π * u) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Set.Icc ((k : ℝ) / (h : ℝ)) (((k : ℝ) + 1) / (h : ℝ)) := by
        simpa [Set.uIcc_of_le hcell] using hu
      dsimp [G]
      rw [periodicRoundingQ_on_cell hh hu']

/-- The periodic rounding integral is the finite cell sum evaluated above. -/
theorem sturmianRoundingIntegral_eq_cellSum {h : ℕ} (hh : 1 ≤ h) :
    sturmianRoundingIntegral h = sturmianCellSum h := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le zero_lt_one hhR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u : ℝ => periodicRoundingQ ((h : ℝ) * u) * sin (π * u))
    (a := fun k : ℕ => (k : ℝ) / (h : ℝ)) (n := h)
    (fun k _ => intervalIntegrable_periodicRoundingQ_mul_sin h _ _)
  simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one, div_self hhne] at hsplit
  unfold sturmianRoundingIntegral sturmianCellSum
  rw [← hsplit]
  simp_rw [sturmianCellIntegral_eq_mul_rounding hh]
  rw [← Finset.mul_sum]
  field_simp [hhne]

/-- Exact evaluation of the periodic Sturmian rounding integral `A_h`. -/
theorem sturmianRoundingIntegral_eq {h : ℕ} (hh : 1 ≤ h) :
    sturmianRoundingIntegral h =
      8 * (h : ℝ) ^ 2 / π ^ 2 - 4 * (h : ℝ) / π * cot (π / (2 * (h : ℝ))) := by
  rw [sturmianRoundingIntegral_eq_cellSum hh, sturmianCellSum_eq h hh]

lemma periodicRoundingQ_le_quarter (x : ℝ) : periodicRoundingQ x ≤ 1 / 4 := by
  unfold periodicRoundingQ
  nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

lemma sin_pi_mul_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) : 0 ≤ sin (π * u) := by
  apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hu.1)
  have h := mul_le_mul_of_nonneg_left hu.2 pi_pos.le
  simpa using h

lemma integral_sin_pi_zero_one : (∫ u in (0 : ℝ)..1, sin (π * u)) = 2 / π := by
  rw [intervalIntegral.integral_comp_mul_left _ pi_ne_zero]
  simp only [mul_zero, mul_one, integral_sin, cos_zero, cos_pi, smul_eq_mul]
  field_simp [pi_ne_zero]
  ring

/-- The rounding integral is nonnegative. -/
theorem sturmianRoundingIntegral_nonneg (h : ℕ) : 0 ≤ sturmianRoundingIntegral h := by
  unfold sturmianRoundingIntegral
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact mul_nonneg (periodicRoundingQ_nonneg _) (sin_pi_mul_nonneg_of_mem_Icc hu)

/-- The rounding integral is at most one, the uniform bound used when
summing the reference energy over all lags. -/
theorem sturmianRoundingIntegral_le_one (h : ℕ) : sturmianRoundingIntegral h ≤ 1 := by
  have hsInt : (∫ u in (0 : ℝ)..1,
      periodicRoundingQ ((h : ℝ) * u) * sin (π * u)) ≤
      ∫ u in (0 : ℝ)..1, (1 / 4) * sin (π * u) := by
    apply intervalIntegral.integral_mono_on (hab := zero_le_one)
      (hf := intervalIntegrable_periodicRoundingQ_mul_sin h 0 1)
      (hg := (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun u : ℝ => (1 / 4) * sin (π * u)) MeasureTheory.volume 0 1))
    intro u hu
    exact mul_le_mul_of_nonneg_right (periodicRoundingQ_le_quarter _)
      (sin_pi_mul_nonneg_of_mem_Icc hu)
  rw [intervalIntegral.integral_const_mul, integral_sin_pi_zero_one] at hsInt
  unfold sturmianRoundingIntegral
  calc
    2 * π * _ ≤ 2 * π * ((1 / 4) * (2 / π)) :=
      mul_le_mul_of_nonneg_left hsInt (by positivity)
    _ = 1 := by field_simp [pi_ne_zero]; ring

end LargestTypicalDegrees.ExactEvaluations
