import CosineSquareSeries
import FiniteFourier

/-!
# The discrete `H^(1/2)` energy

This module evaluates the inverse-square weighted energy of shifts of a
finitely supported real sequence as a Fourier integral.  It also proves the
uniform shift bound needed for the Tonelli interchange.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The real-character formula for Fourier monomials at a real angle. -/
theorem fourier_real_character (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The squared modulus of a unit-modulus character minus one. -/
theorem norm_fourier_sub_one_sq (n : ℤ) (θ : ℝ) :
    ‖fourier n (θ : AddCircle (2 * Real.pi)) - 1‖ ^ 2 =
      2 - 2 * Real.cos ((n : ℝ) * θ) := by
  rw [fourier_real_character, Complex.sq_norm, Complex.normSq_apply,
    Complex.exp_mul_I]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  have hs := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
  nlinarith

/-- Pointwise trigonometric form of the shifted Fourier norm. -/
theorem norm_fourierShift_sq (h : ℤ) (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    ‖fourierShift h F θ‖ ^ 2 =
      (2 - 2 * Real.cos ((h : ℝ) * θ)) * ‖F θ‖ ^ 2 := by
  rw [fourierShift_apply, norm_mul, mul_pow, norm_fourier_sub_one_sq,
    Int.cast_neg, neg_mul, Real.cos_neg]

/-- The scalar shift weight is between zero and four. -/
theorem shiftWeight_nonneg (h : ℤ) (θ : ℝ) : 0 ≤ 2 - 2 * Real.cos ((h : ℝ) * θ) := by
  linarith [Real.cos_le_one ((h : ℝ) * θ)]

theorem shiftWeight_le_four (h : ℤ) (θ : ℝ) : 2 - 2 * Real.cos ((h : ℝ) * θ) ≤ 4 := by
  linarith [Real.neg_one_le_cos ((h : ℝ) * θ)]

/-- Uniform `ℓ²` bound for every shift of a finitely supported sequence. -/
theorem shift_l2_le_four_mul (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (h : ℤ) :
    (∑' n : ℤ, (u (n + h) - u n) ^ 2) ≤ 4 * ∑' n : ℤ, u n ^ 2 := by
  let F := finiteFourier s u
  rw [finiteFourier_shift_parseval s u hu h]
  have hInt : (∫ θ in (-Real.pi)..Real.pi, ‖fourierShift h F θ‖ ^ 2) ≤
      ∫ θ in (-Real.pi)..Real.pi, 4 * ‖F θ‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    · exact (by fun_prop : Continuous fun θ : ℝ => ‖fourierShift h F θ‖ ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ => 4 * ‖F θ‖ ^ 2).intervalIntegrable _ _
    · intro θ hθ
      rw [norm_fourierShift_sq]
      exact mul_le_mul_of_nonneg_right (shiftWeight_le_four h θ) (sq_nonneg _)
  have hnorm : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖fourierShift h F θ‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, 4 * ‖F θ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hInt hnorm
    _ = 4 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = 4 * ∑ n ∈ s, u n ^ 2 := by rw [finiteFourier_parseval s u]
    _ = 4 * ∑' n : ℤ, u n ^ 2 := by
      rw [tsum_eq_sum (s := s) (fun n hn => by simp [hu n hn])]

/-- The discrete homogeneous `H^(1/2)` energy from the paper. -/
noncomputable def hHalfEnergy (u : ℤ → ℝ) : ℝ :=
  ∑' h : ℕ, 1 / (h : ℝ) ^ 2 * ∑' j : ℤ, (u (j + (h : ℤ)) - u j) ^ 2

/-- Finiteness of the discrete `H^(1/2)` energy for finite support. -/
theorem summable_hHalfEnergy_terms (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) :
    Summable (fun h : ℕ => 1 / (h : ℝ) ^ 2 *
      ∑' j : ℤ, (u (j + (h : ℤ)) - u j) ^ 2) := by
  let A : ℝ := 4 * ∑' j : ℤ, u j ^ 2
  have hmaj : Summable (fun h : ℕ => A * (1 / (h : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num) |>.mul_left A
  apply Summable.of_nonneg_of_le (f := fun h : ℕ => A * (1 / (h : ℝ) ^ 2))
  · intro h
    positivity
  · intro h
    have hb := shift_l2_le_four_mul s u hu (h : ℤ)
    have hw : (0 : ℝ) ≤ 1 / (h : ℝ) ^ 2 := by positivity
    calc
      1 / (h : ℝ) ^ 2 * ∑' j : ℤ, (u (j + (h : ℤ)) - u j) ^ 2 ≤
          1 / (h : ℝ) ^ 2 * (4 * ∑' j : ℤ, u j ^ 2) :=
        mul_le_mul_of_nonneg_left hb hw
      _ = A * (1 / (h : ℝ) ^ 2) := by dsimp [A]; ring
  · exact hmaj

/-- The weighted shifted integrand used in the Tonelli step. -/
noncomputable def weightedShiftIntegrand (F : C(AddCircle (2 * Real.pi), ℂ))
    (h : ℕ) (θ : ℝ) : ℝ :=
  1 / (h : ℝ) ^ 2 * ‖fourierShift (h : ℤ) F θ‖ ^ 2

/-- One weighted shift, before interchanging the sum and the integral. -/
theorem weighted_shift_parseval (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (h : ℕ) :
    1 / (h : ℝ) ^ 2 * ∑' j : ℤ, (u (j + (h : ℤ)) - u j) ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        weightedShiftIntegrand (finiteFourier s u) h θ := by
  rw [finiteFourier_shift_parseval s u hu (h : ℤ)]
  unfold weightedShiftIntegrand
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Pointwise evaluation of the summed weighted shift integrands. -/
theorem tsum_weightedShiftIntegrand (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    (∑' h : ℕ, weightedShiftIntegrand F h θ) = shiftSquareKernel θ * ‖F θ‖ ^ 2 := by
  unfold weightedShiftIntegrand shiftSquareKernel
  simp_rw [norm_fourierShift_sq, Int.cast_natCast, ← mul_assoc]
  rw [tsum_mul_right]

/-- Every weighted shifted integrand is integrable on the fundamental interval. -/
theorem integrable_weightedShiftIntegrand (F : C(AddCircle (2 * Real.pi), ℂ)) (h : ℕ) :
    MeasureTheory.Integrable (weightedShiftIntegrand F h)
      (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  unfold weightedShiftIntegrand
  exact (by fun_prop : Continuous fun θ : ℝ =>
    1 / (h : ℝ) ^ 2 * ‖fourierShift (h : ℤ) F θ‖ ^ 2).integrableOn_Ioc

/-- Summability of the integral norms, with the explicit majorant
`8π * (∑' j, u j ^ 2) / h²`. -/
theorem summable_integral_norm_weightedShiftIntegrand (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) :
    Summable (fun h : ℕ => ∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖weightedShiftIntegrand (finiteFourier s u) h θ‖) := by
  let A : ℝ := 8 * Real.pi * ∑' j : ℤ, u j ^ 2
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm (h : ℕ) :
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖weightedShiftIntegrand (finiteFourier s u) h θ‖) =
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, weightedShiftIntegrand (finiteFourier s u) h θ := by
    apply integral_congr_ae
    filter_upwards with θ
    exact Real.norm_of_nonneg (by unfold weightedShiftIntegrand; positivity)
  have hbound (h : ℕ) :
      (∫ θ in Set.Ioc (-Real.pi) Real.pi, weightedShiftIntegrand (finiteFourier s u) h θ) ≤
        A * (1 / (h : ℝ) ^ 2) := by
    have H := weighted_shift_parseval s u hu h
    rw [intervalIntegral.integral_of_le hle] at H
    let I : ℝ := ∫ θ in Set.Ioc (-Real.pi) Real.pi,
      weightedShiftIntegrand (finiteFourier s u) h θ
    let D : ℝ := ∑' j : ℤ, (u (j + (h : ℤ)) - u j) ^ 2
    have hEq : I = (2 * Real.pi) * ((1 / (h : ℝ) ^ 2) * D) := by
      calc
        I = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * I) := by
          field_simp [Real.pi_ne_zero]
        _ = (2 * Real.pi) * ((1 / (h : ℝ) ^ 2) * D) := by rw [← H]
    have hb := shift_l2_le_four_mul s u hu (h : ℤ)
    have hw : (0 : ℝ) ≤ 1 / (h : ℝ) ^ 2 := by positivity
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    change I ≤ A * (1 / (h : ℝ) ^ 2)
    calc
      I = (2 * Real.pi) * ((1 / (h : ℝ) ^ 2) * D) := hEq
      _ ≤ (2 * Real.pi) * ((1 / (h : ℝ) ^ 2) * (4 * ∑' j : ℤ, u j ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hpi
        exact mul_le_mul_of_nonneg_left hb hw
      _ = A * (1 / (h : ℝ) ^ 2) := by dsimp [A]; ring
  have hmaj : Summable (fun h : ℕ => A * (1 / (h : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num) |>.mul_left A
  simp_rw [hnorm]
  exact Summable.of_nonneg_of_le
    (fun h => integral_nonneg (fun θ => by unfold weightedShiftIntegrand; positivity))
    hbound hmaj

/-- **Fourier evaluation of the discrete `H^(1/2)` energy.**  No truncation or
additional analytic hypothesis is needed beyond finite support. -/
theorem hHalfEnergy_eq_fourier (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) :
    hHalfEnergy u = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold hHalfEnergy
  simp_rw [weighted_shift_parseval s u hu]
  rw [tsum_mul_left]
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [integral_tsum_of_summable_integral_norm
    (fun h => integrable_weightedShiftIntegrand (finiteFourier s u) h)
    (summable_integral_norm_weightedShiftIntegrand s u hu)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  change (∑' h : ℕ, weightedShiftIntegrand (finiteFourier s u) h θ) =
    (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2
  rw [tsum_weightedShiftIntegrand, shiftSquareKernel_eq]
  rw [abs_le]
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

end LargestTypicalDegrees
