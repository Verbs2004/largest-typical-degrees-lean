import FourierDual
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Logarithmic `H^(1/2)` height estimate

The first Fourier moment is bounded by four times the discrete energy.  A
weighted Hölder inequality then bounds every coefficient difference by
`π⁻¹ √S(u) √(1 + 8 log (πr))`, where `r` is the distance between the sites.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Every Fourier character has pointwise modulus one. -/
theorem norm_fourier_pointwise (n : ℤ) (x : AddCircle (2 * Real.pi)) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- A finite Fourier polynomial is bounded by the `ℓ¹` norm of its coefficients. -/
theorem norm_finiteFourier_le (s : Finset ℤ) (u : ℤ → ℝ) (x : AddCircle (2 * Real.pi)) :
    ‖finiteFourier s u x‖ ≤ ∑ j ∈ s, |u j| := by
  rw [finiteFourier_apply]
  calc
    _ ≤ ∑ j ∈ s, ‖(u j : ℂ) * fourier j x‖ := norm_sum_le _ _
    _ = ∑ j ∈ s, |u j| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_mul, norm_fourier_pointwise, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The first absolute Fourier moment. -/
noncomputable def fourierFirstMoment (F : C(AddCircle (2 * Real.pi), ℂ)) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, |θ| * ‖F θ‖ ^ 2

theorem fourierFirstMoment_nonneg (F : C(AddCircle (2 * Real.pi), ℂ)) :
    0 ≤ fourierFirstMoment F := by
  unfold fourierFirstMoment
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    (fun θ hθ => by positivity)

/-- The first Fourier moment is at most four times the discrete energy. -/
theorem fourierFirstMoment_le_four_hHalfEnergy (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) :
    fourierFirstMoment (finiteFourier s u) ≤ 4 * hHalfEnergy u := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmono : (∫ θ in (-Real.pi)..Real.pi,
        (Real.pi * |θ| / 2) * ‖finiteFourier s u θ‖ ^ 2) ≤
      ∫ θ in (-Real.pi)..Real.pi,
        (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (Real.pi * |θ| / 2) * ‖finiteFourier s u θ‖ ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2).intervalIntegrable _ _
    · intro θ hθ
      have habs : |θ| ≤ Real.pi := by rw [abs_le]; exact ⟨hθ.1, hθ.2⟩
      have hsq : θ ^ 2 ≤ Real.pi * |θ| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg θ]
      have hpoint : Real.pi * |θ| / 2 ≤ Real.pi * |θ| - θ ^ 2 / 2 := by linarith
      exact mul_le_mul_of_nonneg_right hpoint (sq_nonneg _)
  rw [hHalfEnergy_eq_fourier s u hu]
  have hnorm : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmono hnorm
  have heq : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (Real.pi * |θ| / 2) * ‖finiteFourier s u θ‖ ^ 2 =
      (1 / 4 : ℝ) * fourierFirstMoment (finiteFourier s u) := by
    unfold fourierFirstMoment
    rw [show (fun θ : ℝ => (Real.pi * |θ| / 2) * ‖finiteFourier s u θ‖ ^ 2) =
      (fun θ : ℝ => (Real.pi / 2) * (|θ| * ‖finiteFourier s u θ‖ ^ 2)) by
        funext θ; ring]
    rw [intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq] at hmul
  unfold fourierFirstMoment at *
  linarith

/-- Twice the energy is at most the first Fourier moment. -/
theorem two_hHalfEnergy_le_fourierFirstMoment (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) :
    2 * hHalfEnergy u ≤ fourierFirstMoment (finiteFourier s u) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmono : (∫ θ in (-Real.pi)..Real.pi,
        (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2) ≤
      ∫ θ in (-Real.pi)..Real.pi,
        (Real.pi * |θ|) * ‖finiteFourier s u θ‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s u θ‖ ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (Real.pi * |θ|) * ‖finiteFourier s u θ‖ ^ 2).intervalIntegrable _ _
    · intro θ hθ
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg θ]) (sq_nonneg _)
  rw [hHalfEnergy_eq_fourier s u hu]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  have heq : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (Real.pi * |θ|) * ‖finiteFourier s u θ‖ ^ 2 =
      (1 / 2 : ℝ) * fourierFirstMoment (finiteFourier s u) := by
    unfold fourierFirstMoment
    rw [show (fun θ : ℝ => (Real.pi * |θ|) * ‖finiteFourier s u θ‖ ^ 2) =
      (fun θ : ℝ => Real.pi * (|θ| * ‖finiteFourier s u θ‖ ^ 2)) by
        funext θ; ring]
    rw [intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
  rw [heq] at hmul
  linarith

/-- Modulus of the difference of two Fourier characters. -/
noncomputable def characterDifferenceModulus (j j₀ : ℤ) (θ : ℝ) : ℝ :=
  ‖fourier (-j) (θ : AddCircle (2 * Real.pi)) - fourier (-j₀) (θ : AddCircle (2 * Real.pi))‖

/-- Factoring the character difference identifies it with a single increment. -/
theorem characterDifferenceModulus_eq (j j₀ : ℤ) (θ : ℝ) :
    characterDifferenceModulus j j₀ θ =
      ‖fourier (j - j₀) (θ : AddCircle (2 * Real.pi)) - 1‖ := by
  unfold characterDifferenceModulus
  have hfun : fourier (-j) (θ : AddCircle (2 * Real.pi)) - fourier (-j₀) (θ : AddCircle (2 * Real.pi)) =
      fourier (-j) (θ : AddCircle (2 * Real.pi)) *
        (1 - fourier (j - j₀) (θ : AddCircle (2 * Real.pi))) := by
    rw [mul_sub, mul_one, ← fourier_add]
    congr 1
    ring
  rw [hfun, norm_mul, norm_fourier_pointwise, one_mul, norm_sub_rev]

/-- Squared dual weight of a character difference. -/
theorem characterDifferenceModulus_sq_div_abs (j j₀ : ℤ) (θ : ℝ) :
    characterDifferenceModulus j j₀ θ ^ 2 / |θ| = characterDualWeight (j - j₀) θ := by
  rw [characterDifferenceModulus_eq]
  rfl

/-- The weighted modulus used on the Fourier side of Hölder's inequality. -/
noncomputable def weightedFourierModulus (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) : ℝ :=
  √|θ| * ‖F θ‖

/-- The character-difference modulus used on the dual side. -/
noncomputable def normalizedCharacterModulus (j j₀ : ℤ) (θ : ℝ) : ℝ :=
  characterDifferenceModulus j j₀ θ / √|θ|

theorem weightedFourierModulus_nonneg (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    0 ≤ weightedFourierModulus F θ := by
  unfold weightedFourierModulus
  positivity

theorem normalizedCharacterModulus_nonneg (j j₀ : ℤ) (θ : ℝ) :
    0 ≤ normalizedCharacterModulus j j₀ θ := by
  unfold normalizedCharacterModulus characterDifferenceModulus
  positivity

theorem weightedFourierModulus_sq (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    weightedFourierModulus F θ ^ 2 = |θ| * ‖F θ‖ ^ 2 := by
  unfold weightedFourierModulus
  rw [mul_pow, Real.sq_sqrt (abs_nonneg θ)]

theorem normalizedCharacterModulus_sq (j j₀ : ℤ) (θ : ℝ) :
    normalizedCharacterModulus j j₀ θ ^ 2 = characterDualWeight (j - j₀) θ := by
  unfold normalizedCharacterModulus
  rw [div_pow, Real.sq_sqrt (abs_nonneg θ), characterDifferenceModulus_sq_div_abs]

/-- The product of the two Hölder functions is the original product, including
at the removable singularity `θ = 0`. -/
theorem weightedFourierModulus_mul_normalized (F : C(AddCircle (2 * Real.pi), ℂ))
    (j j₀ : ℤ) (θ : ℝ) :
    weightedFourierModulus F θ * normalizedCharacterModulus j j₀ θ =
      characterDifferenceModulus j j₀ θ * ‖F θ‖ := by
  by_cases hθ : θ = 0
  · subst θ
    simp [weightedFourierModulus, normalizedCharacterModulus, characterDifferenceModulus]
  · have hs : √|θ| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.mpr hθ)
    unfold weightedFourierModulus normalizedCharacterModulus
    field_simp [hs]

/-- Lipschitz bound for the difference of the two characters. -/
theorem characterDifferenceModulus_le (j j₀ : ℤ) (θ : ℝ) :
    characterDifferenceModulus j j₀ θ ≤ |((j - j₀ : ℤ) : ℝ) * θ| := by
  rw [characterDifferenceModulus_eq]
  exact norm_fourier_sub_one_le (j - j₀) θ

/-- The normalized character factor is bounded by `|j-j₀| √|θ|`. -/
theorem normalizedCharacterModulus_le (j j₀ : ℤ) (θ : ℝ) :
    normalizedCharacterModulus j j₀ θ ≤ |((j - j₀ : ℤ) : ℝ)| * √|θ| := by
  by_cases hθ : θ = 0
  · subst θ
    simp [normalizedCharacterModulus, characterDifferenceModulus]
  · have hs : 0 < √|θ| := Real.sqrt_pos.2 (abs_pos.mpr hθ)
    have hb := characterDifferenceModulus_le j j₀ θ
    unfold normalizedCharacterModulus
    calc
      _ ≤ |((j - j₀ : ℤ) : ℝ) * θ| / √|θ| :=
        div_le_div_of_nonneg_right hb hs.le
      _ = |((j - j₀ : ℤ) : ℝ)| * √|θ| := by
        apply (div_eq_iff (ne_of_gt hs)).2
        rw [abs_mul]
        have hsq : √|θ| * √|θ| = |θ| := Real.mul_self_sqrt (abs_nonneg θ)
        rw [mul_assoc, hsq]

/-- `L²` membership of the weighted Fourier modulus on `[-π,π]`. -/
theorem memLp_weightedFourierModulus (s : Finset ℤ) (u : ℤ → ℝ) :
    MemLp (weightedFourierModulus (finiteFourier s u)) 2
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let C : ℝ := √Real.pi * ∑ j ∈ s, |u j|
  apply MemLp.of_bound (C := C)
  · unfold weightedFourierModulus
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have habs : |θ| ≤ Real.pi := by rw [abs_le]; exact ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_of_nonneg (weightedFourierModulus_nonneg _ _)]
    unfold weightedFourierModulus
    have hs : √|θ| ≤ √Real.pi := Real.sqrt_le_sqrt habs
    have hF := norm_finiteFourier_le s u (θ : AddCircle (2 * Real.pi))
    exact mul_le_mul hs hF (norm_nonneg _) (Real.sqrt_nonneg _)

/-- `L²` membership of the normalized character difference on `[-π,π]`. -/
theorem memLp_normalizedCharacterModulus (j j₀ : ℤ) :
    MemLp (normalizedCharacterModulus j j₀) 2
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let C : ℝ := |((j - j₀ : ℤ) : ℝ)| * √Real.pi
  apply MemLp.of_bound (C := C)
  · unfold normalizedCharacterModulus characterDifferenceModulus
    have hnum : Measurable (fun θ : ℝ =>
        ‖fourier (-j) (θ : AddCircle (2 * Real.pi)) -
          fourier (-j₀) (θ : AddCircle (2 * Real.pi))‖) := by fun_prop
    exact (hnum.div (by fun_prop : Measurable fun θ : ℝ => √|θ|)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have habs : |θ| ≤ Real.pi := by rw [abs_le]; exact ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_of_nonneg (normalizedCharacterModulus_nonneg _ _ _)]
    exact (normalizedCharacterModulus_le j j₀ θ).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) (abs_nonneg _))

/-- Fourier coefficients as normalized integrals on `[-π,π]`. -/
theorem finiteFourier_coeff_eq_intervalIntegral (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (n : ℤ) :
    (u n : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        fourier (-n) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ := by
  have hcoeff : fourierCoeff (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) n =
      (u n : ℂ) := by
    rw [fourierCoeff_finiteFourier]
    by_cases hn : n ∈ s
    · simp [hn]
    · simp [hn, hu n hn]
  rw [← hcoeff]
  have H := fourierCoeff_eq_intervalIntegral
    (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) n (-Real.pi)
  convert H using 1 <;> simp only [smul_eq_mul, Complex.real_smul, one_div] <;> push_cast <;> ring

/-- Weighted Hölder inequality for a character difference against a finite
Fourier polynomial. -/
theorem characterDifference_integral_le (s : Finset ℤ) (u : ℤ → ℝ) (j j₀ : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
        characterDifferenceModulus j j₀ θ * ‖finiteFourier s u θ‖) ≤
      √(fourierFirstMoment (finiteFourier s u)) *
        √(∫ θ in (-Real.pi)..Real.pi, characterDualWeight (j - j₀) θ) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (f := weightedFourierModulus (finiteFourier s u))
    (g := normalizedCharacterModulus j j₀)
    (Filter.Eventually.of_forall (fun θ => weightedFourierModulus_nonneg _ _))
    (Filter.Eventually.of_forall (fun θ => normalizedCharacterModulus_nonneg _ _ _))
    (by simpa using memLp_weightedFourierModulus s u)
    (by simpa using memLp_normalizedCharacterModulus j j₀)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at H
  simp_rw [weightedFourierModulus_mul_normalized, weightedFourierModulus_sq,
    normalizedCharacterModulus_sq] at H
  simp_rw [← intervalIntegral.integral_of_le hle] at H
  exact H

/-- The normalized coefficient-difference bound, before inserting the energy
and logarithmic dual estimates. -/
theorem abs_sub_le_normalized_firstMoment_dual (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (j j₀ : ℤ) :
    |u j - u j₀| ≤ (2 * Real.pi)⁻¹ *
      (√(fourierFirstMoment (finiteFourier s u)) *
        √(∫ θ in (-Real.pi)..Real.pi, characterDualWeight (j - j₀) θ)) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hInt (n : ℤ) : IntervalIntegrable (fun θ : ℝ =>
      fourier (-n) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ) volume
      (-Real.pi) Real.pi := by
    exact (by fun_prop : Continuous fun θ : ℝ =>
      fourier (-n) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ).intervalIntegrable _ _
  have hdiff : ((u j - u j₀ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (fourier (-j) (θ : AddCircle (2 * Real.pi)) -
          fourier (-j₀) (θ : AddCircle (2 * Real.pi))) * finiteFourier s u θ := by
    push_cast
    calc
      (u j : ℂ) - (u j₀ : ℂ) =
          (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
            fourier (-j) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ) -
          (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi,
            fourier (-j₀) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ) := by
        rw [finiteFourier_coeff_eq_intervalIntegral s u hu j,
          finiteFourier_coeff_eq_intervalIntegral s u hu j₀]
      _ = (2 * Real.pi : ℂ)⁻¹ * ((∫ θ in (-Real.pi)..Real.pi,
            fourier (-j) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ) -
          (∫ θ in (-Real.pi)..Real.pi,
            fourier (-j₀) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ)) := by ring
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          (fourier (-j) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ -
            fourier (-j₀) (θ : AddCircle (2 * Real.pi)) * finiteFourier s u θ) := by
        rw [intervalIntegral.integral_sub (hInt j) (hInt j₀)]
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro θ hθ
        ring
  have hI : ‖∫ θ in (-Real.pi)..Real.pi,
        (fourier (-j) (θ : AddCircle (2 * Real.pi)) -
          fourier (-j₀) (θ : AddCircle (2 * Real.pi))) * finiteFourier s u θ‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, characterDifferenceModulus j j₀ θ * ‖finiteFourier s u θ‖ := by
    calc
      _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖(fourier (-j) (θ : AddCircle (2 * Real.pi)) -
            fourier (-j₀) (θ : AddCircle (2 * Real.pi))) * finiteFourier s u θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact norm_mul _ _
  have hpiNorm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : |u j - u j₀| ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, characterDifferenceModulus j j₀ θ * ‖finiteFourier s u θ‖ := by
    calc
      |u j - u j₀| = ‖((u j - u j₀ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            (fourier (-j) (θ : AddCircle (2 * Real.pi)) -
              fourier (-j₀) (θ : AddCircle (2 * Real.pi))) * finiteFourier s u θ‖ := by rw [hdiff]
      _ = (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
            (fourier (-j) (θ : AddCircle (2 * Real.pi)) -
              fourier (-j₀) (θ : AddCircle (2 * Real.pi))) * finiteFourier s u θ‖ := by
        rw [norm_mul, norm_inv, hpiNorm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (by positivity)
  have hh := characterDifference_integral_le s u j j₀
  exact hnorm.trans (mul_le_mul_of_nonneg_left hh (by positivity))

/-- The discrete energy is nonnegative. -/
theorem hHalfEnergy_nonneg (u : ℤ → ℝ) : 0 ≤ hHalfEnergy u := by
  unfold hHalfEnergy
  apply tsum_nonneg
  intro h
  exact mul_nonneg (by positivity) (tsum_nonneg (fun j => sq_nonneg _))

/-- **Coefficient height bound at a prescribed distance.** -/
theorem abs_sub_le_sqrt_hHalfEnergy_mul_sqrt_log (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (j j₀ : ℤ) (hr : 1 ≤ j - j₀) :
    |u j - u j₀| ≤ Real.pi⁻¹ * √(hHalfEnergy u) *
      √(1 + 8 * Real.log (Real.pi * ((j - j₀ : ℤ) : ℝ))) := by
  let M := fourierFirstMoment (finiteFourier s u)
  let D := ∫ θ in (-Real.pi)..Real.pi, characterDualWeight (j - j₀) θ
  let E := hHalfEnergy u
  let L := 1 + 8 * Real.log (Real.pi * ((j - j₀ : ℤ) : ℝ))
  have hrR : (1 : ℝ) ≤ ((j - j₀ : ℤ) : ℝ) := by exact_mod_cast hr
  have hM : M ≤ 4 * E := fourierFirstMoment_le_four_hHalfEnergy s u hu
  have hD : D ≤ L := integral_characterDualWeight_neg_pi_pi_le (j - j₀) hr
  have hM0 : 0 ≤ M := fourierFirstMoment_nonneg _
  have hE0 : 0 ≤ E := hHalfEnergy_nonneg _
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      (fun θ hθ => characterDualWeight_nonneg _ _)
  have hL0 : 0 ≤ L := by
    have hp := Real.pi_gt_three
    have hlog : 0 ≤ Real.log (Real.pi * ((j - j₀ : ℤ) : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    dsimp [L]
    linarith
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hMsqrt : √M ≤ 2 * √E := by
    calc
      √M ≤ √(4 * E) := Real.sqrt_le_sqrt hM
      _ = 2 * √E := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hDsqrt : √D ≤ √L := Real.sqrt_le_sqrt hD
  have hprod : √M * √D ≤ (2 * √E) * √L :=
    mul_le_mul hMsqrt hDsqrt (Real.sqrt_nonneg _) (by positivity)
  have hmain := abs_sub_le_normalized_firstMoment_dual s u hu j j₀
  change |u j - u j₀| ≤ (2 * Real.pi)⁻¹ * (√M * √D) at hmain
  change |u j - u j₀| ≤ Real.pi⁻¹ * √E * √L
  calc
    |u j - u j₀| ≤ (2 * Real.pi)⁻¹ * (√M * √D) := hmain
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * √E) * √L) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Real.pi⁻¹ * √E * √L := by
      field_simp [Real.pi_ne_zero]

/-- Uniform coefficient-difference bound over a distance bound `R ≥ 1`. -/
theorem abs_sub_le_of_abs_sub_le (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (j j₀ R : ℤ) (hR : 1 ≤ R)
    (hdist : |j - j₀| ≤ R) :
    |u j - u j₀| ≤ Real.pi⁻¹ * √(hHalfEnergy u) *
      √(1 + 8 * Real.log (Real.pi * (R : ℝ))) := by
  by_cases hj : j = j₀
  · subst j₀
    simp only [sub_self, abs_zero]
    positivity
  have hd' : -R ≤ j - j₀ ∧ j - j₀ ≤ R := by
    rw [← abs_le]
    exact hdist
  have hlog_mono (r : ℤ) (hr : 1 ≤ r) (hrR : r ≤ R) :
      √(1 + 8 * Real.log (Real.pi * (r : ℝ))) ≤
        √(1 + 8 * Real.log (Real.pi * (R : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
    have hrpos : 0 < Real.pi * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      positivity
    have hlog : Real.log (Real.pi * (r : ℝ)) ≤ Real.log (Real.pi * (R : ℝ)) :=
      Real.log_le_log hrpos (mul_le_mul_of_nonneg_left hrR' Real.pi_pos.le)
    linarith
  by_cases hpos : 1 ≤ j - j₀
  · have H := abs_sub_le_sqrt_hHalfEnergy_mul_sqrt_log s u hu j j₀ hpos
    exact H.trans (mul_le_mul_of_nonneg_left (hlog_mono (j - j₀) hpos hd'.2)
      (by positivity))
  · have hneg : 1 ≤ j₀ - j := by omega
    have H := abs_sub_le_sqrt_hHalfEnergy_mul_sqrt_log s u hu j₀ j hneg
    rw [abs_sub_comm] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hlog_mono (j₀ - j) hneg (by omega))
      (by positivity))

/-- **Logarithmic `H^(1/2)` height estimate.**  If `u` vanishes at `j₀`, then
its value at any site within distance `R` is controlled by its energy. -/
theorem abs_apply_le_of_dist (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (j j₀ R : ℤ) (hR : 1 ≤ R)
    (hdist : |j - j₀| ≤ R) (hj₀ : u j₀ = 0) :
    |u j| ≤ Real.pi⁻¹ * √(hHalfEnergy u) *
      √(1 + 8 * Real.log (Real.pi * (R : ℝ))) := by
  calc
    |u j| = |u j - u j₀| := by rw [hj₀, sub_zero]
    _ ≤ _ := abs_sub_le_of_abs_sub_le s u hu j j₀ R hR hdist

end LargestTypicalDegrees
