import GlobalMaximalEstimates

/-!
# The `H^(1/2)` bilinear pairing estimate

Parseval for the Hilbert basis gives an exact inner-product formula for a
finite sequence paired with a first difference.  Weighted Hölder then yields
the global linear-discrepancy bound `(2/π) √(S(b) S(U))`.
-/

noncomputable section

open scoped BigOperators Topology ComplexConjugate
open Filter Set MeasureTheory

namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Normalized inner product of two continuous functions on the circle. -/
theorem continuousMap_inner_eq_interval (F G : C(AddCircle (2 * Real.pi), ℂ)) :
    inner ℂ (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F)
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G) =
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (starRingEnd ℂ) (F θ) * G θ := by
  rw [MeasureTheory.L2.inner_def]
  have hInt : (∫ x : AddCircle (2 * Real.pi),
        inner ℂ ((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F :
          AddCircle (2 * Real.pi) → ℂ) x)
        ((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G :
          AddCircle (2 * Real.pi) → ℂ) x) ∂AddCircle.haarAddCircle) =
      ∫ x : AddCircle (2 * Real.pi), (starRingEnd ℂ) (F x) * G x
        ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F,
      ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle G] with x hxF hxG
    change inner ℂ ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle F :
        AddCircle (2 * Real.pi) → ℂ) x)
      ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle G :
        AddCircle (2 * Real.pi) → ℂ) x) = _
    rw [hxF, hxG]
    exact RCLike.inner_apply' _ _
  rw [hInt, AddCircle.integral_haarAddCircle]
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x => (starRingEnd ℂ) (F x) * G x)
  have hp' : (∫ θ in (-Real.pi)..Real.pi, (starRingEnd ℂ) (F θ) * G θ) =
      ∫ x : AddCircle (2 * Real.pi), (starRingEnd ℂ) (F x) * G x := by
    convert hp using 1 <;> ring
  rw [hp']
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **Exact Parseval pairing with a first difference.** -/
theorem finiteFourier_inner_shift (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (t : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ t, u j = 0) :
    (∑ n ∈ s, b n * (u (n + 1) - u n) : ℝ) =
    ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (starRingEnd ℂ) (finiteFourier s b θ) * fourierShift 1 (finiteFourier t u) θ).re := by
  let F := finiteFourier s b
  let G := fourierShift 1 (finiteFourier t u)
  let F2 := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F
  let G2 := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G
  have H := fourierBasis.tsum_inner_mul_inner F2 G2
  have hF (n : ℤ) : inner ℂ (fourierBasis n) F2 =
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n := by
    rw [← fourierBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp]
  have hG (n : ℤ) : inner ℂ (fourierBasis n) G2 =
      fourierCoeff (G : AddCircle (2 * Real.pi) → ℂ) n := by
    rw [← fourierBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp]
  have hterm (n : ℤ) : inner ℂ F2 (fourierBasis n) * inner ℂ (fourierBasis n) G2 =
      if n ∈ s then ((b n * (u (n + 1) - u n) : ℝ) : ℂ) else 0 := by
    rw [← inner_conj_symm, hF, hG]
    dsimp [F, G]
    rw [fourierCoeff_finiteFourier, fourierCoeff_fourierShift_finiteFourier t u hu]
    by_cases hn : n ∈ s
    · simp [hn]
    · simp [hn, hb n hn]
  simp_rw [hterm] at H
  rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])] at H
  have hsum : (∑ n ∈ s, if n ∈ s then ((b n * (u (n + 1) - u n) : ℝ) : ℂ) else 0) =
      ∑ n ∈ s, ((b n * (u (n + 1) - u n) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos hn]
  rw [hsum] at H
  rw [continuousMap_inner_eq_interval F G] at H
  change _ = ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    (starRingEnd ℂ) (F θ) * G θ).re
  have Hre := congrArg Complex.re H
  simpa only [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_intCast, zero_mul, sub_zero] using Hre

/-- The normalized character factor times an arbitrary Fourier modulus. -/
noncomputable def normalizedCharacterTimesModulus (F : C(AddCircle (2 * Real.pi), ℂ))
    (j j₀ : ℤ) (θ : ℝ) : ℝ :=
  normalizedCharacterModulus j j₀ θ * ‖F θ‖

theorem normalizedCharacterTimesModulus_nonneg (F : C(AddCircle (2 * Real.pi), ℂ))
    (j j₀ : ℤ) (θ : ℝ) : 0 ≤ normalizedCharacterTimesModulus F j j₀ θ := by
  unfold normalizedCharacterTimesModulus
  exact mul_nonneg (normalizedCharacterModulus_nonneg _ _ _) (norm_nonneg _)

theorem normalizedCharacterTimesModulus_sq (F : C(AddCircle (2 * Real.pi), ℂ))
    (j j₀ : ℤ) (θ : ℝ) :
    normalizedCharacterTimesModulus F j j₀ θ ^ 2 =
      ‖F θ‖ ^ 2 * characterDualWeight (j - j₀) θ := by
  unfold normalizedCharacterTimesModulus
  rw [mul_pow, normalizedCharacterModulus_sq]
  ring

theorem weightedFourierModulus_mul_normalizedTimes (F G : C(AddCircle (2 * Real.pi), ℂ))
    (j j₀ : ℤ) (θ : ℝ) :
    weightedFourierModulus G θ * normalizedCharacterTimesModulus F j j₀ θ =
      characterDifferenceModulus j j₀ θ * ‖F θ‖ * ‖G θ‖ := by
  unfold normalizedCharacterTimesModulus
  rw [← mul_assoc, weightedFourierModulus_mul_normalized]
  ring

/-- `L²` bound for the character-weighted Fourier modulus. -/
theorem memLp_normalizedCharacterTimesModulus (s : Finset ℤ) (b : ℤ → ℝ) (j j₀ : ℤ) :
    MemLp (normalizedCharacterTimesModulus (finiteFourier s b) j j₀) 2
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let C : ℝ := |((j - j₀ : ℤ) : ℝ)| * √Real.pi * ∑ i ∈ s, |b i|
  apply MemLp.of_bound (C := C)
  · unfold normalizedCharacterTimesModulus normalizedCharacterModulus characterDifferenceModulus
    have hnum : Measurable (fun θ : ℝ =>
        ‖fourier (-j) (θ : AddCircle (2 * Real.pi)) -
          fourier (-j₀) (θ : AddCircle (2 * Real.pi))‖) := by fun_prop
    exact ((hnum.div (by fun_prop : Measurable fun θ : ℝ => √|θ|)).mul
      (by fun_prop : Measurable fun θ : ℝ => ‖finiteFourier s b θ‖)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have habs : |θ| ≤ Real.pi := by rw [abs_le]; exact ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_of_nonneg (normalizedCharacterTimesModulus_nonneg _ _ _ _)]
    unfold normalizedCharacterTimesModulus
    have hnorm := normalizedCharacterModulus_le j j₀ θ
    have hF := norm_finiteFourier_le s b (θ : AddCircle (2 * Real.pi))
    have hprod := mul_le_mul hnorm hF (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    calc
      _ ≤ (|((j - j₀ : ℤ) : ℝ)| * √|θ|) * ∑ i ∈ s, |b i| := hprod
      _ ≤ |((j - j₀ : ℤ) : ℝ)| * √Real.pi * ∑ i ∈ s, |b i| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) (abs_nonneg _))
          (Finset.sum_nonneg (fun i hi => abs_nonneg _))

/-- Weighted Hölder bound for the modulus of a character-weighted product. -/
theorem characterDifference_integral_mul_le (s : Finset ℤ) (b : ℤ → ℝ)
    (t : Finset ℤ) (u : ℤ → ℝ) (j j₀ : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
        characterDifferenceModulus j j₀ θ * ‖finiteFourier s b θ‖ * ‖finiteFourier t u θ‖) ≤
      √(fourierFirstMoment (finiteFourier t u)) *
        √(∫ θ in (-Real.pi)..Real.pi, ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight (j - j₀) θ) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (f := weightedFourierModulus (finiteFourier t u))
    (g := normalizedCharacterTimesModulus (finiteFourier s b) j j₀)
    (Filter.Eventually.of_forall (fun θ => weightedFourierModulus_nonneg _ _))
    (Filter.Eventually.of_forall (fun θ => normalizedCharacterTimesModulus_nonneg _ _ _ _))
    (by simpa using memLp_weightedFourierModulus t u)
    (by simpa using memLp_normalizedCharacterTimesModulus s b j j₀)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at H
  simp_rw [weightedFourierModulus_mul_normalizedTimes, weightedFourierModulus_sq,
    normalizedCharacterTimesModulus_sq] at H
  simp_rw [← intervalIntegral.integral_of_le hle] at H
  exact H

/-- The character-dual square moment at lag one is at most four times the
 discrete `H^(1/2)` energy. -/
theorem dual_sq_moment_le_four_hHalfEnergy (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) :
    (∫ θ in (-Real.pi)..Real.pi, ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) ≤
      4 * hHalfEnergy b := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hInt : IntervalIntegrable (fun θ : ℝ =>
      ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    change MeasureTheory.Integrable (fun θ : ℝ =>
      ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ)
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    simpa only [normalizedCharacterTimesModulus_sq, sub_zero] using
      (memLp_normalizedCharacterTimesModulus s b 1 0).integrable_sq
  have hmono : (∫ θ in (-Real.pi)..Real.pi,
        ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) ≤
      ∫ θ in (-Real.pi)..Real.pi,
        (2 / Real.pi) * ((Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s b θ‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hle hInt
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (2 / Real.pi) * ((Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s b θ‖ ^ 2)).intervalIntegrable _ _
    · intro θ hθ
      have habs : |θ| ≤ Real.pi := by rw [abs_le]; exact ⟨hθ.1, hθ.2⟩
      have hsq : θ ^ 2 ≤ Real.pi * |θ| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg θ]
      have hw : characterDualWeight 1 θ ≤ |θ| := by
        simpa using characterDualWeight_le_sq_mul_abs 1 θ
      have hk : |θ| ≤ (2 / Real.pi) * (Real.pi * |θ| - θ ^ 2 / 2) := by
        have hp : 0 < Real.pi := Real.pi_pos
        rw [show (2 / Real.pi) * (Real.pi * |θ| - θ ^ 2 / 2) =
          (2 * (Real.pi * |θ| - θ ^ 2 / 2)) / Real.pi by ring,
          le_div_iff₀ hp]
        nlinarith
      calc
        ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ ≤
            ‖finiteFourier s b θ‖ ^ 2 * |θ| :=
          mul_le_mul_of_nonneg_left hw (sq_nonneg _)
        _ ≤ ‖finiteFourier s b θ‖ ^ 2 *
            ((2 / Real.pi) * (Real.pi * |θ| - θ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hk (sq_nonneg _)
        _ = (2 / Real.pi) * ((Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s b θ‖ ^ 2) := by ring
  calc
    (∫ θ in (-Real.pi)..Real.pi, ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) ≤
        ∫ θ in (-Real.pi)..Real.pi,
          (2 / Real.pi) * ((Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s b θ‖ ^ 2) := hmono
    _ = (2 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi,
          (Real.pi * |θ| - θ ^ 2 / 2) * ‖finiteFourier s b θ‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
    _ = 4 * hHalfEnergy b := by
      rw [hHalfEnergy_eq_fourier s b hb]
      field_simp [Real.pi_ne_zero]
      ring

/-- Pointwise modulus of the complex integrand in the Parseval pairing. -/
theorem norm_conj_mul_fourierShift (F G : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    ‖(starRingEnd ℂ) (F θ) * fourierShift 1 G θ‖ =
      characterDifferenceModulus 1 0 θ * ‖F θ‖ * ‖G θ‖ := by
  simp only [fourierShift_apply, norm_mul, RCLike.norm_conj,
    characterDifferenceModulus, Int.neg_zero, fourier_zero, sub_zero]
  ring

/-- **Global `H^(1/2)` linear-discrepancy estimate.** -/
theorem abs_sum_mul_shift_le_two_div_pi (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (t : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ t, u j = 0) :
    |∑ n ∈ s, b n * (u (n + 1) - u n)| ≤
      (2 / Real.pi) * √(hHalfEnergy b) * √(hHalfEnergy u) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpiNorm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnormInt : |( (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        (starRingEnd ℂ) (finiteFourier s b θ) * fourierShift 1 (finiteFourier t u) θ).re| ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        characterDifferenceModulus 1 0 θ * ‖finiteFourier s b θ‖ * ‖finiteFourier t u θ‖ := by
    calc
      _ ≤ ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          (starRingEnd ℂ) (finiteFourier s b θ) * fourierShift 1 (finiteFourier t u) θ‖ :=
        Complex.abs_re_le_norm _
      _ = (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
          (starRingEnd ℂ) (finiteFourier s b θ) * fourierShift 1 (finiteFourier t u) θ‖ := by
        rw [norm_mul, norm_inv, hpiNorm]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ‖(starRingEnd ℂ) (finiteFourier s b θ) * fourierShift 1 (finiteFourier t u) θ‖ := by
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hle) (by positivity)
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact norm_conj_mul_fourierShift (finiteFourier s b) (finiteFourier t u) θ
  rw [finiteFourier_inner_shift s b hb t u hu]
  have HH := characterDifference_integral_mul_le s b t u 1 0
  have hM := fourierFirstMoment_le_four_hHalfEnergy t u hu
  have hD := dual_sq_moment_le_four_hHalfEnergy s b hb
  have hMsqrt : √(fourierFirstMoment (finiteFourier t u)) ≤ 2 * √(hHalfEnergy u) := by
    calc
      _ ≤ √(4 * hHalfEnergy u) := Real.sqrt_le_sqrt hM
      _ = 2 * √(hHalfEnergy u) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hDsqrt : √(∫ θ in (-Real.pi)..Real.pi,
        ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) ≤
      2 * √(hHalfEnergy b) := by
    calc
      _ ≤ √(4 * hHalfEnergy b) := Real.sqrt_le_sqrt hD
      _ = 2 * √(hHalfEnergy b) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hprod : √(fourierFirstMoment (finiteFourier t u)) *
        √(∫ θ in (-Real.pi)..Real.pi,
          ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ) ≤
      (2 * √(hHalfEnergy u)) * (2 * √(hHalfEnergy b)) :=
    mul_le_mul hMsqrt hDsqrt (Real.sqrt_nonneg _) (by positivity)
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        characterDifferenceModulus 1 0 θ * ‖finiteFourier s b θ‖ * ‖finiteFourier t u θ‖ := hnormInt
    _ ≤ (2 * Real.pi)⁻¹ * (√(fourierFirstMoment (finiteFourier t u)) *
        √(∫ θ in (-Real.pi)..Real.pi,
          ‖finiteFourier s b θ‖ ^ 2 * characterDualWeight 1 θ)) :=
      mul_le_mul_of_nonneg_left HH (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * √(hHalfEnergy u)) * (2 * √(hHalfEnergy b))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 / Real.pi) * √(hHalfEnergy b) * √(hHalfEnergy u) := by
      field_simp [Real.pi_ne_zero]

end LargestTypicalDegrees
