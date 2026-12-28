/-
Fourier inversion for the unit tent function.

The resulting scalar cosine-kernel evaluation is used for the absolute-value
representation in the Poissonized mean-profile comparison.
-/
import BesselProfileImproper

open scoped BigOperators Topology Nat Real Complex FourierTransform RealInnerProductSpace
open Filter MeasureTheory

namespace LargestTypicalDegrees.FourierTent

/-- The continuous unit tent function. -/
noncomputable def tent (x : ℝ) : ℝ := max (1 - |x|) 0

lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

lemma tent_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) : tent x = 0 := by
  have habs : 1 < |x| := by
    by_cases hx0 : 0 ≤ x
    · have hx1 : 1 < x := by
        by_contra hn
        exact hx ⟨by linarith, by linarith⟩
      rw [abs_of_pos (zero_lt_one.trans hx1)]
      exact hx1
    · have hx1 : x < -1 := by
        by_contra hn
        exact hx ⟨by linarith, by linarith⟩
      rw [abs_of_neg (hx1.trans (by norm_num : (-1 : ℝ) < 0))]
      linarith
  exact max_eq_right (by linarith)

lemma hasCompactSupport_tent_complex : HasCompactSupport (fun x : ℝ => (tent x : ℂ)) := by
  apply HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
  intro x hx
  rw [tent_eq_zero_of_notMem hx, Complex.ofReal_zero]

lemma integrable_tent_complex : Integrable (fun x : ℝ => (tent x : ℂ)) :=
  (Complex.continuous_ofReal.comp continuous_tent).integrable_of_hasCompactSupport hasCompactSupport_tent_complex

/-- An affine-exponential antiderivative on an arbitrary interval. -/
lemma integral_affine_exp_neg (c d lam a b : ℝ) (hlam : lam ≠ 0) :
    (∫ x in a..b, ((c + d * x : ℝ) : ℂ) *
      Complex.exp ((-(lam * x) : ℝ) * Complex.I)) =
      let E : ℝ → ℂ := fun x => Complex.exp ((-(lam * x) : ℝ) * Complex.I)
      let G : ℝ → ℂ := fun x => ((c + d * x : ℝ) : ℂ) * E x /
          (-Complex.I * (lam : ℂ)) - (d : ℂ) * E x / (-Complex.I * (lam : ℂ)) ^ 2
      G b - G a := by
  let E : ℝ → ℂ := fun x => Complex.exp ((-(lam * x) : ℝ) * Complex.I)
  let G : ℝ → ℂ := fun x => ((c + d * x : ℝ) : ℂ) * E x /
      (-Complex.I * (lam : ℂ)) - (d : ℂ) * E x / (-Complex.I * (lam : ℂ)) ^ 2
  have hE (x : ℝ) : HasDerivAt E (E x * ((-lam : ℝ) : ℂ) * Complex.I) x := by
    have hr : HasDerivAt (fun y : ℝ => -(lam * y)) (-lam) x := by
      simpa only [neg_mul, id_eq, mul_one] using (hasDerivAt_id x).const_mul (-lam)
    have h := (hr.ofReal_comp.mul_const Complex.I).cexp
    simpa only [E, mul_assoc] using h
  have hA (x : ℝ) : HasDerivAt (fun y : ℝ => ((c + d * y : ℝ) : ℂ)) (d : ℂ) x := by
    have hraw := (hasDerivAt_const x (c : ℂ)).add
      (((hasDerivAt_id x).ofReal_comp).const_mul (d : ℂ))
    have hder : 0 + (d : ℂ) * ((1 : ℝ) : ℂ) = (d : ℂ) := by norm_num
    have hraw' := hraw.congr_deriv hder
    apply hraw'.congr_of_eventuallyEq
    filter_upwards [] with y
    push_cast
    rfl
  have hG (x : ℝ) : HasDerivAt G (((c + d * x : ℝ) : ℂ) * E x) x := by
    have h1 := ((hA x).mul (hE x)).div_const (-Complex.I * (lam : ℂ))
    have h2 := ((hE x).const_mul (d : ℂ)).div_const ((-Complex.I * (lam : ℂ)) ^ 2)
    have hder :
        ((d : ℂ) * E x + ((c + d * x : ℝ) : ℂ) *
          (E x * ((-lam : ℝ) : ℂ) * Complex.I)) / (-Complex.I * (lam : ℂ)) -
            (d : ℂ) * (E x * ((-lam : ℝ) : ℂ) * Complex.I) /
              (-Complex.I * (lam : ℂ)) ^ 2 = ((c + d * x : ℝ) : ℂ) * E x := by
      field_simp [hlam, Complex.I_ne_zero]
      simp [pow_two, Complex.I_mul_I]
      ring
    have h := (h1.sub h2).congr_deriv hder
    apply h.congr_of_eventuallyEq
    filter_upwards [] with y
    rfl
  have hcont : Continuous (fun x : ℝ => ((c + d * x : ℝ) : ℂ) * E x) := by
    dsimp [E]
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun x : ℝ => ((c + d * x : ℝ) : ℂ) * E x)
    (fun x _ => hG x) (hcont.intervalIntegrable _ _)

/-- The exact Fourier transform of the tent, away from frequency zero. -/
theorem fourier_tent (w : ℝ) (hw : w ≠ 0) :
    FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w =
      ((2 * (1 - Real.cos (2 * Real.pi * w)) / (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
  let H : ℝ → ℂ := fun x => Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) •
    (tent x : ℂ)
  have hsupp : Function.support H ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    have hxt : tent x ≠ 0 := by
      intro ht
      apply hx
      simp [H, ht]
    have hxmem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hn
      exact hxt (tent_eq_zero_of_notMem hn)
    exact ⟨hxmem.1.lt_of_ne (by
      intro heq
      apply hxt
      rw [← heq]
      simp [tent]), hxmem.2⟩
  have hrep : FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w =
      ∫ x in (-1 : ℝ)..1, H x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  rw [hrep]
  have hcont : Continuous H := by
    dsimp [H, tent]
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [← hsplit]
  have hneg : (∫ x in (-1 : ℝ)..0, H x) =
      ∫ x in (-1 : ℝ)..0, ((1 + 1 * x : ℝ) : ℂ) *
        Complex.exp ((-((2 * Real.pi * w) * x) : ℝ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    have habs : |x| = -x := abs_of_nonpos hx.2
    dsimp [H, tent]
    rw [habs, sub_neg_eq_add, max_eq_left (by linarith [hx.1] : 0 ≤ 1 + x)]
    ring_nf
  have hpos : (∫ x in (0 : ℝ)..1, H x) =
      ∫ x in (0 : ℝ)..1, ((1 + (-1) * x : ℝ) : ℂ) *
        Complex.exp ((-((2 * Real.pi * w) * x) : ℝ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have habs : |x| = x := abs_of_nonneg hx.1
    dsimp [H, tent]
    rw [habs, max_eq_left (by linarith [hx.2] : 0 ≤ 1 - x)]
    ring_nf
  rw [hneg, hpos, integral_affine_exp_neg _ _ _ _ _ (show 2 * Real.pi * w ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw),
    integral_affine_exp_neg _ _ _ _ _ (show 2 * Real.pi * w ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw)]
  have hlam : (2 * Real.pi * w : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * Real.pi * w ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw)
  have hEpos : Complex.exp ((-((2 * Real.pi * w) * (1 : ℝ)) : ℝ) * Complex.I) =
      Complex.cos (2 * Real.pi * w) - Complex.sin (2 * Real.pi * w) * Complex.I := by
    rw [show (-((2 * Real.pi * w) * (1 : ℝ)) : ℝ) = -(2 * Real.pi * w) by ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hEneg : Complex.exp ((-((2 * Real.pi * w) * (-1 : ℝ)) : ℝ) * Complex.I) =
      Complex.cos (2 * Real.pi * w) + Complex.sin (2 * Real.pi * w) * Complex.I := by
    rw [show (-((2 * Real.pi * w) * (-1 : ℝ)) : ℝ) = 2 * Real.pi * w by ring,
      Complex.exp_ofReal_mul_I]
    push_cast
    ring
  simp only [hEpos, hEneg]
  push_cast
  field_simp [hlam, Complex.I_ne_zero]
  simp [pow_two, Complex.I_mul_I]
  ring

lemma integral_affine_real (c d a b : ℝ) :
    (∫ x in a..b, c + d * x) = (c * b + d * b ^ 2 / 2) -
      (c * a + d * a ^ 2 / 2) := by
  have hraw := ((hasDerivAt_const a c).mul (hasDerivAt_id a))
  let G : ℝ → ℝ := fun x => c * x + d * x ^ 2 / 2
  have hderiv (x : ℝ) : HasDerivAt G (c + d * x) x := by
    have h1 := (hasDerivAt_const x c).mul (hasDerivAt_id x)
    have h2 := ((hasDerivAt_id x).pow 2).const_mul (d / 2)
    have hder : 0 * id x + c * 1 + (d / 2) * (2 * id x ^ (2 - 1) * 1) =
        c + d * x := by
      dsimp [id]
      ring
    have h := (h1.add h2).congr_deriv hder
    apply h.congr_of_eventuallyEq
    filter_upwards [] with y
    dsimp [G]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun x => c + d * x) (fun x _ => hderiv x)
    ((by fun_prop : Continuous (fun x : ℝ => c + d * x)).intervalIntegrable _ _)

lemma integral_tent : (∫ x : ℝ, tent x) = 1 := by
  have hsupp : Function.support tent ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    have hxmem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hn
      exact hx (tent_eq_zero_of_notMem hn)
    exact ⟨hxmem.1.lt_of_ne (by
      intro heq
      apply hx
      rw [← heq]
      simp [tent]), hxmem.2⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have hcont : Continuous tent := continuous_tent
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [← hsplit]
  have hneg : (∫ x in (-1 : ℝ)..0, tent x) = ∫ x in (-1 : ℝ)..0, 1 + 1 * x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    dsimp [tent]
    rw [abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_left (by linarith [hx.1] : 0 ≤ 1 + x)]
    ring
  have hpos : (∫ x in (0 : ℝ)..1, tent x) = ∫ x in (0 : ℝ)..1, 1 + (-1) * x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp [tent]
    rw [abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2] : 0 ≤ 1 - x)]
    ring
  rw [hneg, hpos, integral_affine_real, integral_affine_real]
  norm_num

lemma integral_norm_tent_complex : (∫ x : ℝ, ‖(tent x : ℂ)‖) = 1 := by
  have hfun : (fun x : ℝ => ‖(tent x : ℂ)‖) = tent := by
    funext x
    rw [Complex.norm_real]
    change |tent x| = tent x
    exact abs_of_nonneg (le_max_right _ _)
  rw [hfun]
  exact integral_tent

lemma continuous_fourier_tent :
    Continuous (FourierTransform.fourier (fun x : ℝ => (tent x : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    integrable_tent_complex

lemma norm_fourier_tent_le_one (w : ℝ) :
    ‖FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w‖ ≤ 1 := by
  have h := VectorFourier.norm_fourierIntegral_le_integral_norm
    (e := Real.fourierChar) (μ := volume) (L := innerₗ ℝ)
    (f := fun x : ℝ => (tent x : ℂ)) w
  change ‖FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w‖ ≤
    ∫ x : ℝ, ‖(tent x : ℂ)‖ at h
  rwa [integral_norm_tent_complex] at h

lemma norm_fourier_tent_le_sixteen (w : ℝ) :
    ‖FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w‖ ≤
      16 / (1 + w ^ 2) := by
  by_cases hw : |w| ≤ 1
  · have h := norm_fourier_tent_le_one w
    apply h.trans
    have hw2 : w ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
    apply (le_div_iff₀ (by positivity : 0 < 1 + w ^ 2)).2
    nlinarith
  · have hw1 : 1 < |w| := lt_of_not_ge hw
    have hw0 : w ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero] at hw1
      norm_num at hw1
    rw [fourier_tent w hw0]
    have hw2 : 1 ≤ w ^ 2 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hw1.le 2
    have hcos0 : 0 ≤ 1 - Real.cos (2 * Real.pi * w) := by
      linarith [Real.cos_le_one (2 * Real.pi * w)]
    have hcos2 : 1 - Real.cos (2 * Real.pi * w) ≤ 2 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * w)]
    have hden : 0 < (2 * Real.pi * w) ^ 2 := by positivity
    have hmain : (2 * (1 - Real.cos (2 * Real.pi * w)) / (2 * Real.pi * w) ^ 2 : ℝ) ≤
        4 / (2 * Real.pi * w) ^ 2 := by
      exact div_le_div_of_nonneg_right (by nlinarith) hden.le
    have hnorm : ‖((2 * (1 - Real.cos (2 * Real.pi * w)) /
        (2 * Real.pi * w) ^ 2 : ℝ) : ℂ)‖ =
        2 * (1 - Real.cos (2 * Real.pi * w)) / (2 * Real.pi * w) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      exact div_nonneg (mul_nonneg (by norm_num) hcos0) hden.le
    rw [hnorm]
    apply hmain.trans
    apply (div_le_div_iff₀ hden (by positivity : 0 < 1 + w ^ 2)).2
    have hpi : 1 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith

/-- The tent's Fourier transform is integrable, with an explicit global
`16 / (1 + w²)` majorant. -/
theorem integrable_fourier_tent :
    Integrable (FourierTransform.fourier (fun x : ℝ => (tent x : ℂ))) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul 16)
    continuous_fourier_tent.aestronglyMeasurable
  filter_upwards [] with w
  exact norm_fourier_tent_le_sixteen w

/-- The real cosine transform of the tent, in Fourier frequency. -/
noncomputable def kernel (w : ℝ) : ℝ :=
  2 * (1 - Real.cos (2 * Real.pi * w)) / (2 * Real.pi * w) ^ 2

lemma fourier_tent_eq_kernel_ae :
    (FourierTransform.fourier (fun x : ℝ => (tent x : ℂ))) =ᵐ[volume]
      (fun w => (kernel w : ℂ)) := by
  have hne : ∀ᵐ w : ℝ ∂volume, w ≠ 0 := by
    apply MeasureTheory.ae_iff.mpr
    simpa using (measure_singleton (μ := volume) (0 : ℝ))
  filter_upwards [hne] with w hw
  exact fourier_tent w hw

lemma integrable_kernel : Integrable kernel := by
  have h := (integrable_congr fourier_tent_eq_kernel_ae).mp integrable_fourier_tent
  simpa using h.re

lemma integral_fourier_tent : (∫ w : ℝ,
    FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w) = 1 := by
  have h := integrable_tent_complex.fourierInv_fourier_eq integrable_fourier_tent
    (v := (0 : ℝ)) (Complex.continuous_ofReal.comp continuous_tent).continuousAt
  rw [Real.fourierInv_eq'] at h
  simpa [tent] using h

lemma integral_kernel : (∫ w : ℝ, kernel w) = 1 := by
  have h := congrArg Complex.re integral_fourier_tent
  change (∫ w : ℝ, FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w).re = 1 at h
  have hre : (∫ w : ℝ, FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w).re =
      ∫ w : ℝ, (FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w).re := by
    symm
    exact integral_re integrable_fourier_tent
  rw [hre] at h
  have heq : (∫ w : ℝ, (FourierTransform.fourier (fun x : ℝ => (tent x : ℂ)) w).re) =
      ∫ w : ℝ, kernel w := by
    apply integral_congr_ae
    filter_upwards [fourier_tent_eq_kernel_ae] with w hw
    exact congrArg Complex.re hw
  rw [heq] at h
  simpa using h

lemma kernel_neg (w : ℝ) : kernel (-w) = kernel w := by
  dsimp [kernel]
  rw [show 2 * Real.pi * -w = -(2 * Real.pi * w) by ring, Real.cos_neg]
  ring_nf

lemma integral_kernel_Ioi : (∫ w in Set.Ioi 0, kernel w) = 1 / 2 := by
  have hcomp := integral_comp_neg_Ioi (0 : ℝ) kernel
  simp only [neg_zero] at hcomp
  have heq : (fun w => kernel (-w)) = kernel := by
    funext w
    exact kernel_neg w
  rw [heq] at hcomp
  have hsplit := integral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi integrable_kernel
  rw [Set.compl_Ioi, ← hcomp, integral_kernel] at hsplit
  linarith

/-- **The elementary cosine-kernel evaluation.** -/
theorem integral_two_mul_one_sub_cos_div_sq_Ioi :
    (∫ u in Set.Ioi 0, 2 * (1 - Real.cos u) / u ^ 2) = Real.pi := by
  let G : ℝ → ℝ := fun u => 2 * (1 - Real.cos u) / u ^ 2
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi G (0 : ℝ)
    (by positivity : 0 < 2 * Real.pi)
  have hleft : (∫ w in Set.Ioi 0, G (2 * Real.pi * w)) =
      ∫ w in Set.Ioi 0, kernel w := by
    apply integral_congr_ae
    filter_upwards [] with w
    rfl
  rw [hleft, integral_kernel_Ioi] at hcomp
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hcomp' : (2 * Real.pi)⁻¹ * (∫ u in Set.Ioi 0, G u) = 1 / 2 := by
    exact hcomp.symm
  have hpi : 0 < 2 * Real.pi := by positivity
  field_simp [hpi.ne'] at hcomp'
  linarith

/-- The unit half-line integral `∫ (1 - cos u) / u² = π/2`. -/
theorem integral_one_sub_cos_div_sq_Ioi :
    (∫ u in Set.Ioi 0, (1 - Real.cos u) / u ^ 2) = Real.pi / 2 := by
  have h := integral_two_mul_one_sub_cos_div_sq_Ioi
  have heq : (∫ u in Set.Ioi 0, 2 * (1 - Real.cos u) / u ^ 2) =
      2 * ∫ u in Set.Ioi 0, (1 - Real.cos u) / u ^ 2 := by
    simp_rw [mul_div_assoc]
    rw [MeasureTheory.integral_const_mul]
  rw [heq] at h
  linarith

end LargestTypicalDegrees.FourierTent
