/-
The cosine-kernel representation of absolute first moments.

Fourier inversion for a tent supplies the scalar kernel.  A nonnegative
integer weight with an absolute first moment can then be integrated term by
term, with all norm sums evaluated explicitly.
-/
import FourierTent

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

open FourierTent

/-- The scalar kernel `(1 - cos (u*y)) / u²`. -/
noncomputable def cosKernel (y u : ℝ) : ℝ := (1 - Real.cos (u * y)) / u ^ 2

lemma cosKernel_nonneg (y u : ℝ) : 0 ≤ cosKernel y u := by
  apply div_nonneg
  · linarith [Real.cos_le_one (u * y)]
  · positivity

lemma cosKernel_abs (y u : ℝ) : cosKernel |y| u = cosKernel y u := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
  · have hy' : y < 0 := lt_of_not_ge hy
    rw [abs_of_neg hy']
    dsimp [cosKernel]
    rw [mul_neg, Real.cos_neg]

/-- Scaled form of the half-line cosine-kernel evaluation. -/
theorem integral_cosKernel (y : ℝ) :
    (∫ u in Set.Ioi 0, cosKernel y u) = |y| * (Real.pi / 2) := by
  have habs : (∫ u in Set.Ioi 0, cosKernel |y| u) = |y| * (Real.pi / 2) := by
    by_cases hy : y = 0
    · subst y
      simp [cosKernel]
    have hypos : 0 < |y| := abs_pos.mpr hy
    let G : ℝ → ℝ := fun u => (1 - Real.cos u) / u ^ 2
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi G (0 : ℝ) hypos
    have hpoint : (fun u => cosKernel |y| u) = fun u => |y| ^ 2 * G (|y| * u) := by
      funext u
      by_cases hu : u = 0
      · subst u
        simp [cosKernel, G]
      dsimp [cosKernel, G]
      field_simp [hypos.ne', hu]
    rw [hpoint, MeasureTheory.integral_const_mul, hcomp]
    simp only [mul_zero, smul_eq_mul]
    rw [show (fun u => G u) = fun u => (1 - Real.cos u) / u ^ 2 from rfl,
      integral_one_sub_cos_div_sq_Ioi]
    field_simp [hypos.ne']
  rw [← habs]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (cosKernel_abs y u).symm

/-- Every scaled cosine kernel is integrable on the positive half-line. -/
theorem integrableOn_cosKernel (y : ℝ) :
    IntegrableOn (cosKernel y) (Set.Ioi 0) := by
  by_cases hy : y = 0
  · subst y
    have hfun : cosKernel 0 = fun _ : ℝ => (0 : ℝ) := by
      funext u
      dsimp [cosKernel]
      rw [mul_zero, Real.cos_zero, sub_self, zero_div]
    rw [hfun]
    exact integrableOn_zero
  by_contra hn
  have hzero : (∫ u in Set.Ioi 0, cosKernel y u) = 0 :=
    MeasureTheory.integral_undef hn
  rw [integral_cosKernel] at hzero
  have hpos : 0 < |y| * (Real.pi / 2) :=
    mul_pos (abs_pos.mpr hy) (by positivity)
  linarith

/-- Absolute first moment of a real weight on the integers. -/
noncomputable def integerAbsMoment (p : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑' x : ℤ, p x * |(x : ℝ) - (j : ℝ)|

/-- The cosine-kernel moment of a real integer weight. -/
noncomputable def integerCosineKernelMoment (p : ℤ → ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  ∑' x : ℤ, p x * cosKernel ((x : ℝ) - (j : ℝ)) u

lemma summable_cosKernel_weight (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : Summable p) (j : ℤ) (u : ℝ) :
    Summable (fun x => p x * cosKernel ((x : ℝ) - (j : ℝ)) u) := by
  by_cases hu : u = 0
  · subst u
    simp [cosKernel]
  apply Summable.of_norm_bounded (g := fun x => p x * (2 / u ^ 2)) (hp.mul_right _)
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x),
    Real.norm_of_nonneg (cosKernel_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (hp0 x)
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero hu) (sq_pos_of_ne_zero hu)).2
  have hcos := Real.neg_one_le_cos (u * ((x : ℝ) - (j : ℝ)))
  have hcos' := Real.cos_le_one (u * ((x : ℝ) - (j : ℝ)))
  nlinarith [sq_nonneg (p x)]

/-- **Absolute-moment/cosine-kernel interchange.** -/
theorem integerAbsMoment_eq_two_div_pi_integral_cosineKernel
    (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : Summable p)
    (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x)) (j : ℤ) :
    integerAbsMoment p j =
      (2 / Real.pi) * ∫ u in Set.Ioi 0, integerCosineKernelMoment p j u := by
  let F : ℤ → ℝ → ℝ := fun x u => p x * cosKernel ((x : ℝ) - (j : ℝ)) u
  have hFint (x : ℤ) : IntegrableOn (F x) (Set.Ioi 0) := by
    dsimp [F]
    exact (integrableOn_cosKernel ((x : ℝ) - (j : ℝ))).const_mul (p x)
  have hFnorm (x : ℤ) :
      (∫ u in Set.Ioi 0, ‖F x u‖) = p x * |(x : ℝ) - (j : ℝ)| * (Real.pi / 2) := by
    have hnonneg (u : ℝ) : 0 ≤ F x u := mul_nonneg (hp0 x) (cosKernel_nonneg _ _)
    have hfun : (fun u => ‖F x u‖) = F x := by
      funext u
      exact Real.norm_of_nonneg (hnonneg u)
    rw [hfun]
    dsimp [F]
    rw [MeasureTheory.integral_const_mul, integral_cosKernel]
    ring
  have hsum : Summable (fun x : ℤ => ∫ u in Set.Ioi 0, ‖F x u‖) := by
    simp_rw [hFnorm]
    have hshift : Summable (fun x : ℤ => p x * |(x : ℝ) - (j : ℝ)|) := by
      have hmajor : Summable (fun x : ℤ => p x * (|(j : ℝ)| + |(x : ℝ)|)) := by
        have h := (hp.mul_left |(j : ℝ)|).add hpabs
        apply h.congr
        intro x
        ring
      apply Summable.of_norm_bounded hmajor
      intro x
      rw [norm_mul, Real.norm_of_nonneg (hp0 x), Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left (abs_sub_comm (x : ℝ) (j : ℝ) ▸ abs_sub _ _) (hp0 x)
    exact hshift.mul_right (Real.pi / 2)
  have hinterchange := integral_tsum_of_summable_integral_norm hFint hsum
  have hleft : (∑' x : ℤ, ∫ u in Set.Ioi 0, F x u) =
      integerAbsMoment p j * (Real.pi / 2) := by
    have hval (x : ℤ) : (∫ u in Set.Ioi 0, F x u) =
        p x * |(x : ℝ) - (j : ℝ)| * (Real.pi / 2) := by
      dsimp [F]
      rw [MeasureTheory.integral_const_mul, integral_cosKernel]
      ring
    simp_rw [hval]
    dsimp [integerAbsMoment]
    rw [tsum_mul_right]
  have hright : (∫ u in Set.Ioi 0, ∑' x : ℤ, F x u) =
      ∫ u in Set.Ioi 0, integerCosineKernelMoment p j u := by
    apply integral_congr_ae
    filter_upwards [] with u
    rfl
  rw [hleft] at hinterchange
  rw [hright] at hinterchange
  have hmain : integerAbsMoment p j * (Real.pi / 2) =
      ∫ u in Set.Ioi 0, integerCosineKernelMoment p j u := hinterchange
  apply (mul_right_cancel₀ (show Real.pi / 2 ≠ 0 by positivity))
  rw [hmain]
  field_simp [Real.pi_ne_zero]

/-- Integrability of the integer cosine-kernel moment, obtained from the same
explicit norm-sum bound as the termwise integration theorem. -/
theorem integrableOn_integerCosineKernelMoment
    (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : Summable p)
    (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x)) (j : ℤ) :
    IntegrableOn (integerCosineKernelMoment p j) (Set.Ioi 0) := by
  let F : ℤ → ℝ → ℝ := fun x u => p x * cosKernel ((x : ℝ) - (j : ℝ)) u
  have hFint (x : ℤ) : IntegrableOn (F x) (Set.Ioi 0) := by
    dsimp [F]
    exact (integrableOn_cosKernel ((x : ℝ) - (j : ℝ))).const_mul (p x)
  have hFnorm (x : ℤ) :
      (∫ u in Set.Ioi 0, ‖F x u‖) = p x * |(x : ℝ) - (j : ℝ)| * (Real.pi / 2) := by
    have hnonneg (u : ℝ) : 0 ≤ F x u := mul_nonneg (hp0 x) (cosKernel_nonneg _ _)
    have hfun : (fun u => ‖F x u‖) = F x := by
      funext u
      exact Real.norm_of_nonneg (hnonneg u)
    rw [hfun]
    dsimp [F]
    rw [MeasureTheory.integral_const_mul, integral_cosKernel]
    ring
  have hsum : Summable (fun x : ℤ => ∫ u in Set.Ioi 0, ‖F x u‖) := by
    simp_rw [hFnorm]
    have hshift : Summable (fun x : ℤ => p x * |(x : ℝ) - (j : ℝ)|) := by
      have hmajor : Summable (fun x : ℤ => p x * (|(j : ℝ)| + |(x : ℝ)|)) := by
        have h := (hp.mul_left |(j : ℝ)|).add hpabs
        apply h.congr
        intro x
        ring
      apply Summable.of_norm_bounded hmajor
      intro x
      rw [norm_mul, Real.norm_of_nonneg (hp0 x), Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left (abs_sub_comm (x : ℝ) (j : ℝ) ▸ abs_sub _ _) (hp0 x)
    exact hshift.mul_right (Real.pi / 2)
  have hfinite : (∑' x : ℤ, ∫⁻ u in Set.Ioi 0, ‖F x u‖ₑ) ≠ ∞ := by
    have heq (x : ℤ) : (∫⁻ u in Set.Ioi 0, ‖F x u‖ₑ) =
        ‖∫ u in Set.Ioi 0, ‖F x u‖‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hFint x),
        ← ofReal_norm_eq_enorm]
      congr 1
      exact (Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg (F x u)))).symm
    rw [funext heq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hsum.abs
  have hnormsum : (∫⁻ u in Set.Ioi 0, ‖∑' x : ℤ, F x u‖ₑ) =
      ∑' x : ℤ, ∫⁻ u in Set.Ioi 0, ‖F x u‖ₑ := by
    have hnonneg (x : ℤ) (u : ℝ) : 0 ≤ F x u := mul_nonneg (hp0 x) (cosKernel_nonneg _ _)
    have hsum_nonneg (u : ℝ) : 0 ≤ ∑' x : ℤ, F x u := tsum_nonneg (fun x => hnonneg x u)
    have hnorm (u : ℝ) : ‖∑' x : ℤ, F x u‖ₑ = ∑' x : ℤ, ‖F x u‖ₑ := by
      simp only [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hsum_nonneg u)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun x => hnonneg x u)
        (summable_cosKernel_weight p hp0 hp j u)]
      apply tsum_congr
      intro x
      rw [Real.norm_of_nonneg (hnonneg x u)]
    rw [lintegral_congr_ae (Filter.Eventually.of_forall hnorm),
      lintegral_tsum (fun x => (hFint x).1.aemeasurable.enorm)]
  change Integrable (fun u => ∑' x : ℤ, F x u) (volume.restrict (Set.Ioi 0))
  refine ⟨MeasureTheory.AEStronglyMeasurable.tsum (fun x => (hFint x).1), ?_⟩
  rw [hasFiniteIntegral_iff_enorm, hnormsum]
  exact lt_top_iff_ne_top.mpr hfinite

end LargestTypicalDegrees
