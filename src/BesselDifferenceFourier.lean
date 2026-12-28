/-
Fourier representations of the absolute and logarithmic second moments of
`D = X-X'`, for two independent squared-Bessel integer laws.

All product-space integrability is proved.  The characteristic identities use
only the Bessel-square PMF, not a Plancherel/BOO identification.
-/
import BesselPairLaw
import LogCosineKernelL1
import CosineKernel

set_option maxHeartbeats 400000

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace LargestTypicalDegrees

open RandomizedRounding

lemma integrable_logSecond_besselPairDifference (t : ℝ) :
    Integrable (fun z : ℤ × ℤ => logSecond ((besselPairDifference z : ℤ) : ℝ))
      (besselPairMeasure t) := by
  apply Integrable.mono' (integrable_besselPairDifference_abs_pow 3 t)
    Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with z
  let d : ℤ := besselPairDifference z
  change ‖logSecond (d : ℝ)‖ ≤ |(d : ℝ)| ^ 3
  by_cases hd : d = 0
  · simp [logSecond, hd]
  have hd1 : 1 ≤ |(d : ℝ)| := by
    have hi : 1 ≤ |d| := Int.one_le_abs hd
    rw [← Int.cast_abs]
    exact_mod_cast hi
  have hd0 : 0 < |(d : ℝ)| := zero_lt_one.trans_le hd1
  have hlog0 : 0 ≤ Real.log |(d : ℝ)| := Real.log_nonneg hd1
  have hlog : Real.log |(d : ℝ)| ≤ |(d : ℝ)| := by
    have h := Real.log_le_sub_one_of_pos hd0
    linarith
  rw [logSecond, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog0, abs_pow]
  calc
    |(d : ℝ)| ^ 2 * Real.log |(d : ℝ)| ≤ |(d : ℝ)| ^ 2 * |(d : ℝ)| :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ = |(d : ℝ)| ^ 3 := by ring

lemma integral_norm_logCosineKernel_intCast_le (d : ℤ) :
    (∫ u in Set.Ioi 0, ‖logCosineKernel (d : ℝ) u‖) ≤
      2 * ((d : ℝ) ^ 2 + |(d : ℝ)| ^ 3) := by
  by_cases hd : d = 0
  · subst d
    simp [logCosineKernel]
  have hy : 1 ≤ |(d : ℝ)| := by
    have hi : 1 ≤ |d| := Int.one_le_abs hd
    rw [← Int.cast_abs]
    exact_mod_cast hi
  have habs : (∫ u in Set.Ioi 0, ‖logCosineKernel (d : ℝ) u‖) =
      ∫ u in Set.Ioi 0, ‖logCosineKernel |(d : ℝ)| u‖ := by
    apply integral_congr_ae
    filter_upwards [] with u
    rw [logCosineKernel_abs]
  rw [habs]
  calc
    (∫ u in Set.Ioi 0, ‖logCosineKernel |(d : ℝ)| u‖) ≤
        2 * (|(d : ℝ)| ^ 2 + |(d : ℝ)| ^ 3) :=
      integral_norm_logCosineKernel_le hy
    _ = 2 * ((d : ℝ) ^ 2 + |(d : ℝ)| ^ 3) := by rw [sq_abs]

lemma measurable_logCosineKernel_uncurry :
    Measurable (Function.uncurry logCosineKernel) := by
  unfold logCosineKernel Function.uncurry
  apply Measurable.div
  · apply Measurable.add ((Real.measurable_cos.comp (by fun_prop)).sub measurable_const)
    apply Measurable.mul (by fun_prop)
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const measurable_const
  · fun_prop

lemma measurable_besselPair_logCosineKernel (t : ℝ) :
    Measurable (Function.uncurry fun (z : ℤ × ℤ) (u : ℝ) =>
      logCosineKernel ((besselPairDifference z : ℤ) : ℝ) u) := by
  change Measurable (fun zu : (ℤ × ℤ) × ℝ =>
    logCosineKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2)
  let f : (ℤ × ℤ) × ℝ → ℝ × ℝ := fun zu =>
    (((besselPairDifference zu.1 : ℤ) : ℝ), zu.2)
  have hf : Measurable f := by
    apply Measurable.prodMk
    · have hD : Measurable (fun z : ℤ × ℤ =>
          ((besselPairDifference z : ℤ) : ℝ)) := Measurable.of_discrete
      exact hD.comp measurable_fst
    · exact measurable_snd
  have h := measurable_logCosineKernel_uncurry.comp hf
  simpa only [Function.comp_def, f, Function.uncurry] using h

lemma integrable_besselPair_logCosineKernel (t : ℝ) :
    Integrable (fun zu : (ℤ × ℤ) × ℝ =>
      logCosineKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2)
      ((besselPairMeasure t).prod (volume.restrict (Set.Ioi 0))) := by
  apply (integrable_prod_iff
    (f := fun zu : (ℤ × ℤ) × ℝ =>
      logCosineKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2)
    (measurable_besselPair_logCosineKernel t).aestronglyMeasurable).2
  constructor
  · filter_upwards [] with z
    exact integrableOn_logCosineKernel ((besselPairDifference z : ℤ) : ℝ)
  · have hmajor : Integrable (fun z : ℤ × ℤ =>
        2 * (((besselPairDifference z : ℤ) : ℝ) ^ 2 +
          |((besselPairDifference z : ℤ) : ℝ)| ^ 3)) (besselPairMeasure t) :=
      ((integrable_besselPairDifference_pow 2 t).add
        (integrable_besselPairDifference_abs_pow 3 t)).const_mul 2
    apply Integrable.mono' hmajor
    · exact (measurable_besselPair_logCosineKernel t).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [] with z
      rw [Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))]
      exact integral_norm_logCosineKernel_intCast_le (besselPairDifference z)

/-- The logarithmic cosine-kernel expectation at one frequency. -/
noncomputable def besselLogCharacteristicMoment (t u : ℝ) : ℝ :=
  ∫ z : ℤ × ℤ, logCosineKernel ((besselPairDifference z : ℤ) : ℝ) u
    ∂besselPairMeasure t

lemma integrable_cos_besselPairDifference (t u : ℝ) :
    Integrable (fun z : ℤ × ℤ => Real.cos (u * ((besselPairDifference z : ℤ) : ℝ)))
      (besselPairMeasure t) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with z
  exact Real.abs_cos_le_one _

lemma besselLogCharacteristicMoment_eq (t u : ℝ) :
    besselLogCharacteristicMoment t u =
      (besselJ 0 (PoissonMean.poissonArgument t u) ^ 2 - 1 +
        (u ^ 2 / 2) * (4 * t ^ 2) * (if u < 1 then 1 else 0)) / u ^ 3 := by
  unfold besselLogCharacteristicMoment logCosineKernel
  rw [integral_div]
  congr 1
  have hcos := integrable_cos_besselPairDifference t u
  have h2 := integrable_besselPairDifference_pow 2 t
  have hC : Integrable (fun z : ℤ × ℤ =>
      (u ^ 2 / 2 * (if u < 1 then 1 else 0)) *
        ((besselPairDifference z : ℤ) : ℝ) ^ 2) (besselPairMeasure t) :=
    h2.const_mul _
  have hfun : (fun z : ℤ × ℤ =>
      Real.cos (u * ((besselPairDifference z : ℤ) : ℝ)) - 1 +
        (u * ((besselPairDifference z : ℤ) : ℝ)) ^ 2 / 2 *
          (if u < 1 then 1 else 0)) =
      (fun z => (Real.cos (u * ((besselPairDifference z : ℤ) : ℝ)) - 1) +
        (u ^ 2 / 2 * (if u < 1 then 1 else 0)) *
          ((besselPairDifference z : ℤ) : ℝ) ^ 2) := by
    funext z
    ring
  rw [hfun]
  have hadd := integral_add (hcos.sub (integrable_const 1)) hC
  have hsub := integral_sub hcos (integrable_const 1)
  calc
    _ = (∫ z : ℤ × ℤ, Real.cos (u * ((besselPairDifference z : ℤ) : ℝ)) - 1
        ∂besselPairMeasure t) +
        ∫ z : ℤ × ℤ, (u ^ 2 / 2 * (if u < 1 then 1 else 0)) *
          ((besselPairDifference z : ℤ) : ℝ) ^ 2 ∂besselPairMeasure t := by
      simpa only [Pi.sub_apply, Pi.add_apply] using hadd
    _ = _ := by
      rw [hsub, integral_const_mul, integral_cos_besselPairDifference,
        integral_besselPairDifference_sq]
      simp only [integral_const]
      simp [measureReal_def] <;> ring

/-- **Logarithmic second moment as a genuine Fourier integral.** -/
theorem integral_logSecond_besselPairDifference_eq_fourier (t : ℝ) :
    (∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
      ∂besselPairMeasure t) =
      2 * ((∫ u in Set.Ioi 0, besselLogCharacteristicMoment t u) -
        logCosineConstant * (4 * t ^ 2)) := by
  let F : (ℤ × ℤ) → ℝ → ℝ := fun z u =>
    logCosineKernel ((besselPairDifference z : ℤ) : ℝ) u
  have hF := integrable_besselPair_logCosineKernel t
  have hswap : (∫ z : ℤ × ℤ, (∫ u in Set.Ioi 0, F z u) ∂besselPairMeasure t) =
      ∫ u in Set.Ioi 0, ∫ z : ℤ × ℤ, F z u ∂besselPairMeasure t := by
    exact (integral_integral hF).trans (integral_prod_symm (Function.uncurry F) hF)
  have hleft : (∫ z : ℤ × ℤ, (1 / 2 : ℝ) *
        logSecond ((besselPairDifference z : ℤ) : ℝ) +
        logCosineConstant * ((besselPairDifference z : ℤ) : ℝ) ^ 2
        ∂besselPairMeasure t) =
      ∫ u in Set.Ioi 0, besselLogCharacteristicMoment t u := by
    calc
      _ = ∫ z : ℤ × ℤ, (∫ u in Set.Ioi 0, F z u) ∂besselPairMeasure t := by
        apply integral_congr_ae
        filter_upwards [] with z
        simpa only [F] using
          (integral_logCosineKernel ((besselPairDifference z : ℤ) : ℝ)).symm
      _ = _ := hswap
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_besselPairDifference_sq] at hleft
  · linarith
  · exact (integrable_logSecond_besselPairDifference t).const_mul (1 / 2 : ℝ)
  · exact (integrable_besselPairDifference_pow 2 t).const_mul logCosineConstant

/-- The nonnegative cosine-kernel expectation at one frequency. -/
noncomputable def besselAbsCharacteristicMoment (t u : ℝ) : ℝ :=
  ∫ z : ℤ × ℤ, cosKernel ((besselPairDifference z : ℤ) : ℝ) u
    ∂besselPairMeasure t

lemma measurable_besselPair_cosKernel :
    Measurable (fun zu : (ℤ × ℤ) × ℝ =>
      cosKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2) := by
  unfold cosKernel besselPairDifference
  measurability

lemma integrable_besselPair_cosKernel (t : ℝ) :
    Integrable (fun zu : (ℤ × ℤ) × ℝ =>
      cosKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2)
      ((besselPairMeasure t).prod (volume.restrict (Set.Ioi 0))) := by
  apply (integrable_prod_iff
    (f := fun zu : (ℤ × ℤ) × ℝ =>
      cosKernel ((besselPairDifference zu.1 : ℤ) : ℝ) zu.2)
    measurable_besselPair_cosKernel.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with z
    exact integrableOn_cosKernel _
  · have hmajor : Integrable (fun z : ℤ × ℤ =>
        |((besselPairDifference z : ℤ) : ℝ)| * (Real.pi / 2))
        (besselPairMeasure t) :=
      by simpa only [pow_one] using
        (integrable_besselPairDifference_abs_pow 1 t).mul_const (Real.pi / 2)
    apply Integrable.mono' hmajor
    · exact measurable_besselPair_cosKernel.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [] with z
      have hnonneg : (fun u => ‖cosKernel ((besselPairDifference z : ℤ) : ℝ) u‖) =
          (fun u => cosKernel ((besselPairDifference z : ℤ) : ℝ) u) := by
        funext u
        exact Real.norm_of_nonneg (cosKernel_nonneg _ _)
      rw [hnonneg, integral_cosKernel, Real.norm_of_nonneg]
      exact mul_nonneg (abs_nonneg _) (by positivity)

lemma besselAbsCharacteristicMoment_eq (t u : ℝ) :
    besselAbsCharacteristicMoment t u =
      (1 - besselJ 0 (PoissonMean.poissonArgument t u) ^ 2) / u ^ 2 := by
  unfold besselAbsCharacteristicMoment cosKernel
  rw [integral_div, integral_sub (integrable_const 1)
    (integrable_cos_besselPairDifference t u), integral_const,
    integral_cos_besselPairDifference]
  simp [measureReal_def]

/-- **Absolute first moment as a genuine Fourier integral.** -/
theorem integral_abs_besselPairDifference_eq_fourier (t : ℝ) :
    (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)|
      ∂besselPairMeasure t) =
      (2 / Real.pi) * ∫ u in Set.Ioi 0, besselAbsCharacteristicMoment t u := by
  let F : (ℤ × ℤ) → ℝ → ℝ := fun z u =>
    cosKernel ((besselPairDifference z : ℤ) : ℝ) u
  have hF := integrable_besselPair_cosKernel t
  have hswap : (∫ z : ℤ × ℤ, (∫ u in Set.Ioi 0, F z u) ∂besselPairMeasure t) =
      ∫ u in Set.Ioi 0, ∫ z : ℤ × ℤ, F z u ∂besselPairMeasure t := by
    exact (integral_integral hF).trans (integral_prod_symm (Function.uncurry F) hF)
  have hleft : (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| *
        (Real.pi / 2) ∂besselPairMeasure t) =
      ∫ u in Set.Ioi 0, besselAbsCharacteristicMoment t u := by
    calc
      _ = ∫ z : ℤ × ℤ, (∫ u in Set.Ioi 0, F z u) ∂besselPairMeasure t := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (integral_cosKernel _).symm
      _ = _ := hswap
  rw [integral_mul_const] at hleft
  field_simp [Real.pi_ne_zero]
  linarith

end LargestTypicalDegrees
