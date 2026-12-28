/-
Fourier formulas for the continuous cosine-difference law `D₀`.

The accepted circle-to-angle transport identifies all expectations with the
paper's `pairAngleAverage` moments.  The characteristic function is the square
of the zero-order Bessel function.
-/
import BesselDifferenceFourier
import CircleMoments
import BesselProfileFourier
import LogCosineKernelUniversal
import RoundingError

set_option maxHeartbeats 400000

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace LargestTypicalDegrees

open RandomizedRounding

local instance instFactTwoPiPosReferenceDifference : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Product Haar measure on the two angles defining `D₀`. -/
noncomputable def referenceCirclePairMeasure :
    Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

instance : IsProbabilityMeasure referenceCirclePairMeasure := by
  dsimp [referenceCirclePairMeasure]
  infer_instance

/-- The absolute cosine difference, scaled by `2*t`. -/
noncomputable def referenceCircleDifference (t : ℝ)
    (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  2 * t * circleCosDiffAbs z

lemma abs_circleCos_le_one (a : AddCircle (2 * Real.pi)) : |circleCos a| ≤ 1 := by
  refine QuotientAddGroup.induction_on a (fun x => ?_)
  rw [circleCos_coe]
  exact Real.abs_cos_le_one x

lemma circleCosDiffAbs_le_two (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    circleCosDiffAbs z ≤ 2 := by
  unfold circleCosDiffAbs
  calc
    |circleCos z.1 - circleCos z.2| ≤ |circleCos z.1| + |circleCos z.2| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_circleCos_le_one z.1) (abs_circleCos_le_one z.2)
    _ = 2 := by norm_num

lemma abs_referenceCircleDifference_le (t : ℝ)
    (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    |referenceCircleDifference t z| ≤ 4 * |t| := by
  unfold referenceCircleDifference
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have h := circleCosDiffAbs_le_two z
  have hnonneg : 0 ≤ circleCosDiffAbs z := abs_nonneg _
  rw [abs_of_nonneg hnonneg]
  nlinarith [abs_nonneg t]

lemma referenceCircleDifference_abs_moment_eq (t : ℝ) :
    (∫ z, |referenceCircleDifference t z| ∂referenceCirclePairMeasure) =
      continuousDiffAbsMoment t := by
  have h := cosineLaw_eq_pairAngleAverage t (fun y => |y|) continuous_abs
  change (∫ z, |2 * t * circleCosDiffAbs z| ∂referenceCirclePairMeasure) = _
  rw [referenceCirclePairMeasure, h]
  unfold continuousDiffAbsMoment
  congr 1
  funext a b
  exact abs_scaled_cosDiff t a b

lemma referenceCircleDifference_second_moment_eq (t : ℝ) :
    (∫ z, (referenceCircleDifference t z) ^ 2 ∂referenceCirclePairMeasure) =
      4 * t ^ 2 := by
  have h := cosineLaw_eq_pairAngleAverage t (fun y => y ^ 2) (by fun_prop)
  change (∫ z, (2 * t * circleCosDiffAbs z) ^ 2 ∂referenceCirclePairMeasure) = _
  rw [referenceCirclePairMeasure, h, ← continuousDiffSecondMoment_eq_law]
  unfold continuousDiffSecondMoment
  congr 1
  funext a b
  rw [← sq_abs (2 * t * |Real.cos a - Real.cos b|), abs_scaled_cosDiff, sq_abs]

lemma referenceCircleDifference_cos_characteristic (t u : ℝ) :
    (∫ z, Real.cos (u * referenceCircleDifference t z) ∂referenceCirclePairMeasure) =
      besselJ 0 (2 * t * u) ^ 2 := by
  let f : ℝ → ℝ := fun a => Real.cos (u * (2 * t * Real.cos a))
  let g : ℝ → ℝ := fun a => Real.sin (u * (2 * t * Real.cos a))
  have hpair : pairAngleAverage (fun a b =>
      Real.cos (u * (2 * t * (Real.cos a - Real.cos b)))) =
      besselJ 0 (2 * t * u) ^ 2 := by
    have hfun : (fun a b => Real.cos (u * (2 * t * (Real.cos a - Real.cos b)))) =
        (fun a b => f a * f b + g a * g b) := by
      funext a b
      dsimp [f, g]
      rw [show u * (2 * t * (Real.cos a - Real.cos b)) =
        u * (2 * t * Real.cos a) - u * (2 * t * Real.cos b) by ring,
        Real.cos_sub]
    rw [hfun, pairAngleAverage_add_of_continuous _ _ (by fun_prop) (by fun_prop),
      ← angleAverage_product, ← angleAverage_product]
    change referenceCosChar t u * referenceCosChar t u +
      referenceSinChar t u * referenceSinChar t u = _
    rw [referenceCosChar_eq, referenceSinChar_eq_zero]
    ring
  have hc := cosineLaw_eq_pairAngleAverage t (fun y => Real.cos (u * y)) (by fun_prop)
  change (∫ z, Real.cos (u * (2 * t * circleCosDiffAbs z))
    ∂referenceCirclePairMeasure) = _
  rw [referenceCirclePairMeasure, hc]
  calc
    pairAngleAverage (fun a b => Real.cos (u * (2 * t * |Real.cos a - Real.cos b|))) =
        pairAngleAverage (fun a b => Real.cos (u * (2 * t * (Real.cos a - Real.cos b)))) := by
      congr 1
      funext a b
      let C := 2 * t * |Real.cos a - Real.cos b|
      let D := 2 * t * (Real.cos a - Real.cos b)
      let A := u * C
      let B := u * D
      change Real.cos A = Real.cos B
      have hCD : |C| = |D| := by
        dsimp [C, D]
        exact abs_scaled_cosDiff t a b
      have habs : |A| = |B| := by
        dsimp [A, B]
        rw [abs_mul, hCD, ← abs_mul]
      rw [← Real.cos_abs A, habs, Real.cos_abs]
    _ = _ := hpair

/-- Nonnegative cosine-kernel moment of `D₀` at one frequency. -/
noncomputable def referenceAbsCharacteristicMoment (t u : ℝ) : ℝ :=
  ∫ z, cosKernel (referenceCircleDifference t z) u ∂referenceCirclePairMeasure

lemma referenceAbsCharacteristicMoment_eq_pairAngleAverage (t u : ℝ) :
    referenceAbsCharacteristicMoment t u =
      pairAngleAverage (fun a b => cosKernel (2 * t * (Real.cos a - Real.cos b)) u) := by
  have hc := cosineLaw_eq_pairAngleAverage t (fun y => cosKernel y u) (by
    unfold cosKernel
    fun_prop)
  unfold referenceAbsCharacteristicMoment referenceCircleDifference
  rw [referenceCirclePairMeasure, hc]
  congr 1
  funext a b
  let A := 2 * t * |Real.cos a - Real.cos b|
  let B := 2 * t * (Real.cos a - Real.cos b)
  change cosKernel A u = cosKernel B u
  calc
    cosKernel A u = cosKernel |A| u := (cosKernel_abs _ _).symm
    _ = cosKernel |B| u := by
      dsimp [A, B]
      rw [abs_scaled_cosDiff]
    _ = _ := cosKernel_abs _ _

lemma referenceAbsCharacteristicMoment_eq (t u : ℝ) :
    referenceAbsCharacteristicMoment t u =
      (1 - besselJ 0 (2 * t * u) ^ 2) / u ^ 2 := by
  have hcos : Integrable (fun z => Real.cos (u * referenceCircleDifference t z))
      referenceCirclePairMeasure := by
    have hcont : Continuous (fun z => Real.cos (u * referenceCircleDifference t z)) := by
      unfold referenceCircleDifference
      exact Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.mul continuous_circleCosDiffAbs))
    apply Integrable.of_bound hcont.aestronglyMeasurable 1
    filter_upwards [] with z
    exact Real.abs_cos_le_one _
  unfold referenceAbsCharacteristicMoment cosKernel
  rw [integral_div, integral_sub (integrable_const 1) hcos,
    integral_const, referenceCircleDifference_cos_characteristic]
  simp [measureReal_def]

lemma integrable_referenceCircleDifference_cosKernel (t : ℝ) :
    Integrable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      cosKernel (referenceCircleDifference t zu.1) zu.2)
      (referenceCirclePairMeasure.prod (volume.restrict (Set.Ioi 0))) := by
  have hmeas : Measurable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      cosKernel (referenceCircleDifference t zu.1) zu.2) := by
    have hD : Measurable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
        referenceCircleDifference t zu.1) :=
      (continuous_circleCosDiffAbs.measurable.comp measurable_fst).const_mul (2 * t)
    have harg := measurable_snd.mul hD
    unfold cosKernel
    exact (measurable_const.sub (Real.measurable_cos.comp harg)).div (by fun_prop)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with z
    exact integrableOn_cosKernel _
  · have hmajor : Integrable (fun _z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
        (4 * |t|) * (Real.pi / 2)) referenceCirclePairMeasure := integrable_const _
    apply Integrable.mono' hmajor
    · exact hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [] with z
      have hnonneg : (fun u => ‖cosKernel (referenceCircleDifference t z) u‖) =
          (fun u => cosKernel (referenceCircleDifference t z) u) := by
        funext u
        exact Real.norm_of_nonneg (cosKernel_nonneg _ _)
      rw [hnonneg, integral_cosKernel, Real.norm_of_nonneg]
      · exact mul_le_mul_of_nonneg_right (abs_referenceCircleDifference_le t z)
          (by positivity)
      · exact mul_nonneg (abs_nonneg _) (by positivity)

/-- **Continuous reference absolute moment as a Fourier integral.** -/
theorem continuousDiffAbsMoment_eq_fourier (t : ℝ) :
    continuousDiffAbsMoment t =
      (2 / Real.pi) * ∫ u in Set.Ioi 0, referenceAbsCharacteristicMoment t u := by
  let F : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) → ℝ → ℝ :=
    fun z u => cosKernel (referenceCircleDifference t z) u
  have hF := integrable_referenceCircleDifference_cosKernel t
  have hswap : (∫ z, (∫ u in Set.Ioi 0, F z u) ∂referenceCirclePairMeasure) =
      ∫ u in Set.Ioi 0, ∫ z, F z u ∂referenceCirclePairMeasure := by
    exact (integral_integral hF).trans (integral_prod_symm (Function.uncurry F) hF)
  have hleft : (∫ z, |referenceCircleDifference t z| * (Real.pi / 2)
      ∂referenceCirclePairMeasure) =
      ∫ u in Set.Ioi 0, referenceAbsCharacteristicMoment t u := by
    calc
      _ = ∫ z, (∫ u in Set.Ioi 0, F z u) ∂referenceCirclePairMeasure := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (integral_cosKernel _).symm
      _ = _ := hswap
  rw [integral_mul_const, referenceCircleDifference_abs_moment_eq] at hleft
  field_simp [Real.pi_ne_zero]
  linarith

/-- Logarithmic cosine-kernel moment of `D₀` at one frequency. -/
noncomputable def referenceLogCharacteristicMoment (t u : ℝ) : ℝ :=
  ∫ z, logCosineKernel (referenceCircleDifference t z) u ∂referenceCirclePairMeasure

lemma referenceLogCharacteristicMoment_eq_pairAngleAverage (t u : ℝ) :
    referenceLogCharacteristicMoment t u =
      pairAngleAverage (fun a b => logCosineKernel (2 * t * (Real.cos a - Real.cos b)) u) := by
  have hc := cosineLaw_eq_pairAngleAverage t (fun y => logCosineKernel y u) (by
    unfold logCosineKernel
    fun_prop)
  unfold referenceLogCharacteristicMoment referenceCircleDifference
  rw [referenceCirclePairMeasure, hc]
  congr 1
  funext a b
  let A := 2 * t * |Real.cos a - Real.cos b|
  let B := 2 * t * (Real.cos a - Real.cos b)
  change logCosineKernel A u = logCosineKernel B u
  calc
    logCosineKernel A u = logCosineKernel |A| u := (logCosineKernel_abs _ _).symm
    _ = logCosineKernel |B| u := by
      dsimp [A, B]
      rw [abs_scaled_cosDiff]
    _ = _ := logCosineKernel_abs _ _

lemma referenceCircleDifference_logSecond_eq (t : ℝ) :
    (∫ z, logSecond (referenceCircleDifference t z) ∂referenceCirclePairMeasure) =
      continuousDiffLogSecondMoment t := by
  have h := cosineLaw_eq_pairAngleAverage t logSecond continuous_logSecond
  change (∫ z, logSecond (2 * t * circleCosDiffAbs z)
    ∂referenceCirclePairMeasure) = _
  rw [referenceCirclePairMeasure, h]
  unfold continuousDiffLogSecondMoment
  congr 1
  funext a b
  let A := 2 * t * |Real.cos a - Real.cos b|
  let B := 2 * t * (Real.cos a - Real.cos b)
  change logSecond A = logSecond B
  calc
    logSecond A = logSecond |A| := (logSecond_abs _).symm
    _ = logSecond |B| := by
      dsimp [A, B]
      rw [abs_scaled_cosDiff]
    _ = _ := logSecond_abs _

lemma referenceLogCharacteristicMoment_eq (t u : ℝ) :
    referenceLogCharacteristicMoment t u =
      (besselJ 0 (2 * t * u) ^ 2 - 1 +
        (u ^ 2 / 2) * (4 * t ^ 2) * (if u < 1 then 1 else 0)) / u ^ 3 := by
  have hcos : Integrable (fun z => Real.cos (u * referenceCircleDifference t z))
      referenceCirclePairMeasure := by
    have hcont : Continuous (fun z => Real.cos (u * referenceCircleDifference t z)) := by
      unfold referenceCircleDifference
      exact Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.mul continuous_circleCosDiffAbs))
    apply Integrable.of_bound hcont.aestronglyMeasurable 1
    filter_upwards [] with z
    exact Real.abs_cos_le_one _
  have h2 : Integrable (fun z => (referenceCircleDifference t z) ^ 2)
      referenceCirclePairMeasure := by
    have hcont : Continuous (fun z => (referenceCircleDifference t z) ^ 2) := by
      unfold referenceCircleDifference
      exact (continuous_const.mul continuous_circleCosDiffAbs).pow 2
    apply Integrable.of_bound hcont.aestronglyMeasurable ((4 * |t|) ^ 2)
    filter_upwards [] with z
    have h := abs_referenceCircleDifference_le t z
    simpa only [norm_pow, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold referenceLogCharacteristicMoment logCosineKernel
  rw [integral_div]
  congr 1
  have hfun : (fun z => Real.cos (u * referenceCircleDifference t z) - 1 +
      (u * referenceCircleDifference t z) ^ 2 / 2 * (if u < 1 then 1 else 0)) =
      (fun z => (Real.cos (u * referenceCircleDifference t z) - 1) +
        (u ^ 2 / 2 * (if u < 1 then 1 else 0)) *
          (referenceCircleDifference t z) ^ 2) := by
    funext z
    ring
  rw [hfun]
  have hadd := integral_add (hcos.sub (integrable_const 1)) (h2.const_mul
    (u ^ 2 / 2 * (if u < 1 then 1 else 0)))
  have hsub := integral_sub hcos (integrable_const 1)
  calc
    _ = (∫ z, Real.cos (u * referenceCircleDifference t z) - 1
        ∂referenceCirclePairMeasure) +
        ∫ z, (u ^ 2 / 2 * (if u < 1 then 1 else 0)) *
          (referenceCircleDifference t z) ^ 2 ∂referenceCirclePairMeasure := by
      simpa only [Pi.sub_apply, Pi.add_apply] using hadd
    _ = _ := by
      rw [hsub, integral_const_mul, referenceCircleDifference_cos_characteristic,
        referenceCircleDifference_second_moment_eq]
      simp only [integral_const]
      simp [measureReal_def] <;> ring

lemma integrable_referenceCircleDifference_logCosineKernel (t : ℝ) :
    Integrable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      logCosineKernel (referenceCircleDifference t zu.1) zu.2)
      (referenceCirclePairMeasure.prod (volume.restrict (Set.Ioi 0))) := by
  have hD : Measurable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      referenceCircleDifference t zu.1) :=
    (continuous_circleCosDiffAbs.measurable.comp measurable_fst).const_mul (2 * t)
  have hpair : Measurable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      (referenceCircleDifference t zu.1, zu.2)) := hD.prodMk measurable_snd
  have hmeas : Measurable (fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      logCosineKernel (referenceCircleDifference t zu.1) zu.2) := by
    have h := measurable_logCosineKernel_uncurry.comp hpair
    simpa only [Function.comp_def, Function.uncurry] using h
  apply (integrable_prod_iff
    (f := fun zu : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) × ℝ =>
      logCosineKernel (referenceCircleDifference t zu.1) zu.2)
    hmeas.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with z
    exact integrableOn_logCosineKernel _
  · have hmajor : Integrable (fun _z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
        3 + 2 * ((4 * |t|) ^ 2 + (4 * |t|) ^ 3)) referenceCirclePairMeasure :=
      integrable_const _
    apply Integrable.mono' hmajor
    · exact hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [] with z
      rw [Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))]
      have hDabs := abs_referenceCircleDifference_le t z
      have hD0 := abs_nonneg (referenceCircleDifference t z)
      have h2 : (referenceCircleDifference t z) ^ 2 ≤ (4 * |t|) ^ 2 := by
        rw [← sq_abs (referenceCircleDifference t z)]
        exact pow_le_pow_left₀ hD0 hDabs 2
      have h3 : |referenceCircleDifference t z| ^ 3 ≤ (4 * |t|) ^ 3 :=
        pow_le_pow_left₀ hD0 hDabs 3
      calc
        (∫ u in Set.Ioi 0, ‖logCosineKernel (referenceCircleDifference t z) u‖) ≤
            3 + 2 * ((referenceCircleDifference t z) ^ 2 +
              |referenceCircleDifference t z| ^ 3) :=
          integral_norm_logCosineKernel_le_universal _
        _ ≤ _ := by linarith

/-- **Continuous reference logarithmic second moment as a Fourier integral.** -/
theorem continuousDiffLogSecondMoment_eq_fourier (t : ℝ) :
    continuousDiffLogSecondMoment t =
      2 * ((∫ u in Set.Ioi 0, referenceLogCharacteristicMoment t u) -
        logCosineConstant * (4 * t ^ 2)) := by
  let F : (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) → ℝ → ℝ :=
    fun z u => logCosineKernel (referenceCircleDifference t z) u
  have hF := integrable_referenceCircleDifference_logCosineKernel t
  have hswap : (∫ z, (∫ u in Set.Ioi 0, F z u) ∂referenceCirclePairMeasure) =
      ∫ u in Set.Ioi 0, ∫ z, F z u ∂referenceCirclePairMeasure := by
    exact (integral_integral hF).trans (integral_prod_symm (Function.uncurry F) hF)
  have hleft : (∫ z, (1 / 2 : ℝ) * logSecond (referenceCircleDifference t z) +
        logCosineConstant * (referenceCircleDifference t z) ^ 2
        ∂referenceCirclePairMeasure) =
      ∫ u in Set.Ioi 0, referenceLogCharacteristicMoment t u := by
    calc
      _ = ∫ z, (∫ u in Set.Ioi 0, F z u) ∂referenceCirclePairMeasure := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (integral_logCosineKernel _).symm
      _ = _ := hswap
  have hlogInt : Integrable (fun z => logSecond (referenceCircleDifference t z))
      referenceCirclePairMeasure := by
    have hcont : Continuous (fun z => logSecond (referenceCircleDifference t z)) := by
      unfold referenceCircleDifference
      exact continuous_logSecond.comp (continuous_const.mul continuous_circleCosDiffAbs)
    apply Integrable.of_bound hcont.aestronglyMeasurable ((4 * |t|) + (4 * |t|) ^ 3)
    filter_upwards [] with z
    have hDabs := abs_referenceCircleDifference_le t z
    have h3 : |referenceCircleDifference t z| ^ 3 ≤ (4 * |t|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hDabs 3
    exact (abs_logSecond_le _).trans (add_le_add hDabs h3)
  have h2Int : Integrable (fun z => (referenceCircleDifference t z) ^ 2)
      referenceCirclePairMeasure := by
    have hcont : Continuous (fun z => (referenceCircleDifference t z) ^ 2) := by
      unfold referenceCircleDifference
      exact (continuous_const.mul continuous_circleCosDiffAbs).pow 2
    apply Integrable.of_bound hcont.aestronglyMeasurable ((4 * |t|) ^ 2)
    filter_upwards [] with z
    have h := abs_referenceCircleDifference_le t z
    simpa only [norm_pow, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [integral_add (hlogInt.const_mul (1 / 2 : ℝ)) (h2Int.const_mul logCosineConstant),
    integral_const_mul, integral_const_mul,
    referenceCircleDifference_second_moment_eq,
    referenceCircleDifference_logSecond_eq] at hleft
  linarith

end LargestTypicalDegrees
