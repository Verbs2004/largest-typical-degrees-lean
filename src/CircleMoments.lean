import ArcsinePairMoments

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

local instance instFactPiPosCircleMoments : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance instFactTwoPiPosCircleMoments : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Normalized integral over the square of side `T`. -/
noncomputable def normalizedPairIntegral (T : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  (1 / T ^ 2) * ∫ a in 0..T, ∫ b in 0..T, F a b

/-- Normalized Haar integration on a circle is integration over any of its
fundamental intervals. -/
theorem circleAverage_eq_interval {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℝ) :
    (∫ u, f u ∂AddCircle.haarAddCircle) = (1 / T) * ∫ a in 0..T, f a := by
  rw [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage T 0 f]
  simp [smul_eq_mul, one_div]

/-- A continuous function on a compact circle is Haar-integrable. -/
theorem integrable_circle {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

/-- Iterated normalized Haar integration on a torus is the normalized square
integral over a fundamental domain. -/
theorem circlePairAverage_eq_normalizedPairIntegral {T : ℝ} [Fact (0 < T)]
    (F : AddCircle T × AddCircle T → ℝ) (hF : Continuous F) :
    (∫ z, F z ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) =
      normalizedPairIntegral T (fun a b => F (a, b)) := by
  have hInt : Integrable (Function.uncurry (fun a b => F (a, b)))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    rw [← integrableOn_univ]
    exact hF.continuousOn.integrableOn_compact isCompact_univ
  rw [← MeasureTheory.integral_integral hInt]
  rw [circleAverage_eq_interval]
  simp_rw [circleAverage_eq_interval]
  unfold normalizedPairIntegral
  rw [intervalIntegral.integral_const_mul]
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  field_simp [hT]

/-- Continuity of an inner interval integral of a jointly continuous function. -/
theorem continuous_inner_intervalIntegral {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a => ∫ b in 0..Real.pi, F a b) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) hF
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) Real.pi))
  apply h.congr
  intro a
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Reflection about `2π` doubles the integral of a continuous function of
cosine from `[0,π]` to `[0,2π]`. -/
theorem integral_cos_two_pi (H : ℝ → ℝ) (hH : Continuous H) :
    (∫ a in 0..2 * Real.pi, H (Real.cos a)) =
      2 * ∫ a in 0..Real.pi, H (Real.cos a) := by
  have hc : Continuous (fun a => H (Real.cos a)) := hH.comp Real.continuous_cos
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 Real.pi)
    (hc.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hreflect : (∫ a in Real.pi..2 * Real.pi, H (Real.cos a)) =
      ∫ a in 0..Real.pi, H (Real.cos a) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun a => H (Real.cos a)) (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi)
    have hpi : 2 * Real.pi - Real.pi = Real.pi := by ring
    simpa only [Real.cos_two_pi_sub, sub_self, hpi] using h
  linarith

/-- The normalized cosine average on `[0,2π]^2` agrees with that on `[0,π]^2`. -/
theorem normalizedPairIntegral_cos_two_pi {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    normalizedPairIntegral (2 * Real.pi) (fun a b => F (Real.cos a) (Real.cos b)) =
      normalizedPairIntegral Real.pi (fun a b => F (Real.cos a) (Real.cos b)) := by
  have hinner (a : ℝ) :
      (∫ b in 0..2 * Real.pi, F (Real.cos a) (Real.cos b)) =
        2 * ∫ b in 0..Real.pi, F (Real.cos a) (Real.cos b) := by
    apply integral_cos_two_pi
    exact hF.comp (continuous_const.prodMk continuous_id)
  let H : ℝ → ℝ := fun x => ∫ b in 0..Real.pi, F x (Real.cos b)
  have hHc : Continuous H := by
    apply continuous_inner_intervalIntegral
    exact hF.comp (continuous_fst.prodMk (Real.continuous_cos.comp continuous_snd))
  have houter : (∫ a in 0..2 * Real.pi, H (Real.cos a)) =
      2 * ∫ a in 0..Real.pi, H (Real.cos a) := integral_cos_two_pi H hHc
  unfold normalizedPairIntegral
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  change (1 / (2 * Real.pi) ^ 2) * (2 * ∫ a in 0..2 * Real.pi, H (Real.cos a)) = _
  rw [houter]
  field_simp [Real.pi_ne_zero]
  ring

/-- Cosine-difference and sine-product laws can be compared for an arbitrary
strongly measurable scalar test function. -/
theorem integral_cosDiff_law (t : ℝ) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ z, f (2 * t * circleCosDiffAbs z) ∂
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
        Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))) =
    ∫ z, f (t * circleSinProduct z) ∂
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
        Measure (AddCircle Real.pi × AddCircle Real.pi)) := by
  have hgcos : Measurable (fun z => 2 * t * circleCosDiffAbs z) :=
    (continuous_circleCosDiffAbs.const_mul _).measurable
  have hgsin : Measurable (fun z => t * circleSinProduct z) :=
    (continuous_circleSinProduct.const_mul _).measurable
  calc
    _ = ∫ y, f y ∂Measure.map (fun z => 2 * t * circleCosDiffAbs z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) :=
      (integral_map_of_stronglyMeasurable hgcos hf).symm
    _ = ∫ y, f y ∂Measure.map (fun z => t * circleSinProduct z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle Real.pi × AddCircle Real.pi)) := by
      rw [map_circleCosDiffAbs]
    _ = _ := integral_map_of_stronglyMeasurable hgsin hf

@[simp] theorem logSecond_abs (y : ℝ) : logSecond |y| = logSecond y := by
  unfold logSecond
  rw [sq_abs, abs_abs]

@[simp] theorem circleSinProduct_coe (a b : ℝ) :
    circleSinProduct ((a : AddCircle Real.pi), (b : AddCircle Real.pi)) =
      |4 * Real.sin a * Real.sin b| := by
  simp [circleSinProduct, abs_mul]

end LargestTypicalDegrees.RandomizedRounding

namespace LargestTypicalDegrees.RandomizedRounding

local instance instFactPiPosCircleMomentsLaw : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance instFactTwoPiPosCircleMomentsLaw : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Fundamental-domain evaluation of a continuous scalar moment of the cosine
difference. -/
theorem cosineLaw_eq_pairAngleAverage (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z, f (2 * t * circleCosDiffAbs z) ∂
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
        Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))) =
      pairAngleAverage (fun a b => f (2 * t * |Real.cos a - Real.cos b|)) := by
  let F : ℝ → ℝ → ℝ := fun x y => f (2 * t * |x - y|)
  have hF : Continuous (Function.uncurry F) := by
    apply hf.comp
    exact (continuous_const.mul
      ((continuous_fst.sub continuous_snd).abs))
  have hc : Continuous (fun z => f (2 * t * circleCosDiffAbs z)) :=
    hf.comp (continuous_circleCosDiffAbs.const_mul _)
  calc
    _ = normalizedPairIntegral (2 * Real.pi)
        (fun a b => f (2 * t * |Real.cos a - Real.cos b|)) := by
      simpa [circleCosDiffAbs] using circlePairAverage_eq_normalizedPairIntegral _ hc
    _ = normalizedPairIntegral Real.pi
        (fun a b => f (2 * t * |Real.cos a - Real.cos b|)) :=
      normalizedPairIntegral_cos_two_pi hF
    _ = _ := rfl

/-- Fundamental-domain evaluation of a continuous scalar moment of the sine
product. -/
theorem sineLaw_eq_pairAngleAverage (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z, f (t * circleSinProduct z) ∂
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
        Measure (AddCircle Real.pi × AddCircle Real.pi))) =
      pairAngleAverage (fun a b => f (t * |4 * Real.sin a * Real.sin b|)) := by
  have hc : Continuous (fun z => f (t * circleSinProduct z)) :=
    hf.comp (continuous_circleSinProduct.const_mul _)
  change _ = normalizedPairIntegral Real.pi
    (fun a b => f (t * |4 * Real.sin a * Real.sin b|))
  simpa only [circleSinProduct_coe] using
    (circlePairAverage_eq_normalizedPairIntegral _ hc :
      _ = normalizedPairIntegral Real.pi _)

/-- Scalar test-function form of the cosine/sine law identity in angle
coordinates. -/
theorem pairAngleAverage_cosDiffAbs_law (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    pairAngleAverage (fun a b => f (2 * t * |Real.cos a - Real.cos b|)) =
      pairAngleAverage (fun a b => f (t * |4 * Real.sin a * Real.sin b|)) := by
  rw [← cosineLaw_eq_pairAngleAverage t f hf, ← sineLaw_eq_pairAngleAverage t f hf]
  exact integral_cosDiff_law t f hf.stronglyMeasurable

theorem abs_scaled_cosDiff (t a b : ℝ) :
    |2 * t * (|Real.cos a - Real.cos b|)| = |2 * t * (Real.cos a - Real.cos b)| := by
  simp only [abs_mul, abs_abs]

theorem abs_scaled_sinProduct (t a b : ℝ) :
    |t * (|4 * Real.sin a * Real.sin b|)| = |4 * t * Real.sin a * Real.sin b| := by
  simp only [abs_mul, abs_abs]
  ring

/-- Exact first absolute moment of the continuous cosine difference. -/
theorem continuousDiffAbsMoment_eq {t : ℝ} (ht : 0 ≤ t) :
    continuousDiffAbsMoment t = 16 * t / Real.pi ^ 2 := by
  have hdirect : continuousDiffAbsMoment t =
      pairAngleAverage (fun a b => |2 * t * (|Real.cos a - Real.cos b|)|) := by
    unfold continuousDiffAbsMoment
    have hfun : (fun a b => |2 * t * (Real.cos a - Real.cos b)|) =
        (fun a b => |2 * t * (|Real.cos a - Real.cos b|)|) := by
      funext a b
      exact (abs_scaled_cosDiff t a b).symm
    rw [hfun]
  rw [hdirect, pairAngleAverage_cosDiffAbs_law t (fun y => |y|) continuous_abs]
  have hfun : (fun a b => |t * (|4 * Real.sin a * Real.sin b|)|) =
      (fun a b => |4 * t * Real.sin a * Real.sin b|) := by
    funext a b
    exact abs_scaled_sinProduct t a b
  rw [hfun]
  unfold pairAngleAverage
  exact reference_abs_sin_product t ht

/-- Exact second moment of the continuous cosine difference, also obtained by
law transport as a consistency check with the direct integral. -/
theorem continuousDiffSecondMoment_eq_law (t : ℝ) :
    continuousDiffSecondMoment t = 4 * t ^ 2 := by
  have hdirect : continuousDiffSecondMoment t =
      pairAngleAverage (fun a b => (2 * t * |Real.cos a - Real.cos b|) ^ 2) := by
    unfold continuousDiffSecondMoment
    have hfun : (fun a b => (2 * t * (Real.cos a - Real.cos b)) ^ 2) =
        (fun a b => (2 * t * |Real.cos a - Real.cos b|) ^ 2) := by
      funext a b
      have h := congrArg (fun y : ℝ => y ^ 2) (abs_scaled_cosDiff t a b)
      simpa only [sq_abs] using h.symm
    rw [hfun]
  rw [hdirect, pairAngleAverage_cosDiffAbs_law t (fun y => y ^ 2) (by fun_prop)]
  have hfun : (fun a b => (t * |4 * Real.sin a * Real.sin b|) ^ 2) =
      (fun a b => (4 * t * Real.sin a * Real.sin b) ^ 2) := by
    funext a b
    have h := congrArg (fun y : ℝ => y ^ 2) (abs_scaled_sinProduct t a b)
    simpa only [sq_abs] using h
  rw [hfun]
  unfold pairAngleAverage
  exact reference_sin_product_second_moment t

theorem pairAngleAverage_const_mul (F : ℝ → ℝ → ℝ) (c : ℝ) :
    pairAngleAverage (fun a b => c * F a b) = c * pairAngleAverage F := by
  unfold pairAngleAverage
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem pairAngleAverage_add_of_continuous (F G : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    pairAngleAverage (fun a b => F a b + G a b) =
      pairAngleAverage F + pairAngleAverage G := by
  have hFi (a : ℝ) : IntervalIntegrable (F a) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact hF.comp (continuous_const.prodMk continuous_id)
  have hGi (a : ℝ) : IntervalIntegrable (G a) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact hG.comp (continuous_const.prodMk continuous_id)
  have hFo : IntervalIntegrable (fun a => ∫ b in 0..Real.pi, F a b) volume 0 Real.pi :=
    (continuous_inner_intervalIntegral hF).intervalIntegrable _ _
  have hGo : IntervalIntegrable (fun a => ∫ b in 0..Real.pi, G a b) volume 0 Real.pi :=
    (continuous_inner_intervalIntegral hG).intervalIntegrable _ _
  unfold pairAngleAverage
  simp_rw [intervalIntegral.integral_add (hFi _) (hGi _)]
  rw [intervalIntegral.integral_add hFo hGo]
  ring

/-- Exact logarithmic second moment of the continuous cosine difference. -/
theorem continuousDiffLogSecondMoment_eq {t : ℝ} (ht : 0 < t) :
    continuousDiffLogSecondMoment t = 4 * t ^ 2 * Real.log t + 4 * t ^ 2 := by
  have hdirect : continuousDiffLogSecondMoment t =
      pairAngleAverage (fun a b => logSecond (2 * t * |Real.cos a - Real.cos b|)) := by
    unfold continuousDiffLogSecondMoment
    have hfun : (fun a b => logSecond (2 * t * (Real.cos a - Real.cos b))) =
        (fun a b => logSecond (2 * t * |Real.cos a - Real.cos b|)) := by
      funext a b
      have h := congrArg logSecond (abs_scaled_cosDiff t a b)
      simpa only [logSecond_abs] using h.symm
    rw [hfun]
  rw [hdirect, pairAngleAverage_cosDiffAbs_law t logSecond continuous_logSecond]
  have hfun : (fun a b => logSecond (t * |4 * Real.sin a * Real.sin b|)) =
      (fun a b => (4 * t * Real.sin a * Real.sin b) ^ 2 *
          Real.log |4 * Real.sin a * Real.sin b| +
        Real.log t * (4 * t * Real.sin a * Real.sin b) ^ 2) := by
    funext a b
    have heven : logSecond (t * |4 * Real.sin a * Real.sin b|) =
        logSecond (4 * t * Real.sin a * Real.sin b) := by
      calc
        _ = logSecond (|t * (|4 * Real.sin a * Real.sin b|)|) :=
          (logSecond_abs _).symm
        _ = logSecond (|4 * t * Real.sin a * Real.sin b|) :=
          congrArg logSecond (abs_scaled_sinProduct t a b)
        _ = _ := logSecond_abs _
    rw [heven]
    by_cases hS : 4 * Real.sin a * Real.sin b = 0
    · have hT : 4 * t * Real.sin a * Real.sin b = 0 := by
        rw [show 4 * t * Real.sin a * Real.sin b =
          t * (4 * Real.sin a * Real.sin b) by ring, hS, mul_zero]
      simp [logSecond, hS, hT]
    · have hlog : Real.log |4 * t * Real.sin a * Real.sin b| =
          Real.log t + Real.log |4 * Real.sin a * Real.sin b| := by
        have habs : |4 * t * Real.sin a * Real.sin b| =
            t * |4 * Real.sin a * Real.sin b| := by
          rw [show 4 * t * Real.sin a * Real.sin b =
            t * (4 * Real.sin a * Real.sin b) by ring, abs_mul, abs_of_pos ht]
        rw [habs, Real.log_mul ht.ne' (abs_ne_zero.mpr hS)]
      unfold logSecond
      rw [hlog]
      ring
  have hF : Continuous (Function.uncurry (fun a b =>
      (4 * t * Real.sin a * Real.sin b) ^ 2 *
        Real.log |4 * Real.sin a * Real.sin b|)) := by
    have heq : (Function.uncurry (fun a b =>
        (4 * t * Real.sin a * Real.sin b) ^ 2 *
          Real.log |4 * Real.sin a * Real.sin b|)) =
        Function.uncurry (fun a b => t ^ 2 * logSecond (4 * Real.sin a * Real.sin b)) := by
      funext p
      rcases p with ⟨a, b⟩
      unfold logSecond
      ring
    rw [heq]
    exact continuous_const.mul (continuous_logSecond.comp (by fun_prop))
  have hG : Continuous (Function.uncurry (fun a b =>
      Real.log t * (4 * t * Real.sin a * Real.sin b) ^ 2)) := by
    fun_prop
  rw [hfun, pairAngleAverage_add_of_continuous _ _ hF hG,
    pairAngleAverage_const_mul]
  have hRef : pairAngleAverage (fun a b =>
      (4 * t * Real.sin a * Real.sin b) ^ 2 *
        Real.log |4 * Real.sin a * Real.sin b|) = 4 * t ^ 2 := by
    simpa only [pairAngleAverage, mul_assoc] using reference_sin_product_log_moment t
  have hSecond : pairAngleAverage (fun a b =>
      (4 * t * Real.sin a * Real.sin b) ^ 2) = 4 * t ^ 2 := by
    exact reference_sin_product_second_moment t
  rw [hRef, hSecond]
  ring

end LargestTypicalDegrees.RandomizedRounding
