/-
The improper Fresnel integral and its Gaussian leading asymptotic.

The oscillatory integral is not Lebesgue integrable on the half-line.  We use
its genuine improper limit, proved convergent by van der Corput's tail bound.
-/
import StationaryPhaseCore
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The finite oscillatory primitive, with phase `-a*x²`. -/
noncomputable def fresnelPartial (a R : ℝ) : ℂ :=
  ∫ x in 0..R, Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)

lemma hasDerivAt_fresnelPhase (a x : ℝ) :
    HasDerivAt (fun y : ℝ => -(a * y ^ 2)) (-(2 * a * x)) x := by
  have h := (hasDerivAt_pow 2 x).const_mul a |>.neg
  convert! h using 1 <;> ring

lemma hasDerivAt_fresnelPhase' (a x : ℝ) :
    HasDerivAt (fun y : ℝ => -(2 * a * y)) (-(2 * a)) x := by
  have h := (hasDerivAt_id x).const_mul (2 * a) |>.neg
  convert! h using 1 <;> ring

lemma intervalIntegrable_fresnelIntegrand (a b c : ℝ) :
    IntervalIntegrable (fun x : ℝ =>
      Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) volume b c := by
  apply ContinuousOn.intervalIntegrable
  fun_prop

lemma norm_fresnelPartial_le {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ‖fresnelPartial a R‖ ≤ 8 / Real.sqrt (2 * a) := by
  by_cases hR : 0 ≤ R
  · apply norm_integral_cexp_le_eight_div_sqrt
      (fun x : ℝ => -(a * x ^ 2)) (fun x => -(2 * a * x)) (fun _ => -(2 * a))
      hR (by positivity)
    · intro x hx
      exact hasDerivAt_fresnelPhase a x
    · intro x hx
      exact hasDerivAt_fresnelPhase' a x
    · fun_prop
    · intro x hx
      linarith
  · have hR0 : R ≤ 0 := le_of_not_ge hR
    rw [fresnelPartial, intervalIntegral.integral_symm R 0, norm_neg]
    apply norm_integral_cexp_le_eight_div_sqrt
      (fun x : ℝ => -(a * x ^ 2)) (fun x => -(2 * a * x)) (fun _ => -(2 * a))
      hR0 (by positivity)
    · intro x hx
      exact hasDerivAt_fresnelPhase a x
    · intro x hx
      exact hasDerivAt_fresnelPhase' a x
    · fun_prop
    · intro x hx
      linarith

lemma norm_fresnelTail_le {a R S : ℝ} (ha : 0 < a) (hR : 0 < R) (hRS : R ≤ S) :
    ‖∫ x in R..S, Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (a * R) := by
  have hm : 0 < 2 * a * R := by positivity
  have h := norm_integral_cexp_le_of_concave
    (fun x : ℝ => -(a * x ^ 2)) (fun x => -(2 * a * x)) (fun _ => -(2 * a))
    hRS hm
    (fun x hx => hasDerivAt_fresnelPhase a x)
    (fun x hx => hasDerivAt_fresnelPhase' a x)
    (by fun_prop) (m := 2 * a * R) (by
      intro x hx
      rw [Set.uIcc_of_le hRS] at hx
      have hx0 : 0 ≤ x := hR.le.trans hx.1
      rw [abs_of_nonpos (neg_nonpos.mpr (by positivity : 0 ≤ 2 * a * x))]
      nlinarith [hx.1])
    (by intro x hx; linarith)
  convert h using 1 <;> field_simp [ne_of_gt ha, ne_of_gt hR] <;> ring

lemma fresnelPartial_sub {a R S : ℝ} (hRS : R ≤ S) :
    fresnelPartial a S - fresnelPartial a R =
      ∫ x in R..S, Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_fresnelIntegrand a 0 R)
    (intervalIntegrable_fresnelIntegrand a R S)
  dsimp [fresnelPartial]
  linear_combination -h

/-- The oscillatory primitive is Cauchy along the real improper cutoff. -/
lemma cauchySeq_fresnelPartial {a : ℝ} (ha : 0 < a) :
    CauchySeq (fresnelPartial a) := by
  let b : ℝ → ℝ := fun R =>
    if R ≤ 0 then 16 / Real.sqrt (2 * a) else 2 / (a * R)
  apply cauchySeq_of_le_tendsto_0 b
  · intro R S N hNR hNS
    by_cases hN : N ≤ 0
    · simp only [b, if_pos hN, dist_eq_norm]
      calc
        ‖fresnelPartial a R - fresnelPartial a S‖ ≤
            ‖fresnelPartial a R‖ + ‖fresnelPartial a S‖ := norm_sub_le _ _
        _ ≤ 8 / Real.sqrt (2 * a) + 8 / Real.sqrt (2 * a) :=
          add_le_add (norm_fresnelPartial_le ha R) (norm_fresnelPartial_le ha S)
        _ = 16 / Real.sqrt (2 * a) := by ring
    · have hNpos : 0 < N := lt_of_not_ge hN
      rw [show b N = 2 / (a * N) by simp [b, hN]]
      rcases le_total R S with hRS | hSR
      · rw [dist_eq_norm, ← norm_neg, neg_sub, fresnelPartial_sub hRS]
        apply (norm_fresnelTail_le ha (hNpos.trans_le hNR) hRS).trans
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hNR ha.le)
      · rw [dist_comm, dist_eq_norm, ← norm_neg, neg_sub, fresnelPartial_sub hSR]
        apply (norm_fresnelTail_le ha (hNpos.trans_le hNS) hSR).trans
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hNS ha.le)
  · have hzero : Tendsto (fun R : ℝ => 2 / (a * R)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (2 / a : ℝ)
      convert h using 1
      · funext R
        field_simp [ne_of_gt ha]
      · simp
    apply hzero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp [b, not_le_of_gt hR]

/-- The genuine improper Fresnel integral. -/
noncomputable def fresnelImproper (a : ℝ) : ℂ :=
  if ha : 0 < a then Classical.choose (cauchySeq_tendsto_of_complete
    (cauchySeq_fresnelPartial ha)) else 0

lemma tendsto_fresnelPartial {a : ℝ} (ha : 0 < a) :
    Tendsto (fresnelPartial a) atTop (𝓝 (fresnelImproper a)) := by
  rw [fresnelImproper, dif_pos ha]
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete
    (cauchySeq_fresnelPartial ha))

lemma norm_fresnelImproper_le {a : ℝ} (ha : 0 < a) :
    ‖fresnelImproper a‖ ≤ 8 / Real.sqrt (2 * a) := by
  apply le_of_tendsto (tendsto_fresnelPartial ha).norm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact norm_fresnelPartial_le ha R

lemma norm_fresnelPartial_sub_improper_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖fresnelPartial a R - fresnelImproper a‖ ≤ 2 / (a * R) := by
  apply le_of_tendsto
    ((tendsto_const_nhds.sub (tendsto_fresnelPartial ha)).norm)
  filter_upwards [eventually_ge_atTop R] with S hRS
  rw [← norm_neg, neg_sub, fresnelPartial_sub hRS]
  exact norm_fresnelTail_le ha hR hRS

/-- The damped finite Gaussian integral. -/
noncomputable def dampedGaussianPartial (b : ℂ) (R : ℝ) : ℂ :=
  ∫ x in 0..R, Complex.exp (-b * (x : ℂ) ^ 2)

lemma hasDerivAt_fresnelPartial (a x : ℝ) :
    HasDerivAt (fresnelPartial a)
      (Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) x := by
  let g : ℝ → ℂ := fun y => Complex.exp (((-(a * y ^ 2) : ℝ) : ℂ) * Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

lemma hasDerivAt_gaussianDamping (ε x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-ε * y ^ 2))
      (Real.exp (-ε * x ^ 2) * (-(2 * ε * x))) x := by
  have hp : HasDerivAt (fun y : ℝ => -ε * y ^ 2) (-(2 * ε * x)) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (-ε)
    convert! h using 1 <;> ring
  convert hp.exp using 1 <;> ring

lemma dampedGaussianPartial_eq_abel {a ε R : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    dampedGaussianPartial ((ε : ℂ) + (a : ℂ) * Complex.I) R =
      (Real.exp (-ε * R ^ 2) : ℂ) * fresnelPartial a R +
        ∫ x in 0..R, ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
          fresnelPartial a x := by
  let D : ℝ → ℝ := fun x => Real.exp (-ε * x ^ 2)
  let D' : ℝ → ℝ := fun x => Real.exp (-ε * x ^ 2) * (-(2 * ε * x))
  let F : ℝ → ℂ := fresnelPartial a
  let F' : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  have hD (x : ℝ) : HasDerivAt D (D' x) x := hasDerivAt_gaussianDamping ε x
  have hF (x : ℝ) : HasDerivAt F (F' x) x := hasDerivAt_fresnelPartial a x
  have hDcont : ContinuousOn (fun x => (D x : ℂ)) (Set.uIcc 0 R) :=
    Complex.continuous_ofReal.comp_continuousOn
      (HasDerivAt.continuousOn (fun x hx => hD x))
  have hFcont : ContinuousOn F (Set.uIcc 0 R) :=
    HasDerivAt.continuousOn (fun x hx => hF x)
  have hD'cont : ContinuousOn (fun x => (D' x : ℂ)) (Set.uIcc 0 R) := by
    dsimp [D']
    fun_prop
  have hF'cont : ContinuousOn F' (Set.uIcc 0 R) := by
    dsimp [F']
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hDcont hFcont
    (fun x hx => (hD x).ofReal_comp) (fun x hx => hF x)
    hD'cont.intervalIntegrable hF'cont.intervalIntegrable
  have hpoint (x : ℝ) : (D x : ℂ) * F' x =
      Complex.exp (-((ε : ℂ) + (a : ℂ) * Complex.I) * (x : ℂ) ^ 2) := by
    dsimp [D, F']
    rw [show -((ε : ℂ) + (a : ℂ) * Complex.I) * (x : ℂ) ^ 2 =
      ((-ε * x ^ 2 : ℝ) : ℂ) + ((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    rw [Complex.exp_add]
    simp only [Complex.ofReal_exp]
  have hleft : (∫ x in 0..R, (D x : ℂ) * F' x) =
      dampedGaussianPartial ((ε : ℂ) + (a : ℂ) * Complex.I) R := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hpoint x
  have hzero : F 0 = 0 := by simp [F, fresnelPartial]
  rw [hleft, hzero, mul_zero, sub_zero] at hibp
  rw [hibp]
  change (D R : ℂ) * F R - (∫ x in 0..R, (D' x : ℂ) * F x) =
    (D R : ℂ) * F R + ∫ x in 0..R,
      ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * F x
  rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp [D']
  push_cast
  ring

lemma continuous_fresnelPartial (a : ℝ) : Continuous (fresnelPartial a) := by
  let g : ℝ → ℂ := fun y => Complex.exp (((-(a * y ^ 2) : ℝ) : ℂ) * Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  exact (intervalIntegral.differentiable_integral_of_continuous hg).continuous

lemma integrable_abelWeight (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : ℝ => ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ)) := by
  have h := (integrable_mul_exp_neg_mul_sq hε).const_mul (2 * ε)
  have hC : Integrable (fun x : ℝ =>
      ((2 * ε * (x * Real.exp (-ε * x ^ 2)) : ℝ) : ℂ)) := h.ofReal
  convert hC using 1
  funext x
  push_cast
  ring

lemma integrable_abelWeight_mul {ε C : ℝ} (hε : 0 < ε) (G : ℝ → ℂ)
    (hG : Continuous G) (hGC : ∀ x, ‖G x‖ ≤ C) :
    Integrable (fun x : ℝ => ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * G x) := by
  apply (integrable_abelWeight ε hε).mul_bdd hG.aestronglyMeasurable
  exact ae_of_all _ hGC

lemma tendsto_damping_mul_fresnel {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun R : ℝ => (Real.exp (-ε * R ^ 2) : ℂ) * fresnelPartial a R)
      atTop (𝓝 0) := by
  have hD : Tendsto (fun R : ℝ => Real.exp (-ε * R ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (neg_lt_zero.2 hε))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero
    (g := fun R : ℝ => Real.exp (-ε * R ^ 2) * (8 / Real.sqrt (2 * a)))
    (fun R => norm_nonneg _)
  · intro R
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_fresnelPartial_le ha R) (Real.exp_pos _).le
  · simpa only [neg_mul, zero_mul] using
      hD.mul_const (8 / Real.sqrt (2 * a))

lemma integral_gaussian_eq_abel {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) + (a : ℂ) * Complex.I) * (x : ℂ) ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
        fresnelPartial a x := by
  let b : ℂ := (ε : ℂ) + (a : ℂ) * Complex.I
  have hb : 0 < b.re := by dsimp [b]; simp [hε]
  have hgauss : Tendsto (dampedGaussianPartial b) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-b * (x : ℂ) ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrable_cexp_neg_mul_sq hb).integrableOn
      tendsto_id
  have hweight : Tendsto (fun R : ℝ => ∫ x in 0..R,
      ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * fresnelPartial a x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
        fresnelPartial a x)) := by
    apply intervalIntegral_tendsto_integral_Ioi 0
      _ tendsto_id
    exact (integrable_abelWeight_mul hε (fresnelPartial a)
      (continuous_fresnelPartial a) (norm_fresnelPartial_le ha)).integrableOn
  have hright := (tendsto_damping_mul_fresnel ha hε).add hweight
  simp only [zero_add] at hright
  apply tendsto_nhds_unique
    (hgauss.congr' (Eventually.of_forall (fun R => dampedGaussianPartial_eq_abel ha hε)))
  exact hright

lemma integral_abelWeight {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Set.Ioi (0 : ℝ), ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ)) = 1 := by
  have hm := integral_mul_cexp_neg_mul_sq (b := (ε : ℂ)) (by simpa using hε)
  calc
    (∫ x in Set.Ioi (0 : ℝ), ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ)) =
        (2 * ε : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * Complex.exp (-(ε : ℂ) * (x : ℂ) ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      push_cast
      ring
    _ = (2 * ε : ℂ) * (2 * (ε : ℂ))⁻¹ := by rw [hm]
    _ = 1 := by
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']

lemma integral_gaussian_sub_improper_eq_abel {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) + (a : ℂ) * Complex.I) * (x : ℂ) ^ 2)) -
        fresnelImproper a =
      ∫ x in Set.Ioi (0 : ℝ), ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
        (fresnelPartial a x - fresnelImproper a) := by
  let w : ℝ → ℂ := fun x => ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fresnelPartial a
  let L : ℂ := fresnelImproper a
  have hF : IntegrableOn (fun x => w x * F x) (Set.Ioi (0 : ℝ)) :=
    (integrable_abelWeight_mul hε F (continuous_fresnelPartial a)
      (norm_fresnelPartial_le ha)).integrableOn
  have hL : IntegrableOn (fun x => w x * L) (Set.Ioi (0 : ℝ)) :=
    (integrable_abelWeight ε hε).mul_const L |>.integrableOn
  rw [integral_gaussian_eq_abel ha hε]
  change (∫ x in Set.Ioi (0 : ℝ), w x * F x) - L = ∫ x in Set.Ioi (0 : ℝ), w x * (F x - L)
  have hpoint (x : ℝ) : w x * (F x - L) = w x * F x - w x * L := by ring
  rw [show (fun x => w x * (F x - L)) = (fun x => w x * F x - w x * L) from
    funext hpoint]
  rw [MeasureTheory.integral_sub hF hL]
  have hmass : (∫ x in Set.Ioi (0 : ℝ), w x) = 1 := integral_abelWeight hε
  rw [MeasureTheory.integral_mul_const, hmass, one_mul]

end LargestTypicalDegrees
