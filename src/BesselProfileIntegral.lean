/-
Finite-integral consequences of the Poissonized characteristic-function
comparison.  All truncation is explicit; no improper-integral claim is made.
-/
import BesselFourierComparison

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees.PoissonMean

/-- The integrand in the cumulative mean-profile comparison. -/
noncomputable def profileIntegrand (t u : ℝ) : ℝ :=
  ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ / u ^ 2

lemma continuousOn_profileIntegrand (t a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (profileIntegrand t) (Set.uIoc a b) := by
  have hJ : Continuous (besselJ 0) :=
    continuous_iff_continuousAt.mpr fun x =>
      (LargestTypicalDegrees.hasDerivAt_besselJ_zero x).continuousAt
  have harg : Continuous (fun u => poissonArgument t u) := by
    unfold poissonArgument
    fun_prop
  have hlin : Continuous (fun u : ℝ => 2 * t * u) := by fun_prop
  apply ContinuousOn.div
  · exact ((hJ.comp harg).sub (hJ.comp hlin)).norm.continuousOn
  · exact continuousOn_id.pow 2
  · intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu0 : 0 < u := ha.trans_lt hu.1
    exact pow_ne_zero 2 hu0.ne'

lemma intervalIntegrable_profileIntegrand_of_bound {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbound : ∀ u ∈ Set.uIoc a b, profileIntegrand t u ≤ g u) :
    IntervalIntegrable (profileIntegrand t) volume a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  apply Integrable.mono' hg
    ((continuousOn_profileIntegrand t a b ha hab).aestronglyMeasurable measurableSet_uIoc)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
  rw [Real.norm_of_nonneg]
  · exact hbound u hu
  · exact div_nonneg (norm_nonneg _) (sq_nonneg _)

/-- Crude linear majorant, valid throughout `0 < u ≤ 1`. -/
lemma profileIntegrand_le_linear {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu1 : u ≤ 1) :
    profileIntegrand t u ≤ 16 * t * u := by
  have hdiff := norm_besselJ_zero_sub_poissonArgument_le ht hu hu1
  have hsqrt : 1 ≤ Real.sqrt (1 + t * u) := Real.one_le_sqrt.mpr (by nlinarith)
  have hsimple : ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
      16 * (t * u ^ 3) := by
    calc
      ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
          16 * min (t * u ^ 3) 1 / Real.sqrt (1 + t * u) := hdiff
      _ ≤ 16 * min (t * u ^ 3) 1 := div_le_self (by positivity) hsqrt
      _ ≤ 16 * (t * u ^ 3) := by gcongr; exact min_le_left _ _
  dsimp [profileIntegrand]
  calc
    ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ / u ^ 2 ≤
        (16 * (t * u ^ 3)) / u ^ 2 := div_le_div_of_nonneg_right hsimple (sq_nonneg _)
    _ = 16 * t * u := by field_simp [hu.ne']

/-- Middle-regime square-root majorant. -/
lemma profileIntegrand_le_sqrt {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu1 : u ≤ 1)
    (_htu : 1 ≤ t * u) (hcube : t * u ^ 3 ≤ 1) :
    profileIntegrand t u ≤ 16 * Real.sqrt t * Real.sqrt u := by
  have hdiff := norm_besselJ_zero_sub_poissonArgument_le ht hu hu1
  rw [min_eq_left hcube] at hdiff
  have hden : Real.sqrt t * Real.sqrt u ≤ Real.sqrt (1 + t * u) := by
    calc
      Real.sqrt t * Real.sqrt u = Real.sqrt (t * u) := (Real.sqrt_mul ht.le u).symm
      _ ≤ Real.sqrt (1 + t * u) := Real.sqrt_le_sqrt (by nlinarith)
  have hdiff' : ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
      16 * (t * u ^ 3) / (Real.sqrt t * Real.sqrt u) := by
    apply hdiff.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  dsimp [profileIntegrand]
  calc
    ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ / u ^ 2 ≤
        (16 * (t * u ^ 3) / (Real.sqrt t * Real.sqrt u)) / u ^ 2 :=
      div_le_div_of_nonneg_right hdiff' (sq_nonneg _)
    _ = 16 * Real.sqrt t * Real.sqrt u := by
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      field_simp [hst.ne', hsu.ne', hu.ne']
      nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt hu.le]

/-- Late middle-regime `u^(-5/2)` majorant. -/
lemma profileIntegrand_le_neg_five_half {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu1 : u ≤ 1)
    (_htu : 1 ≤ t * u) (hcube : 1 ≤ t * u ^ 3) :
    profileIntegrand t u ≤ 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ) := by
  have hdiff := norm_besselJ_zero_sub_poissonArgument_le ht hu hu1
  rw [min_eq_right hcube] at hdiff
  have hden : Real.sqrt t * Real.sqrt u ≤ Real.sqrt (1 + t * u) := by
    calc
      Real.sqrt t * Real.sqrt u = Real.sqrt (t * u) := (Real.sqrt_mul ht.le u).symm
      _ ≤ Real.sqrt (1 + t * u) := Real.sqrt_le_sqrt (by nlinarith)
  have hdiff' : ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
      16 / (Real.sqrt t * Real.sqrt u) := by
    apply hdiff.trans
    simpa only [mul_one] using
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) (by positivity) hden)
  dsimp [profileIntegrand]
  calc
    ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ / u ^ 2 ≤
        (16 / (Real.sqrt t * Real.sqrt u)) / u ^ 2 :=
      div_le_div_of_nonneg_right hdiff' (sq_nonneg _)
    _ = 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ) := by
      have hu_pow : u ^ (5 / 2 : ℝ) = u ^ 2 * Real.sqrt u := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hu]
        rw [← Real.sqrt_eq_rpow]
        exact congrArg (fun z : ℝ => z * Real.sqrt u) (Real.rpow_natCast u 2)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        show (-5 / 2 : ℝ) = -(5 / 2) by norm_num,
        Real.rpow_neg ht.le, Real.rpow_neg hu.le, hu_pow, ← Real.sqrt_eq_rpow]
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      field_simp [hst.ne', hsu.ne', hu.ne']

/-- Tail majorant, valid for every positive `u`. -/
lemma profileIntegrand_le_inv_sq {t u : ℝ} (_hu : 0 < u) :
    profileIntegrand t u ≤ 16 / u ^ 2 := by
  have hJa : ‖besselJ 0 (poissonArgument t u)‖ ≤ 1 := by
    change ‖LargestTypicalDegrees.besselJZ (0 : ℤ) (poissonArgument t u)‖ ≤ 1
    exact LargestTypicalDegrees.norm_besselJZ_le_one _ _
  have hJb : ‖besselJ 0 (2 * t * u)‖ ≤ 1 := by
    change ‖LargestTypicalDegrees.besselJZ (0 : ℤ) (2 * t * u)‖ ≤ 1
    exact LargestTypicalDegrees.norm_besselJZ_le_one _ _
  have hsimple : ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤ 16 := by
    calc
      ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
          ‖besselJ 0 (poissonArgument t u)‖ + ‖besselJ 0 (2 * t * u)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
      _ ≤ 16 := by norm_num
  dsimp [profileIntegrand]
  exact div_le_div_of_nonneg_right hsimple (sq_nonneg _)

/-- The first two cutoffs satisfy `1/t ≤ t^(-1/3) ≤ 1`. -/
lemma profile_cutoffs {t : ℝ} (ht : 1 ≤ t) :
    0 < 1 / t ∧ 1 / t ≤ t ^ (-1 / 3 : ℝ) ∧ t ^ (-1 / 3 : ℝ) ≤ 1 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hB : 0 < t ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      1 / t = t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp [ht0.ne']
      _ ≤ t ^ (-1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  · calc
      t ^ (-1 / 3 : ℝ) ≤ t ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = 1 := Real.rpow_zero t

lemma profile_cube_cutoff {t : ℝ} (ht : 0 < t) :
    t * (t ^ (-1 / 3 : ℝ)) ^ 3 = 1 := by
  have hpow : (t ^ (-1 / 3 : ℝ)) ^ 3 = t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num [Real.rpow_neg_one]
  rw [hpow, mul_inv_cancel₀ ht.ne']

/-- Integral on the linear regime `0 < u < 1/t`. -/
lemma integral_profileIntegrand_zero {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in 0..1 / t, profileIntegrand t u) ≤ 8 / t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hA : 0 < 1 / t := by positivity
  have hg : IntervalIntegrable (fun u : ℝ => (16 * t) * u) volume 0 (1 / t) :=
    (by fun_prop : Continuous (fun u : ℝ => (16 * t) * u)).intervalIntegrable _ _
  have hf : IntervalIntegrable (profileIntegrand t) volume 0 (1 / t) := by
    apply intervalIntegrable_profileIntegrand_of_bound (a := 0) (b := 1 / t)
      (by positivity) hA.le (fun u => (16 * t) * u) hg
    intro u hu
    rw [Set.uIoc_of_le hA.le] at hu
    apply profileIntegrand_le_linear ht0 hu.1
    exact hu.2.trans (by exact (div_le_one ht0).2 ht)
  calc
    (∫ u in 0..1 / t, profileIntegrand t u) ≤
        ∫ u in 0..1 / t, (16 * t) * u := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hA.le hf hg
      intro u hu
      exact profileIntegrand_le_linear ht0 hu.1
        (hu.2.le.trans (by exact (div_le_one ht0).2 ht))
    _ = (16 * t) * (((1 / t) ^ 2 - 0 ^ 2) / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
    _ = 8 / t := by field_simp [ht0.ne']; ring

/-- Integral on the square-root regime `1/t ≤ u ≤ t^(-1/3)`. -/
lemma integral_profileIntegrand_sqrt {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in 1 / t..t ^ (-1 / 3 : ℝ), profileIntegrand t u) ≤ 16 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hA, hAB, hB1⟩ := profile_cutoffs ht
  have hB : 0 < t ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  let C : ℝ := 16 * Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ))
  have hg : IntervalIntegrable (fun _ : ℝ => C) volume (1 / t) (t ^ (-1 / 3 : ℝ)) :=
    intervalIntegrable_const
  have hf : IntervalIntegrable (profileIntegrand t) volume (1 / t) (t ^ (-1 / 3 : ℝ)) := by
    apply intervalIntegrable_profileIntegrand_of_bound hA.le hAB (fun _ => C) hg
    intro u hu
    rw [Set.uIoc_of_le hAB] at hu
    have hu0 : 0 < u := hA.trans hu.1
    have hu1 : u ≤ 1 := hu.2.trans hB1
    have hcube : t * u ^ 3 ≤ 1 := by
      have huB : u ^ 3 ≤ (t ^ (-1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hu0.le hu.2 3
      have hm := mul_le_mul_of_nonneg_left huB ht0.le
      rw [profile_cube_cutoff ht0] at hm
      exact hm
    have htu : 1 ≤ t * u := by
      have hAi : 1 ≤ t * (1 / t) := by rw [mul_one_div, div_self ht0.ne']
      have hm := mul_le_mul_of_nonneg_left hu.1.le ht0.le
      exact hAi.trans hm
    exact (profileIntegrand_le_sqrt ht0 hu0 hu1 htu hcube).trans (by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2)
        (by positivity : 0 ≤ 16 * Real.sqrt t))
  have hcancel : C * (t ^ (-1 / 3 : ℝ)) = 16 := by
    have hsq : (Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
        (t ^ (-1 / 3 : ℝ))) ^ 2 = 1 := by
      calc
        (Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
          (t ^ (-1 / 3 : ℝ))) ^ 2 =
            (Real.sqrt t) ^ 2 * (Real.sqrt (t ^ (-1 / 3 : ℝ))) ^ 2 *
              (t ^ (-1 / 3 : ℝ)) ^ 2 := by ring
        _ = t * (t ^ (-1 / 3 : ℝ)) ^ 3 := by
          rw [Real.sq_sqrt ht0.le, Real.sq_sqrt hB.le]
          ring
        _ = 1 := profile_cube_cutoff ht0
    have hq : Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
        (t ^ (-1 / 3 : ℝ)) = 1 := by
      have hq0 : 0 ≤ Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
          (t ^ (-1 / 3 : ℝ)) := by positivity
      nlinarith [hsq]
    dsimp [C]
    rw [show 16 * Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
      (t ^ (-1 / 3 : ℝ)) = 16 * (Real.sqrt t * Real.sqrt (t ^ (-1 / 3 : ℝ)) *
        (t ^ (-1 / 3 : ℝ))) by ring, hq, mul_one]
  calc
    (∫ u in 1 / t..t ^ (-1 / 3 : ℝ), profileIntegrand t u) ≤
        ∫ _u in 1 / t..t ^ (-1 / 3 : ℝ), C := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hAB hf hg
      intro u hu
      have hu1 : u ≤ 1 := hu.2.le.trans hB1
      have hcube : t * u ^ 3 ≤ 1 := by
        have huB : u ^ 3 ≤ (t ^ (-1 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (hA.trans hu.1).le hu.2.le 3
        have hm := mul_le_mul_of_nonneg_left huB ht0.le
        rw [profile_cube_cutoff ht0] at hm
        exact hm
      have htu : 1 ≤ t * u := by
        have hAi : 1 ≤ t * (1 / t) := by rw [mul_one_div, div_self ht0.ne']
        have hm := mul_le_mul_of_nonneg_left hu.1.le ht0.le
        exact hAi.trans hm
      exact (profileIntegrand_le_sqrt ht0 (hA.trans hu.1) hu1 htu hcube).trans (by
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2.le)
          (by positivity : 0 ≤ 16 * Real.sqrt t))
    _ = C * (t ^ (-1 / 3 : ℝ) - 1 / t) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]
    _ ≤ 16 := by
      have hnonneg : 0 ≤ C * (1 / t) := by dsimp [C]; positivity
      nlinarith

lemma profile_cutoff_pow_neg_three_half {t : ℝ} (ht : 0 < t) :
    (t ^ (-1 / 3 : ℝ)) ^ (-3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_mul ht.le]
  norm_num

/-- Integral on the late middle regime `t^(-1/3) ≤ u ≤ 1`. -/
lemma integral_profileIntegrand_neg_five_half {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in t ^ (-1 / 3 : ℝ)..1, profileIntegrand t u) ≤ 32 / 3 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hA, hAB, hB1⟩ := profile_cutoffs ht
  have hB : 0 < t ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hgcont : ContinuousOn (fun u : ℝ => 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ))
      (Set.uIcc (t ^ (-1 / 3 : ℝ)) 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow continuousOn_id continuousOn_const
    intro u hu
    rw [Set.uIcc_of_le hB1] at hu
    exact Or.inl (ne_of_gt (hB.trans_le hu.1))
  have hg : IntervalIntegrable (fun u : ℝ => 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ))
      volume (t ^ (-1 / 3 : ℝ)) 1 := hgcont.intervalIntegrable
  have hpoint (u : ℝ) (hu : u ∈ Set.uIoc (t ^ (-1 / 3 : ℝ)) 1) :
      profileIntegrand t u ≤ 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ) := by
    rw [Set.uIoc_of_le hB1] at hu
    have hu0 : 0 < u := hB.trans hu.1
    have hu1 : u ≤ 1 := hu.2
    have hcube : 1 ≤ t * u ^ 3 := by
      have hp : (t ^ (-1 / 3 : ℝ)) ^ 3 ≤ u ^ 3 :=
        pow_le_pow_left₀ hB.le hu.1.le 3
      have hm := mul_le_mul_of_nonneg_left hp ht0.le
      calc
        1 = t * (t ^ (-1 / 3 : ℝ)) ^ 3 := (profile_cube_cutoff ht0).symm
        _ ≤ t * u ^ 3 := hm
    have htu : 1 ≤ t * u := by
      have hu3u : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
      have hm := mul_le_mul_of_nonneg_left hu3u ht0.le
      exact hcube.trans hm
    exact profileIntegrand_le_neg_five_half ht0 hu0 hu1 htu hcube
  have hf : IntervalIntegrable (profileIntegrand t) volume (t ^ (-1 / 3 : ℝ)) 1 :=
    intervalIntegrable_profileIntegrand_of_bound hB.le hB1 _ hg hpoint
  have hr : (-5 / 2 : ℝ) ≠ -1 ∧ 0 ∉ Set.uIcc (t ^ (-1 / 3 : ℝ)) 1 := by
    constructor
    · norm_num
    · rw [Set.uIcc_of_le hB1]
      intro hz
      exact (not_le_of_gt hB) hz.1
  have hpow := profile_cutoff_pow_neg_three_half ht0
  have hcancel : t ^ (-1 / 2 : ℝ) * (t ^ (-1 / 3 : ℝ)) ^ (-3 / 2 : ℝ) = 1 := by
    rw [hpow, ← Real.rpow_add ht0]
    norm_num
  calc
    (∫ u in t ^ (-1 / 3 : ℝ)..1, profileIntegrand t u) ≤
        ∫ u in t ^ (-1 / 3 : ℝ)..1, 16 * t ^ (-1 / 2 : ℝ) * u ^ (-5 / 2 : ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hB1 hf hg
      intro u hu
      apply hpoint
      rw [Set.uIoc_of_le hB1]
      exact ⟨hu.1, hu.2.le⟩
    _ = 16 * t ^ (-1 / 2 : ℝ) *
        ((1 ^ (-5 / 2 + 1 : ℝ) - (t ^ (-1 / 3 : ℝ)) ^ (-5 / 2 + 1 : ℝ)) /
          (-5 / 2 + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr hr)]
    _ = (32 / 3) * (t ^ (-1 / 2 : ℝ) *
        (t ^ (-1 / 3 : ℝ)) ^ (-3 / 2 : ℝ) - t ^ (-1 / 2 : ℝ)) := by
      norm_num
      ring
    _ = (32 / 3) * (1 - t ^ (-1 / 2 : ℝ)) := by rw [hcancel]
    _ ≤ 32 / 3 := by
      have hp : 0 ≤ t ^ (-1 / 2 : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
      nlinarith

/-- Integral on `[1, R]`, for arbitrary finite `R ≥ 1`. -/
lemma integral_profileIntegrand_tail {t R : ℝ} (hR : 1 ≤ R) :
    (∫ u in 1..R, profileIntegrand t u) ≤ 16 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hgcont : ContinuousOn (fun u : ℝ => 16 * u ^ (-2 : ℝ)) (Set.uIcc 1 R) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow continuousOn_id continuousOn_const
    intro u hu
    rw [Set.uIcc_of_le hR] at hu
    exact Or.inl (ne_of_gt (zero_lt_one.trans_le hu.1))
  have hg : IntervalIntegrable (fun u : ℝ => 16 * u ^ (-2 : ℝ)) volume 1 R :=
    hgcont.intervalIntegrable
  have hpoint (u : ℝ) (hu : u ∈ Set.uIoc 1 R) : profileIntegrand t u ≤ 16 * u ^ (-2 : ℝ) := by
    rw [Set.uIoc_of_le hR] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    have h := profileIntegrand_le_inv_sq (t := t) hu0
    convert h using 1
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le]
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hu0.ne']
  have hf : IntervalIntegrable (profileIntegrand t) volume 1 R :=
    intervalIntegrable_profileIntegrand_of_bound zero_le_one hR _ hg hpoint
  have hr : (-2 : ℝ) ≠ -1 ∧ 0 ∉ Set.uIcc 1 R := by
    constructor
    · norm_num
    · rw [Set.uIcc_of_le hR]
      intro hz
      exact (not_le_of_gt zero_lt_one) hz.1
  calc
    (∫ u in 1..R, profileIntegrand t u) ≤ ∫ u in 1..R, 16 * u ^ (-2 : ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hR hf hg
      intro u hu
      apply hpoint
      rw [Set.uIoc_of_le hR]
      exact ⟨hu.1, hu.2.le⟩
    _ = 16 * ((R ^ (-2 + 1 : ℝ) - 1 ^ (-2 + 1 : ℝ)) / (-2 + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr hr)]
    _ = 16 * (1 - R⁻¹) := by
      norm_num [Real.rpow_neg_one]
      ring
    _ ≤ 16 := by
      have hp : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
      nlinarith

lemma intervalIntegrable_profileIntegrand_zero_one {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 < t) :
    IntervalIntegrable (profileIntegrand t) volume a b := by
  have hg : IntervalIntegrable (fun u : ℝ => (16 * t) * u) volume a b :=
    (by fun_prop : Continuous (fun u : ℝ => (16 * t) * u)).intervalIntegrable _ _
  apply intervalIntegrable_profileIntegrand_of_bound ha hab _ hg
  intro u hu
  rw [Set.uIoc_of_le hab] at hu
  exact profileIntegrand_le_linear ht (ha.trans_lt hu.1) (hu.2.trans hb)

lemma intervalIntegrable_profileIntegrand_tail_aux {t a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (profileIntegrand t) volume a b := by
  have hgcont : ContinuousOn (fun u : ℝ => 16 * u ^ (-2 : ℝ)) (Set.uIcc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow continuousOn_id continuousOn_const
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact Or.inl (ne_of_gt (zero_lt_one.trans_le (ha.trans hu.1)))
  have hg : IntervalIntegrable (fun u : ℝ => 16 * u ^ (-2 : ℝ)) volume a b :=
    hgcont.intervalIntegrable
  apply intervalIntegrable_profileIntegrand_of_bound (zero_le_one.trans ha) hab _ hg
  intro u hu
  rw [Set.uIoc_of_le hab] at hu
  have hu0 : 0 < u := zero_lt_one.trans_le (ha.trans hu.1.le)
  have h := profileIntegrand_le_inv_sq (t := t) hu0
  convert h using 1
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le]
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hu0.ne']

/-- **Uniform finite profile integral.**  This is the exact integral estimate
needed after the pointwise characteristic-function comparison; taking the
improper integral and proving the probabilistic profile identity are separate
steps and are not asserted here. -/
theorem integral_profileIntegrand_le {t R : ℝ} (ht : 1 ≤ t) (hR : 1 ≤ R) :
    (∫ u in 0..R, profileIntegrand t u) ≤ 152 / 3 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hA, hAB, hB1⟩ := profile_cutoffs ht
  have h0 : IntervalIntegrable (profileIntegrand t) volume 0 (1 / t) :=
    intervalIntegrable_profileIntegrand_zero_one le_rfl hA.le
      ((div_le_one ht0).2 ht) ht0
  have h1 : IntervalIntegrable (profileIntegrand t) volume (1 / t) (t ^ (-1 / 3 : ℝ)) :=
    intervalIntegrable_profileIntegrand_zero_one hA.le hAB hB1 ht0
  have h2 : IntervalIntegrable (profileIntegrand t) volume (t ^ (-1 / 3 : ℝ)) 1 :=
    intervalIntegrable_profileIntegrand_zero_one
      (Real.rpow_pos_of_pos ht0 _).le hB1 le_rfl ht0
  have h3 : IntervalIntegrable (profileIntegrand t) volume 1 R :=
    intervalIntegrable_profileIntegrand_tail_aux le_rfl hR
  have h01 : IntervalIntegrable (profileIntegrand t) volume 0 (t ^ (-1 / 3 : ℝ)) :=
    intervalIntegrable_profileIntegrand_zero_one le_rfl
      (hA.le.trans hAB) hB1 ht0
  have h012 : IntervalIntegrable (profileIntegrand t) volume 0 1 :=
    intervalIntegrable_profileIntegrand_zero_one le_rfl zero_le_one le_rfl ht0
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h0 h1
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h01 h2
  have hs3 := intervalIntegral.integral_add_adjacent_intervals h012 h3
  rw [← hs3, ← hs2, ← hs1]
  have hfirst := integral_profileIntegrand_zero ht
  have hsecond := integral_profileIntegrand_sqrt ht
  have hthird := integral_profileIntegrand_neg_five_half ht
  have hfourth := integral_profileIntegrand_tail (t := t) hR
  have hfirst' : 8 / t ≤ 8 := by
    apply (div_le_iff₀ ht0).2
    nlinarith
  calc
    ((∫ u in 0..1 / t, profileIntegrand t u) +
        (∫ u in 1 / t..t ^ (-1 / 3 : ℝ), profileIntegrand t u)) +
        (∫ u in t ^ (-1 / 3 : ℝ)..1, profileIntegrand t u) +
        (∫ u in 1..R, profileIntegrand t u) ≤
      ((8 / t + 16) + 32 / 3) + 16 := by
        exact add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ ≤ 152 / 3 := by nlinarith

end LargestTypicalDegrees.PoissonMean
