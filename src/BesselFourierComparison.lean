/-
Parameter and characteristic-function comparisons for the Poissonized mean.

This file uses, but does not reprove, the accepted fixed-order Bessel bounds.
The new arguments are the paper-specific sine/cubic and `min` estimates.
-/
import BesselBelowEdge

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees.PoissonMean

/-- The Bessel argument in the Poissonized characteristic function. -/
noncomputable def poissonArgument (t u : ℝ) : ℝ := 4 * t * Real.sin (u / 2)

lemma poissonArgument_nonneg {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (huπ : u ≤ Real.pi) : 0 ≤ poissonArgument t u := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ u / 2)
    (by linarith : u / 2 ≤ Real.pi)
  exact mul_nonneg (by positivity) hs

lemma poissonArgument_le_two_mul {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    poissonArgument t u ≤ 2 * t * u := by
  have hs := Real.sin_le (show 0 ≤ u / 2 by positivity)
  dsimp [poissonArgument]
  nlinarith

lemma two_mul_sub_poissonArgument_nonneg {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    0 ≤ 2 * t * u - poissonArgument t u :=
  sub_nonneg.mpr (poissonArgument_le_two_mul ht hu)

lemma two_mul_sub_poissonArgument_le_cubic {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    2 * t * u - poissonArgument t u ≤ t * u ^ 3 / 12 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ u / 2 by positivity)
  dsimp [poissonArgument]
  nlinarith

lemma mul_le_poissonArgument {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) : t * u ≤ poissonArgument t u := by
  have hs := Real.mul_le_sin (show 0 ≤ u / 2 by positivity)
    (show u / 2 ≤ Real.pi / 2 by linarith [Real.pi_gt_three])
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * t by positivity)
  have hp := Real.pi_le_four
  dsimp [poissonArgument]
  calc
    t * u = 4 * t * (u / 4) := by ring
    _ ≤ 4 * t * (2 / Real.pi * (u / 2)) := by
      gcongr
      rw [show 2 / Real.pi * (u / 2) = u / Real.pi by field_simp [Real.pi_ne_zero]]
      exact div_le_div_of_nonneg_left hu Real.pi_pos hp
    _ ≤ 4 * t * Real.sin (u / 2) := hmul

/-- The unsquared Poissonized characteristic-function comparison, with an
explicit constant. -/
theorem norm_besselJ_zero_sub_poissonArgument_le {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu1 : u ≤ 1) :
    ‖besselJ 0 (poissonArgument t u) - besselJ 0 (2 * t * u)‖ ≤
      16 * min (t * u ^ 3) 1 / Real.sqrt (1 + t * u) := by
  let a := poissonArgument t u
  let b := 2 * t * u
  have ha0 : 0 ≤ a := poissonArgument_nonneg ht hu.le (by linarith [Real.pi_gt_three])
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ≤ b := poissonArgument_le_two_mul ht hu.le
  have htu : t * u ≤ a := mul_le_poissonArgument ht hu.le hu1
  have hdiff : b - a ≤ t * u ^ 3 / 12 := two_mul_sub_poissonArgument_le_cubic ht hu.le
  have hsqrt : Real.sqrt (1 + t * u) ≤ Real.sqrt (1 + a) :=
    Real.sqrt_le_sqrt (by linarith)
  have hMVT := LargestTypicalDegrees.norm_besselJ_zero_sub_le ha0 hab
  have hcubic : ‖besselJ 0 a - besselJ 0 b‖ ≤
      (5 / 6 : ℝ) * (t * u ^ 3) / Real.sqrt (1 + t * u) := by
    rw [norm_sub_rev]
    calc
      ‖besselJ 0 b - besselJ 0 a‖ ≤
          (10 / Real.sqrt (1 + a)) * (b - a) := hMVT
      _ ≤ (10 / Real.sqrt (1 + t * u)) * (t * u ^ 3 / 12) := by
        have hden : 0 < Real.sqrt (1 + t * u) := by positivity
        have hnum := mul_le_mul_of_nonneg_left hdiff
          (show 0 ≤ 10 / Real.sqrt (1 + a) by positivity)
        have hinv : 10 / Real.sqrt (1 + a) ≤ 10 / Real.sqrt (1 + t * u) := by
          exact div_le_div_of_nonneg_left (by norm_num) hden hsqrt
        calc
          (10 / Real.sqrt (1 + a)) * (b - a) ≤
              (10 / Real.sqrt (1 + a)) * (t * u ^ 3 / 12) := hnum
          _ ≤ (10 / Real.sqrt (1 + t * u)) * (t * u ^ 3 / 12) := by
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (5 / 6 : ℝ) * (t * u ^ 3) / Real.sqrt (1 + t * u) := by ring
  by_cases hsmall : t * u ^ 3 ≤ 1
  · rw [min_eq_left hsmall]
    apply hcubic.trans
    gcongr
    norm_num
  · have hlarge : 1 ≤ t * u ^ 3 := le_of_not_ge hsmall
    rw [min_eq_right hlarge]
    have hJa := LargestTypicalDegrees.norm_besselJ_zero_le_eight_div_sqrt_one_add ha0
    have hJb := LargestTypicalDegrees.norm_besselJ_zero_le_eight_div_sqrt_one_add hb0
    have hdena : 8 / Real.sqrt (1 + a) ≤ 8 / Real.sqrt (1 + t * u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
    have hsqrtb : Real.sqrt (1 + t * u) ≤ Real.sqrt (1 + b) := by
      apply Real.sqrt_le_sqrt
      dsimp [b]
      nlinarith
    have hdenb : 8 / Real.sqrt (1 + b) ≤ 8 / Real.sqrt (1 + t * u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtb
    calc
      ‖besselJ 0 a - besselJ 0 b‖ ≤ ‖besselJ 0 a‖ + ‖besselJ 0 b‖ := norm_sub_le _ _
      _ ≤ 8 / Real.sqrt (1 + t * u) + 8 / Real.sqrt (1 + t * u) := by
        exact add_le_add (hJa.trans hdena) (hJb.trans hdenb)
      _ = 16 * 1 / Real.sqrt (1 + t * u) := by ring

/-- Squared characteristic-function comparison, again with the exact
`min (t*u^3) 1` truncation used in the mean estimate. -/
theorem norm_besselJ_zero_sq_sub_poissonArgument_le {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu1 : u ≤ 1) :
    ‖besselJ 0 (poissonArgument t u) ^ 2 - besselJ 0 (2 * t * u) ^ 2‖ ≤
      256 * min (t * u ^ 3) 1 / (1 + t * u) := by
  let a := poissonArgument t u
  let b := 2 * t * u
  have ha0 : 0 ≤ a := poissonArgument_nonneg ht hu.le (by linarith [Real.pi_gt_three])
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have htu : t * u ≤ a := mul_le_poissonArgument ht hu.le hu1
  have htb : t * u ≤ b := by dsimp [b]; nlinarith
  have hden : 0 < Real.sqrt (1 + t * u) := by positivity
  have hsqrta : Real.sqrt (1 + t * u) ≤ Real.sqrt (1 + a) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrtb : Real.sqrt (1 + t * u) ≤ Real.sqrt (1 + b) :=
    Real.sqrt_le_sqrt (by linarith)
  have hJa : ‖besselJ 0 a‖ ≤ 8 / Real.sqrt (1 + t * u) := by
    apply (LargestTypicalDegrees.norm_besselJ_zero_le_eight_div_sqrt_one_add ha0).trans
    exact div_le_div_of_nonneg_left (by norm_num) hden hsqrta
  have hJb : ‖besselJ 0 b‖ ≤ 8 / Real.sqrt (1 + t * u) := by
    apply (LargestTypicalDegrees.norm_besselJ_zero_le_eight_div_sqrt_one_add hb0).trans
    exact div_le_div_of_nonneg_left (by norm_num) hden hsqrtb
  have hsum : ‖besselJ 0 a + besselJ 0 b‖ ≤ 16 / Real.sqrt (1 + t * u) := by
    calc
      ‖besselJ 0 a + besselJ 0 b‖ ≤ ‖besselJ 0 a‖ + ‖besselJ 0 b‖ := norm_add_le _ _
      _ ≤ 8 / Real.sqrt (1 + t * u) + 8 / Real.sqrt (1 + t * u) := add_le_add hJa hJb
      _ = 16 / Real.sqrt (1 + t * u) := by ring
  have hdiff := norm_besselJ_zero_sub_poissonArgument_le ht hu hu1
  change ‖besselJ 0 a ^ 2 - besselJ 0 b ^ 2‖ ≤ _ at *
  rw [show besselJ 0 a ^ 2 - besselJ 0 b ^ 2 =
    (besselJ 0 a - besselJ 0 b) * (besselJ 0 a + besselJ 0 b) by ring, norm_mul]
  by_cases hsmall : t * u ^ 3 ≤ 1
  · rw [min_eq_left hsmall] at hdiff ⊢
    calc
      ‖besselJ 0 a - besselJ 0 b‖ * ‖besselJ 0 a + besselJ 0 b‖ ≤
          (16 * (t * u ^ 3) / Real.sqrt (1 + t * u)) *
            (16 / Real.sqrt (1 + t * u)) := by
        exact mul_le_mul hdiff hsum (norm_nonneg _) (by positivity)
      _ = 256 * (t * u ^ 3) / (Real.sqrt (1 + t * u) ^ 2) := by
        field_simp [hden.ne']
        ring
      _ = 256 * (t * u ^ 3) / (1 + t * u) := by
        rw [Real.sq_sqrt (show 0 ≤ 1 + t * u by positivity)]
  · have hlarge : 1 ≤ t * u ^ 3 := le_of_not_ge hsmall
    rw [min_eq_right hlarge]
    have hJaSq : ‖besselJ 0 a‖ ^ 2 ≤ 64 / (1 + t * u) := by
      calc
        ‖besselJ 0 a‖ ^ 2 ≤ (8 / Real.sqrt (1 + t * u)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hJa
        _ = 64 / (1 + t * u) := by
          rw [div_pow, Real.sq_sqrt (show 0 ≤ 1 + t * u by positivity)]
          norm_num
    have hJbSq : ‖besselJ 0 b‖ ^ 2 ≤ 64 / (1 + t * u) := by
      calc
        ‖besselJ 0 b‖ ^ 2 ≤ (8 / Real.sqrt (1 + t * u)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hJb
        _ = 64 / (1 + t * u) := by
          rw [div_pow, Real.sq_sqrt (show 0 ≤ 1 + t * u by positivity)]
          norm_num
    calc
      ‖besselJ 0 a - besselJ 0 b‖ * ‖besselJ 0 a + besselJ 0 b‖ =
          ‖(besselJ 0 a - besselJ 0 b) * (besselJ 0 a + besselJ 0 b)‖ :=
        (norm_mul _ _).symm
      _ = ‖besselJ 0 a ^ 2 - besselJ 0 b ^ 2‖ := by congr 1; ring
      _ ≤ ‖besselJ 0 a ^ 2‖ + ‖besselJ 0 b ^ 2‖ := norm_sub_le _ _
      _ = ‖besselJ 0 a‖ ^ 2 + ‖besselJ 0 b‖ ^ 2 := by rw [norm_pow, norm_pow]
      _ ≤ 64 / (1 + t * u) + 64 / (1 + t * u) := add_le_add hJaSq hJbSq
      _ = 128 / (1 + t * u) := by ring
      _ ≤ 256 * 1 / (1 + t * u) := by
        have hp : 0 < 1 + t * u := by positivity
        exact div_le_div_of_nonneg_right (by norm_num) hp.le

end LargestTypicalDegrees.PoissonMean
