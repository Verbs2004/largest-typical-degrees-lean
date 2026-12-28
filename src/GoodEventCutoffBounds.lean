/-
Coarse but explicit cutoff and exponent arithmetic for the good event.

The estimates are intentionally non-optimized.  They are sufficient for the
rank lower-tail hypothesis, the Bernstein union bound, and the near-edge
exterior exponent at the paper cutoff.
-/
import PlancherelRankLowerTail
import BesselContour

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding

lemma log_le_three_mul_cuberoot {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 3 * t ^ (1 / 3 : ℝ) := by
  have ha : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have h := Real.log_le_sub_one_of_pos ha
  rw [Real.log_rpow ht] at h
  have hlog : Real.log t ≤ 3 * (t ^ (1 / 3 : ℝ) - 1) := by
    norm_num at h ⊢
    linarith
  linarith

lemma goodEventWidth_le_nine_mul {t : ℝ} (ht : 3 ≤ t) :
    goodEventWidth t ≤ 9 * t := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 ≤ t ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog := log_le_three_mul_cuberoot ht0
  have hsq : (Real.log t) ^ 2 ≤ (3 * t ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hc : (t ^ (1 / 3 : ℝ)) ^ 3 = t := cube_root_rpow_cube ht0
  unfold goodEventWidth
  calc
    t ^ (1 / 3 : ℝ) * (Real.log t) ^ 2 ≤
        t ^ (1 / 3 : ℝ) * (3 * t ^ (1 / 3 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq ha0
    _ = 9 * (t ^ (1 / 3 : ℝ)) ^ 3 := by ring
    _ = 9 * t := by rw [hc]

lemma goodEventRadius_le_twelve_mul {t : ℝ} (ht : 3 ≤ t) :
    (goodEventRadius t : ℝ) ≤ 12 * t := by
  have ht0 : 0 < t := by linarith
  have hw0 := goodEventWidth_nonneg ht0
  have hN := Nat.ceil_lt_add_one (show 0 ≤ 2 * t + goodEventWidth t by positivity)
  have hw := goodEventWidth_le_nine_mul ht
  have ht1 : 1 ≤ t := by linarith
  dsimp [goodEventRadius] at hN ⊢
  linarith

lemma goodEventRadius_le_sq_div_four {t : ℝ} (ht : 48 ≤ t) :
    (goodEventRadius t : ℝ) ≤ t ^ 2 / 4 := by
  have hN := goodEventRadius_le_twelve_mul (by linarith)
  nlinarith

lemma goodEventIntervalLength_add_one_le_sq {t : ℝ} (ht : 27 ≤ t) :
    (((2 * goodEventRadius t + 1 : ℕ) + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
  have hN := goodEventRadius_le_twelve_mul (by linarith)
  push_cast
  nlinarith

lemma log_goodEventIntervalLength_add_one_le {t : ℝ} (ht : 27 ≤ t) :
    Real.log (((2 * goodEventRadius t + 1 : ℕ) : ℝ) + 1) ≤
      4 * Real.log t := by
  have hL := goodEventIntervalLength_add_one_le_sq ht
  have hpos : (0 : ℝ) < (((2 * goodEventRadius t + 1 : ℕ) + 1 : ℕ) : ℝ) := by
    positivity
  have hlog := Real.log_le_log hpos hL
  rw [Real.log_pow] at hlog
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  push_cast at hlog ⊢
  nlinarith

/-- The minimum of the linear and near-edge exponential scales in the Bessel
contour estimate. -/
noncomputable def besselEdgeExponent (t d : ℝ) : ℝ :=
  min d (d * Real.sqrt (d / t))

lemma besselEdgeExponent_nonneg {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    0 ≤ besselEdgeExponent t d := by
  unfold besselEdgeExponent
  exact le_min hd (mul_nonneg hd (Real.sqrt_nonneg _))

lemma besselEdgeExponent_le_left (t d : ℝ) :
    besselEdgeExponent t d ≤ d := min_le_left _ _

lemma besselEdgeExponent_le_right (t d : ℝ) :
    besselEdgeExponent t d ≤ d * Real.sqrt (d / t) := min_le_right _ _

lemma besselEdgeExponent_mono {t d₁ d₂ : ℝ} (ht : 0 < t)
    (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    besselEdgeExponent t d₁ ≤ besselEdgeExponent t d₂ := by
  have hd₂ : 0 ≤ d₂ := hd₁.trans hd
  have hdiv : d₁ / t ≤ d₂ / t := div_le_div_of_nonneg_right hd ht.le
  have hsqrt : Real.sqrt (d₁ / t) ≤ Real.sqrt (d₂ / t) :=
    Real.sqrt_le_sqrt hdiv
  apply min_le_min hd
  exact mul_le_mul hd hsqrt (Real.sqrt_nonneg _) hd₂

lemma goodEventRadius_sub_two_mul_ge_width {t : ℝ} (ht : 0 < t) :
    goodEventWidth t ≤ (goodEventRadius t : ℝ) - 2 * t := by
  have hN := Nat.le_ceil (2 * t + goodEventWidth t)
  change 2 * t + goodEventWidth t ≤ (goodEventRadius t : ℝ) at hN
  linarith

/-- At the paper cutoff, the contour exponent is at least one third of the
cube of the logarithm. -/
lemma log_cube_div_three_le_besselEdgeExponent_at_cutoff {t : ℝ} (ht : 27 ≤ t)
    {d : ℝ} (hd : (goodEventRadius t : ℝ) - 2 * t ≤ d) :
    (Real.log t) ^ 3 / 3 ≤ besselEdgeExponent t d := by
  have ht0 : 0 < t := by linarith
  have hw : goodEventWidth t ≤ d :=
    (goodEventRadius_sub_two_mul_ge_width ht0).trans hd
  have hd0 : 0 ≤ d := (goodEventWidth_nonneg ht0).trans hw
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog3 : 0 ≤ (Real.log t) ^ 3 := by positivity
  have hlog := log_le_three_mul_cuberoot ht0
  have hcube : (Real.log t) ^ 3 ≤ 3 * goodEventWidth t := by
    have hlogsq : (Real.log t) ^ 2 ≤ 3 * t ^ (1 / 3 : ℝ) * Real.log t := by
      nlinarith [sq_nonneg (Real.log t), Real.rpow_pos_of_pos ht0 (1 / 3 : ℝ)]
    calc
      (Real.log t) ^ 3 = (Real.log t) ^ 2 * Real.log t := by ring
      _ ≤ (3 * t ^ (1 / 3 : ℝ) * Real.log t) * Real.log t :=
        mul_le_mul_of_nonneg_right hlogsq hlog0
      _ = 3 * goodEventWidth t := by
        unfold goodEventWidth
        ring
  have hwidth3 : (Real.log t) ^ 3 / 3 ≤ goodEventWidth t := by
    linarith
  have hleft : (Real.log t) ^ 3 / 3 ≤ d := hwidth3.trans hw
  have hright : (Real.log t) ^ 3 ≤ d * Real.sqrt (d / t) := by
    have hdiv : goodEventWidth t / t ≤ d / t :=
      div_le_div_of_nonneg_right hw ht0.le
    have hsqrt : Real.sqrt (goodEventWidth t / t) ≤ Real.sqrt (d / t) :=
      Real.sqrt_le_sqrt hdiv
    have hmul : goodEventWidth t * Real.sqrt (goodEventWidth t / t) ≤
        d * Real.sqrt (d / t) := by
      apply mul_le_mul hw hsqrt (Real.sqrt_nonneg _) hd0
    have heval : goodEventWidth t * Real.sqrt (goodEventWidth t / t) =
        (Real.log t) ^ 3 := by
      have ha : (t ^ (1 / 3 : ℝ)) ^ 3 = t := cube_root_rpow_cube ht0
      have ha0 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
      have hform : goodEventWidth t / t = (Real.log t / t ^ (1 / 3 : ℝ)) ^ 2 := by
        unfold goodEventWidth
        field_simp
        nlinarith [ha]
      rw [hform, Real.sqrt_sq (by positivity : 0 ≤ Real.log t / t ^ (1 / 3 : ℝ))]
      unfold goodEventWidth
      field_simp
    rw [← heval]
    exact hmul
  have hright' : (Real.log t) ^ 3 / 3 ≤ d * Real.sqrt (d / t) := by
    linarith
  exact le_min hleft hright'

end LargestTypicalDegrees.Concentration
