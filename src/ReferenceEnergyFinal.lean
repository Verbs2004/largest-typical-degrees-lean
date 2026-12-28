import MomentComparison

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- The area term is one quarter of the independent difference's second moment. -/
theorem expect_sq_div_two_eq (L : BoundedLaw) (hsym : Symmetric L) :
    expect L (fun z => (z : ℝ) ^ 2 / 2) = diffSecondMoment L / 4 := by
  have hfun : (fun z : ℤ => (z : ℝ) ^ 2 / 2) =
      (fun z : ℤ => (1 / 2 : ℝ) * (z : ℝ) ^ 2) := by
    funext z
    ring
  rw [hfun, expect_const_mul_left, diffSecondMoment_eq L hsym]
  ring

/-- Exact scalar error decomposition of the arcsine reference energy. -/
theorem arcsineEnergy_sub_main (t : ℝ) :
    profileEnergy (lawBox (arcsineRoundingRadius t)) t (profile (arcsineRoundedLaw t)) -
        8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) =
      -(Real.log t) / 2 * (diffSecondMoment (arcsineRoundedLaw t) - 4 * t ^ 2) +
        (roundedPsiMoment (arcsineRoundedLaw t) - (2 * t ^ 2 * Real.log t - t ^ 2)) +
        Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - 16 * t / Real.pi ^ 2) +
        referenceMomentError (arcsineRoundedLaw t) := by
  change profileEnergy (lawBox (arcsineRoundedLaw t).radius) t
    (profile (arcsineRoundedLaw t)) - _ = _
  rw [profileEnergy_tail_eq_standard_moments _ (symmetric_arcsineRoundedLaw t),
    expect_sq_div_two_eq _ (symmetric_arcsineRoundedLaw t), ← roundedPsiMoment_eq]
  field_simp [Real.pi_ne_zero]
  ring

/-- The continuous logarithmic second-order moment after cancellation. -/
theorem continuousPsiMoment_main {t : ℝ} (ht : 0 < t) :
    continuousPsiMoment t = 2 * t ^ 2 * Real.log t - t ^ 2 := by
  rw [continuousPsiMoment_eq, continuousDiffLogSecondMoment_eq ht,
    continuousDiffSecondMoment_eq_law]
  ring

/-- The logarithm in the conditional rounding estimate is at most
`3 * log (2*t)` for `t ≥ 1`. -/
theorem log_rounding_comparison_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (2 * |2 * t| + 4) ≤ 3 * Real.log (2 * t) := by
  have ht0 : 0 ≤ 2 * t := by linarith
  rw [abs_of_nonneg ht0]
  have hfactor : 0 ≤ (t - 1) * (2 * t ^ 2 + 2 * t + 1) := by
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg t]
  have hpow : 4 * t + 4 ≤ (2 * t) ^ 3 := by nlinarith
  have hlog := Real.log_le_log (by linarith : 0 < 4 * t + 4) hpow
  rw [Real.log_pow] at hlog
  norm_num at hlog
  convert hlog using 1
  ring

/-- The Euler--Maclaurin radius logarithm is at most `4 * log (2*t)`. -/
theorem log_arcsine_radius_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (2 * (arcsineRoundingRadius t : ℝ) + 2) ≤ 4 * Real.log (2 * t) := by
  have ht0 : 0 ≤ 2 * t := by linarith
  have hceil := Nat.ceil_lt_add_one ht0
  have ht3 : 1 ≤ t ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 3
    norm_num at h
    exact h
  have ht4 : t ≤ t ^ 4 := by
    have h := mul_le_mul_of_nonneg_left ht3 (by linarith : 0 ≤ t)
    nlinarith
  have hbig : 4 * t + 6 ≤ (2 * t) ^ 4 := by nlinarith
  have hcast : 2 * (arcsineRoundingRadius t : ℝ) + 2 =
      2 * ((⌈2 * t⌉₊ : ℝ) + 1) + 2 := by
    unfold arcsineRoundingRadius roundingBoxRadius
    rw [abs_of_nonneg ht0]
    push_cast
    ring
  rw [hcast]
  have hle : 2 * ((⌈2 * t⌉₊ : ℝ) + 1) + 2 ≤ (2 * t) ^ 4 := by
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 * ((⌈2 * t⌉₊ : ℝ) + 1) + 2) hle
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

theorem abs_log_two_pi_le_eight : |Real.log (2 * Real.pi)| ≤ 8 := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have hnonneg : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by
    nlinarith [Real.pi_gt_three])
  rw [abs_of_nonneg hnonneg]
  have hle := Real.log_le_sub_one_of_pos hpos
  nlinarith [Real.pi_le_four]

/-- Explicit finite form of the scalar `Y(rho)` asymptotic. -/
theorem abs_arcsine_referenceEnergy_sub_main_le {t : ℝ} (ht : 1 ≤ t) :
    |profileEnergy (lawBox (arcsineRoundingRadius t)) t (smoothedArcsine t) -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ 209 + 9 * Real.log (2 * t) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hprofile : profile (arcsineRoundedLaw t) = smoothedArcsine t := by
    funext i
    exact profile_arcsineRoundedLaw htpos i
  rw [← hprofile, arcsineEnergy_sub_main]
  let L := arcsineRoundedLaw t
  let e2 := diffSecondMoment L - 4 * t ^ 2
  let ePsi := roundedPsiMoment L - (2 * t ^ 2 * Real.log t - t ^ 2)
  let eAbs := diffAbsMoment L - 16 * t / Real.pi ^ 2
  let err := referenceMomentError L
  have h2 : |e2| ≤ 4 := by
    have h := abs_diffSecondMoment_arcsine_sub_le t
    rw [continuousDiffSecondMoment_eq_law] at h
    exact h
  have hPsi : |ePsi| ≤ 200 + 2 * Real.log (2 * |2 * t| + 4) := by
    have h := abs_arcsinePsi_sub_le t
    rw [continuousPsiMoment_main htpos] at h
    exact h
  have hAbs : |eAbs| ≤ 2 := by
    have h := abs_diffAbsMoment_arcsine_sub_le t
    rw [continuousDiffAbsMoment_eq htpos.le] at h
    exact h
  have hErr : |err| ≤ (5 + Real.log (2 * (L.radius : ℝ) + 2)) / 12 :=
    abs_referenceMomentError_le L
  have hlogM := log_rounding_comparison_le ht
  have hlogR := log_arcsine_radius_le ht
  have hlogPi := abs_log_two_pi_le_eight
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hnorm2 : |-(Real.log t) / 2 * e2| = (Real.log t) / 2 * |e2| := by
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hlogt]
    norm_num
  have hnormAbs : |Real.log (2 * Real.pi) / 2 * eAbs| =
      |Real.log (2 * Real.pi)| / 2 * |eAbs| := by
    rw [abs_mul, abs_div]
    norm_num
  have hA : |-(Real.log t) / 2 * e2| ≤ 2 * Real.log t := by
    rw [hnorm2]
    have h := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.log t / 2)
    nlinarith
  have hB : |ePsi| ≤ 200 + 6 * Real.log (2 * t) := by
    exact hPsi.trans (by linarith)
  have hC : |Real.log (2 * Real.pi) / 2 * eAbs| ≤ 8 := by
    rw [hnormAbs]
    calc
      _ ≤ |Real.log (2 * Real.pi)| / 2 * 2 :=
        mul_le_mul_of_nonneg_left hAbs (by positivity)
      _ = |Real.log (2 * Real.pi)| := by ring
      _ ≤ 8 := hlogPi
  have hE : |err| ≤ (5 + 4 * Real.log (2 * t)) / 12 := by
    exact hErr.trans (by
      have hR : L.radius = arcsineRoundingRadius t := rfl
      rw [hR]
      gcongr)
  have htriangle :
      |-(Real.log t) / 2 * e2 + ePsi + Real.log (2 * Real.pi) / 2 * eAbs + err| ≤
        (2 * Real.log t) + (200 + 6 * Real.log (2 * t)) + 8 +
          (5 + 4 * Real.log (2 * t)) / 12 := by
    calc
      _ ≤ |-(Real.log t) / 2 * e2 + ePsi + Real.log (2 * Real.pi) / 2 * eAbs| +
          |err| := abs_add_le _ _
      _ ≤ (|-(Real.log t) / 2 * e2| + |ePsi| +
          |Real.log (2 * Real.pi) / 2 * eAbs|) + |err| := by
        exact add_le_add (abs_add_three _ _ _) le_rfl
      _ ≤ _ := by
        exact add_le_add (add_le_add (add_le_add hA hB) hC) hE
  have hlogle : Real.log t ≤ Real.log (2 * t) :=
    Real.log_le_log htpos (by linarith)
  have hlog2t : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  change |-(Real.log t) / 2 * e2 + ePsi + Real.log (2 * Real.pi) / 2 * eAbs + err| ≤ _
  exact htriangle.trans (by nlinarith)

end LargestTypicalDegrees.RandomizedRounding
