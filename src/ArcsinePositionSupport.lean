import ArcsineStrictProfile

/-!
# Sharp support of the arcsine cumulative position

The bounded-law radius has one unit of padding.  The actual arcsine mass is
zero outside `[-ceil(2t),ceil(2t)]`; this gives the sharp vacuum statements
needed for zero/full reference windows.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The arcsine-rounding mass is supported in the sharp ceiling box. -/
theorem arcsineRoundMass_eq_zero_of_outside_ceil {t : ℝ} (ht : 0 ≤ t) {z : ℤ}
    (hz : z < -⌈2 * t⌉ ∨ ⌈2 * t⌉ < z) : arcsineRoundMass t z = 0 := by
  have hzero : (fun a => roundMass (2 * t * Real.cos a) z) = fun _ => 0 := by
    funext a
    rw [roundMass_eq_tent, max_eq_right]
    have hxupper : 2 * t * Real.cos a ≤ 2 * t := by
      have H := mul_le_mul_of_nonneg_left (Real.cos_le_one a)
        (show 0 ≤ 2 * t by linarith)
      simpa using H
    have hxlower : -2 * t ≤ 2 * t * Real.cos a := by
      have H := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos a)
        (show 0 ≤ 2 * t by linarith)
      simpa using H
    have hceil : 2 * t ≤ ((⌈2 * t⌉ : ℤ) : ℝ) := Int.le_ceil _
    rcases hz with hz | hz
    · have hz' : z ≤ -⌈2 * t⌉ - 1 := by omega
      have hzR : (z : ℝ) ≤ -((⌈2 * t⌉ : ℤ) : ℝ) - 1 := by exact_mod_cast hz'
      have habs : 1 ≤ |2 * t * Real.cos a - (z : ℝ)| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t * Real.cos a - (z : ℝ))]
        linarith
      linarith
    · have hz' : ⌈2 * t⌉ + 1 ≤ z := by omega
      have hzR : ((⌈2 * t⌉ : ℤ) : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz'
      have habs : 1 ≤ |2 * t * Real.cos a - (z : ℝ)| := by
        rw [abs_of_nonpos (by linarith : 2 * t * Real.cos a - (z : ℝ) ≤ 0)]
        linarith
      linarith
  unfold arcsineRoundMass
  rw [hzero]
  exact angleAverage_const 0

/-- Sharp right vacuum position for the arcsine reference. -/
theorem boundedLawPosition_arcsine_eq_vacuum_of_ceil_le {t : ℝ} (ht : 0 < t)
    {j : ℤ} (hj : ⌈2 * t⌉ ≤ j) :
    boundedLawPosition (arcsineRoundedLaw t) j = vacuumPosition j := by
  have he : RandomizedRounding.expect (arcsineRoundedLaw t)
      (fun z => max ((z : ℝ) - (j : ℝ)) 0) = 0 := by
    unfold RandomizedRounding.expect
    apply Finset.sum_eq_zero
    intro z hz
    dsimp only
    by_cases hzj : z ≤ j
    · have hzR : (z : ℝ) ≤ (j : ℝ) := by exact_mod_cast hzj
      rw [max_eq_right (by linarith), mul_zero]
    · have hm : arcsineRoundMass t z = 0 := by
        apply arcsineRoundMass_eq_zero_of_outside_ceil ht.le
        exact Or.inr (lt_of_le_of_lt hj (lt_of_not_ge hzj))
      rw [arcsineRoundedLaw_mass, hm, zero_mul]
  rw [boundedLawPosition, he]
  have hceil0 : 0 ≤ ⌈2 * t⌉ := Int.ceil_nonneg (by positivity)
  have hj0 : 0 ≤ j := by omega
  simp [vacuumPosition, vacuumPositionInt, min_eq_right hj0]

/-- Sharp left vacuum position for the arcsine reference. -/
theorem boundedLawPosition_arcsine_eq_vacuum_of_le_neg_ceil {t : ℝ} (ht : 0 < t)
    {j : ℤ} (hj : j ≤ -⌈2 * t⌉) :
    boundedLawPosition (arcsineRoundedLaw t) j = vacuumPosition j := by
  have he : RandomizedRounding.expect (arcsineRoundedLaw t)
      (fun z => max ((z : ℝ) - (j : ℝ)) 0) =
      RandomizedRounding.expect (arcsineRoundedLaw t)
        (fun z => (z : ℝ) - (j : ℝ)) := by
    unfold RandomizedRounding.expect
    apply Finset.sum_congr rfl
    intro z hz
    dsimp only
    by_cases hjz : j ≤ z
    · have hzR : (j : ℝ) ≤ (z : ℝ) := by exact_mod_cast hjz
      rw [max_eq_left (by linarith)]
    · have hm : arcsineRoundMass t z = 0 := by
        apply arcsineRoundMass_eq_zero_of_outside_ceil ht.le
        exact Or.inl (lt_of_not_ge hjz |>.trans_le hj)
      rw [arcsineRoundedLaw_mass, hm]
      simp
  rw [boundedLawPosition, he, RandomizedRounding.expect_sub,
    RandomizedRounding.expect_const,
    RandomizedRounding.expect_id_eq_zero _ (symmetric_arcsineRoundedLaw t)]
  have hceil0 : 0 ≤ ⌈2 * t⌉ := Int.ceil_nonneg (by positivity)
  have hj0 : j ≤ 0 := by omega
  simp [vacuumPosition, vacuumPositionInt, min_eq_left hj0]

end LargestTypicalDegrees
