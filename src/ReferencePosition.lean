import ThresholdPosition
import ArcsineReferenceEnergy
import ArcsineHookEnergy

/-!
# Cumulative position of a bounded integer law

The negative expected positive part has the tail profile as its first
difference.  Finite summation by parts identifies its total vacuum defect
with the accepted weighted profile area and hence with half the second
moment.  Specializing to the arcsine-rounded law gives the paper's exact
reference-area formula.
-/

noncomputable section

open scoped BigOperators Topology
open Finset

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Finite Abel identity on the symmetric support box. -/
theorem sum_supportBox_weighted_sub_eq_sum
    (D x : ℤ → ℝ) (N : ℕ)
    (hleft : D (-(N : ℤ)) = 0) (hright : D ((N : ℤ) + 1) = 0)
    (hstep : ∀ i, D (i + 1) - D i = -x i) :
    (∑ i ∈ supportBox N, ((i : ℝ) + 1 / 2) * x i) =
      ∑ i ∈ supportBox N, D i := by
  let s : ℤ := -(N : ℤ)
  let M : ℕ := 2 * N + 1
  let U : ℕ → ℝ := fun k => D (s + (k : ℤ))
  let b : ℕ → ℝ := fun k => ((s + (k : ℤ) : ℤ) : ℝ) + 1 / 2
  have hU0 : U 0 = 0 := by simpa [U, s] using hleft
  have hUM : U M = 0 := by
    have hidx : s + (M : ℤ) = (N : ℤ) + 1 := by
      dsimp [s, M]
      push_cast
      ring
    dsimp [U]
    rw [hidx]
    exact hright
  have H := sum_range_mul_sub_apply_eq b U M hU0 hUM
  have hUstep (i : ℕ) : U (i + 1) - U i = -x (s + (i : ℤ)) := by
    dsimp [U]
    convert hstep (s + (i : ℤ)) using 1 <;> push_cast <;> ring
  have hbstep (i : ℕ) : b (i + 1) - b i = 1 := by
    dsimp [b]
    push_cast
    ring
  simp_rw [hUstep, hbstep] at H
  simp only [mul_neg, Finset.sum_neg_distrib, one_mul] at H
  have H' : (∑ i ∈ Finset.range M, b i * x (s + (i : ℤ))) =
      ∑ i ∈ Finset.range (M - 1), U (i + 1) := by linarith
  have hbox : supportBox N = Finset.Ico s (s + (M : ℤ)) := by
    ext j
    simp only [supportBox, Finset.mem_Icc, Finset.mem_Ico]
    dsimp [s, M]
    push_cast
    omega
  rw [hbox, sum_Ico_int_eq_sum_range, sum_Ico_int_eq_sum_range]
  change (∑ i ∈ Finset.range M, b i * x (s + (i : ℤ))) =
    ∑ i ∈ Finset.range M, U i
  conv_rhs => rw [show M = 2 * N + 1 from rfl, Finset.sum_range_succ']
  have HM : M - 1 = 2 * N := by dsimp [M]
  rw [HM] at H'
  simpa [U, hU0] using H'

/-- The paper's cumulative position for a bounded integer law. -/
noncomputable def boundedLawPosition (L : BoundedLaw) (j : ℤ) : ℝ :=
  -RandomizedRounding.expect L (fun z => max ((z : ℝ) - (j : ℝ)) 0)

/-- Its first difference is exactly the tail profile. -/
theorem boundedLawPosition_firstDiff (L : BoundedLaw) (j : ℤ) :
    boundedLawPosition L (j + 1) - boundedLawPosition L j = profile L j := by
  calc
    _ = RandomizedRounding.expect L (fun z =>
        max ((z : ℝ) - (j : ℝ)) 0 - max ((z : ℝ) - ((j + 1 : ℤ) : ℝ)) 0) := by
      rw [RandomizedRounding.expect_sub]
      simp only [boundedLawPosition]
      push_cast
      ring
    _ = profile L j := (profile_eq_expect_posPart_firstDiff L j).symm

/-- To the right of the support, the cumulative position is the vacuum. -/
theorem boundedLawPosition_eq_vacuum_of_ge (L : BoundedLaw) {j : ℤ}
    (hj : (L.radius : ℤ) ≤ j) : boundedLawPosition L j = vacuumPosition j := by
  have he : RandomizedRounding.expect L (fun z => max ((z : ℝ) - (j : ℝ)) 0) = 0 := by
    unfold RandomizedRounding.expect
    apply Finset.sum_eq_zero
    intro z hz
    rw [mem_lawBox] at hz
    have hzR : (z : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show z ≤ j by omega)
    dsimp only
    rw [max_eq_right (by linarith), mul_zero]
  rw [boundedLawPosition, he]
  have hj0 : 0 ≤ j := by omega
  simp [vacuumPosition, vacuumPositionInt, min_eq_right hj0]

/-- To the left of the support, symmetry makes the cumulative position agree
with the vacuum (including the boundary site). -/
theorem boundedLawPosition_eq_vacuum_of_le_neg (L : BoundedLaw)
    (hsym : Symmetric L) {j : ℤ} (hj : j ≤ -(L.radius : ℤ)) :
    boundedLawPosition L j = vacuumPosition j := by
  have he : RandomizedRounding.expect L (fun z => max ((z : ℝ) - (j : ℝ)) 0) =
      RandomizedRounding.expect L (fun z => (z : ℝ) - (j : ℝ)) := by
    unfold RandomizedRounding.expect
    apply Finset.sum_congr rfl
    intro z hz
    rw [mem_lawBox] at hz
    have hzR : (j : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show j ≤ z by omega)
    dsimp only
    rw [max_eq_left (by linarith)]
  rw [boundedLawPosition, he, RandomizedRounding.expect_sub, RandomizedRounding.expect_const,
    RandomizedRounding.expect_id_eq_zero L hsym]
  have hj0 : j ≤ 0 := by omega
  simp [vacuumPosition, vacuumPositionInt, min_eq_left hj0]

/-- The position defect has minus the profile perturbation as its first
difference. -/
theorem boundedLawPositionDefect_step (L : BoundedLaw) (j : ℤ) :
    positionDefect (boundedLawPosition L) (j + 1) -
      positionDefect (boundedLawPosition L) j =
        -(profile L j - vacuumProfile j) := by
  have hp := boundedLawPosition_firstDiff L j
  have hv : vacuumPosition (j + 1) - vacuumPosition j = vacuumProfile j := by
    by_cases hj : j < 0
    · have hj1 : j + 1 ≤ 0 ∨ 0 < j + 1 := by omega
      rcases hj1 with hj1 | hj1
      · simp [vacuumPosition, vacuumPositionInt, vacuumProfile, hj,
          min_eq_left (show j ≤ 0 by omega), min_eq_left hj1]
      · have hjval : j = -1 := by omega
        subst j
        simp [vacuumPosition, vacuumPositionInt, vacuumProfile]
    · have hj0 : 0 ≤ j := by omega
      simp [vacuumPosition, vacuumPositionInt, vacuumProfile, hj,
        min_eq_right hj0, min_eq_right (show 0 ≤ j + 1 by omega)]
  simp only [positionDefect]
  calc
    _ = (vacuumPosition (j + 1) - vacuumPosition j) -
        (boundedLawPosition L (j + 1) - boundedLawPosition L j) := by ring
    _ = vacuumProfile j - profile L j := by rw [hv, hp]
    _ = _ := by ring

/-- Exact area of the cumulative position on its support box. -/
theorem sum_boundedLawPositionDefect (L : BoundedLaw) (hsym : Symmetric L) :
    (∑ j ∈ lawBox L.radius, positionDefect (boundedLawPosition L) j) =
      expect L (fun z => (z : ℝ) ^ 2 / 2) := by
  have hleft : positionDefect (boundedLawPosition L) (-(L.radius : ℤ)) = 0 := by
    rw [positionDefect, boundedLawPosition_eq_vacuum_of_le_neg L hsym le_rfl]
    ring
  have hright : positionDefect (boundedLawPosition L) ((L.radius : ℤ) + 1) = 0 := by
    rw [positionDefect, boundedLawPosition_eq_vacuum_of_ge L (by omega)]
    ring
  have H := sum_supportBox_weighted_sub_eq_sum
    (positionDefect (boundedLawPosition L))
    (fun i => profile L i - vacuumProfile i) L.radius hleft hright
    (boundedLawPositionDefect_step L)
  calc
    _ = ∑ i ∈ supportBox L.radius,
        ((i : ℝ) + 1 / 2) * (profile L i - vacuumProfile i) := H.symm
    _ = ∑ i ∈ lawBox L.radius,
        ((i : ℝ) + 1 / 2) * (profile L i - RandomizedRounding.vacuum i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [RandomizedRounding.vacuum_eq_vacuumProfile]
    _ = _ := sum_profile_area L

/-- Exact arcsine reference area, including the randomized-rounding variance. -/
theorem sum_arcsinePositionDefect (t : ℝ) :
    (∑ j ∈ lawBox (arcsineRoundedLaw t).radius,
      positionDefect (boundedLawPosition (arcsineRoundedLaw t)) j) =
        t ^ 2 + (1 / 2 : ℝ) * arcsineRoundingVariance t := by
  rw [sum_boundedLawPositionDefect _ (symmetric_arcsineRoundedLaw t),
    expect_arcsineRoundedLaw_sq_div_two]

/-- At the paper's scale `t = sqrt n`, the reference area lies in
`[n,n+1/8]`, as required by the exact threshold-area construction. -/
theorem arcsinePositionDefect_bounds_sqrt (n : ℕ) :
    let t := Real.sqrt (n : ℝ)
    let C := lawBox (arcsineRoundedLaw t).radius
    (n : ℝ) ≤ ∑ j ∈ C,
        positionDefect (boundedLawPosition (arcsineRoundedLaw t)) j ∧
      (∑ j ∈ C, positionDefect (boundedLawPosition (arcsineRoundedLaw t)) j) ≤
        (n : ℝ) + 1 / 8 := by
  dsimp only
  rw [sum_arcsinePositionDefect, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h0 := arcsineRoundingVariance_nonneg (Real.sqrt (n : ℝ))
  have h1 := arcsineRoundingVariance_le_quarter (Real.sqrt (n : ℝ))
  constructor <;> linarith

/-- The first difference of the arcsine cumulative position is the accepted
smoothed arcsine profile. -/
theorem boundedLawPosition_arcsine_firstDiff {t : ℝ} (ht : 0 < t) (j : ℤ) :
    boundedLawPosition (arcsineRoundedLaw t) (j + 1) -
      boundedLawPosition (arcsineRoundedLaw t) j = smoothedArcsine t j := by
  rw [boundedLawPosition_firstDiff, profile_arcsineRoundedLaw ht]

end LargestTypicalDegrees
