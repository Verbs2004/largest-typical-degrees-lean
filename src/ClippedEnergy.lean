/-
Deterministic estimates for clipped quadratic interval energies.

These are the finite-combinatorial estimates used before applying
Pemantle--Peres concentration to the Poissonized Maya configuration.  The
interval family and nonnegative weights are arbitrary, so no Bessel or
strong-Rayleigh assumption is folded into the statements.
-/
import Concentration

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.GeneralClippedEnergy

open LargestTypicalDegrees.Concentration

/-- Squaring after clipping is `2R`-Lipschitz.  This sharpens the accepted
unit-change estimate to an arbitrary input difference. -/
lemma abs_clip_sq_sub_clip_sq_le {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    |clip R a ^ 2 - clip R b ^ 2| ≤ 2 * R * |a - b| := by
  rw [sq_sub_sq, abs_mul]
  have hsum : |clip R a + clip R b| ≤ 2 * R := by
    calc
      |clip R a + clip R b| ≤ |clip R a| + |clip R b| := abs_add_le _ _
      _ ≤ R + R := add_le_add (abs_clip_le hR) (abs_clip_le hR)
      _ = 2 * R := by ring
  exact mul_le_mul hsum (abs_clip_sub_clip_le R a b) (abs_nonneg _) (by positivity)

/-- Exact change of an interval sum under a single-coordinate update. -/
lemma sum_update_sub_sum {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (x : ι → ℝ) (i : ι) (v : ℝ) :
    (∑ j ∈ I, Function.update x i v j) - ∑ j ∈ I, x j =
      if i ∈ I then v - x i else 0 := by
  classical
  by_cases hi : i ∈ I
  · rw [Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase]
    have hx := Finset.add_sum_erase I x hi
    simp only [hi, if_true]
    linarith
  · have heq : (∑ j ∈ I, Function.update x i v j) = ∑ j ∈ I, x j := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Function.update_of_ne
      intro hji
      subst j
      exact hi hj
    rw [heq]
    simp [hi]

/-- Change of one clipped interval square under a single-coordinate update. -/
lemma abs_clip_sq_interval_update_le {ι : Type*} [DecidableEq ι]
    {R : ℝ} (hR : 0 ≤ R) (I : Finset ι) (x : ι → ℝ) (i : ι) (v : ℝ) :
    |clip R (∑ j ∈ I, Function.update x i v j) ^ 2 -
        clip R (∑ j ∈ I, x j) ^ 2| ≤
      2 * R * |v - x i| * (if i ∈ I then 1 else 0) := by
  by_cases hi : i ∈ I
  · have hs := sum_update_sub_sum I x i v
    rw [if_pos hi] at hs
    have h := abs_clip_sq_sub_clip_sq_le hR
      (∑ j ∈ I, Function.update x i v j) (∑ j ∈ I, x j)
    rw [hs] at h
    simpa [hi] using h
  · have hs := sum_update_sub_sum I x i v
    rw [if_neg hi] at hs
    have heq : (∑ j ∈ I, Function.update x i v j) = ∑ j ∈ I, x j :=
      sub_eq_zero.mp hs
    rw [heq]
    simp [hi]

/-- A finite weighted sum of clipped squared interval discrepancies. -/
noncomputable def clippedIntervalEnergy {ι κ : Type*} [Fintype κ]
    (R : ℝ) (c : κ → ℝ) (I : κ → Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ h : κ, c h * clip R (∑ j ∈ I h, x j) ^ 2

/-- **Hamming sensitivity of clipped interval energy.**  Only intervals
containing the updated coordinate contribute.  The factor is `2R`, a slight
sharpening of the convenient `2R+1` bound used in the paper. -/
theorem abs_clippedIntervalEnergy_update_sub_le
    {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {R : ℝ} (hR : 0 ≤ R) (c : κ → ℝ) (hc : ∀ h, 0 ≤ c h)
    (I : κ → Finset ι) (x : ι → ℝ) (i : ι) (v : ℝ) :
    |clippedIntervalEnergy R c I (Function.update x i v) -
        clippedIntervalEnergy R c I x| ≤
      2 * R * |v - x i| * ∑ h : κ, c h * (if i ∈ I h then 1 else 0) := by
  classical
  unfold clippedIntervalEnergy
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ h : κ, (c h * clip R (∑ j ∈ I h, Function.update x i v j) ^ 2 -
        c h * clip R (∑ j ∈ I h, x j) ^ 2)| ≤
      ∑ h : κ, |c h * clip R (∑ j ∈ I h, Function.update x i v j) ^ 2 -
        c h * clip R (∑ j ∈ I h, x j) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h : κ, c h * |clip R (∑ j ∈ I h, Function.update x i v j) ^ 2 -
        clip R (∑ j ∈ I h, x j) ^ 2| := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [← mul_sub, abs_mul, abs_of_nonneg (hc h)]
    _ ≤ ∑ h : κ, c h *
        (2 * R * |v - x i| * (if i ∈ I h then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro h _hh
      exact mul_le_mul_of_nonneg_left
        (abs_clip_sq_interval_update_le hR (I h) x i v) (hc h)
    _ = 2 * R * |v - x i| * ∑ h : κ, c h * (if i ∈ I h then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      ring

/-- Unit coordinate changes have the particularly simple sensitivity bound
used for Boolean configurations. -/
theorem abs_clippedIntervalEnergy_update_sub_le_of_unit
    {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {R : ℝ} (hR : 0 ≤ R) (c : κ → ℝ) (hc : ∀ h, 0 ≤ c h)
    (I : κ → Finset ι) (x : ι → ℝ) (i : ι) (v : ℝ)
    (hv : |v - x i| ≤ 1) :
    |clippedIntervalEnergy R c I (Function.update x i v) -
        clippedIntervalEnergy R c I x| ≤
      2 * R * ∑ h : κ, c h * (if i ∈ I h then 1 else 0) := by
  have h := abs_clippedIntervalEnergy_update_sub_le hR c hc I x i v
  have hw : 0 ≤ ∑ h : κ, c h * (if i ∈ I h then 1 else 0) := by
    apply Finset.sum_nonneg
    intro h _hh
    exact mul_nonneg (hc h) (by split_ifs <;> norm_num)
  have hfactor : 2 * R * |v - x i| ≤ 2 * R * 1 := by
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right hfactor hw).trans_eq (by ring))

/-- Deterministic global bound used on exceptional events and in mean
transfer estimates. -/
theorem abs_clippedIntervalEnergy_le
    {ι κ : Type*} [Fintype κ]
    {R : ℝ} (hR : 0 ≤ R) (c : κ → ℝ) (I : κ → Finset ι) (x : ι → ℝ) :
    |clippedIntervalEnergy R c I x| ≤
      R ^ 2 * ∑ h : κ, |c h| := by
  classical
  unfold clippedIntervalEnergy
  calc
    |∑ h : κ, c h * clip R (∑ j ∈ I h, x j) ^ 2| ≤
        ∑ h : κ, |c h * clip R (∑ j ∈ I h, x j) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : κ, R ^ 2 * |c h| := by
      apply Finset.sum_le_sum
      intro h _hh
      have hsqabs : |clip R (∑ j ∈ I h, x j) ^ 2| =
          clip R (∑ j ∈ I h, x j) ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, hsqabs]
      have hs : clip R (∑ j ∈ I h, x j) ^ 2 ≤ R ^ 2 := by
        apply (sq_le_sq).2
        rw [abs_of_nonneg hR]
        exact abs_clip_le hR
      calc
        |c h| * clip R (∑ j ∈ I h, x j) ^ 2 ≤ |c h| * R ^ 2 :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = R ^ 2 * |c h| := by ring
    _ = R ^ 2 * ∑ h : κ, |c h| := by rw [Finset.mul_sum]

end LargestTypicalDegrees.Concentration.GeneralClippedEnergy
