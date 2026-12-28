/- Uniform far-field bounds for the randomized-rounding first variation. -/
import FirstVariation

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral

namespace LargestTypicalDegrees

/-- The integer Cauchy series used as a uniform majorant. -/
noncomputable def intCauchy (n : ℤ) : ℝ := 1 / (1 + (n : ℝ) ^ 2)

theorem intCauchy_nonneg (n : ℤ) : 0 ≤ intCauchy n := by
  unfold intCauchy
  positivity

theorem summable_intCauchy : Summable intCauchy := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
  have hne : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := by
    rw [Filter.eventually_cofinite]
    simp
  filter_upwards [hne] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (intCauchy_nonneg n)]
  unfold intCauchy
  exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hnR)
    (by nlinarith [sq_nonneg (n : ℝ)])

/-- Elementary comparison of the far-field inverse square with a Cauchy kernel. -/
theorem two_div_sq_le_eight_cauchy {y : ℝ} (hy : 2 < |y|) :
    2 / y ^ 2 ≤ 8 / (1 + y ^ 2) := by
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    norm_num at hy
  have hySq : 4 < y ^ 2 := by nlinarith [sq_abs y]
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero hy0) (by positivity)).2
  nlinarith

/-- Shifted Cauchy comparison for every fractional `r ∈ [0,1)`. -/
theorem cauchy_sub_fract_le_four {n : ℤ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hn : 2 ≤ |n|) :
    1 / (1 + ((n : ℝ) - r) ^ 2) ≤ 4 / (1 + (n : ℝ) ^ 2) := by
  have hN : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hY : 0 < 1 + ((n : ℝ) - r) ^ 2 := by positivity
  rcases le_total 0 n with hn0 | hn0
  · have hn2 : 2 ≤ n := by simpa [abs_of_nonneg hn0] using hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlow : (n : ℝ) / 2 ≤ (n : ℝ) - r := by linarith
    have hs : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - r) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).2 hlow
    apply (div_le_div_iff₀ hY hN).2
    nlinarith
  · have hn2 : n ≤ -2 := by rw [abs_of_nonpos hn0] at hn; omega
    have hnR : (n : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hn2
    have habs : |(n : ℝ)| ≤ |(n : ℝ) - r| := by
      rw [abs_of_nonpos (by linarith : (n : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (n : ℝ) - r ≤ 0)]
      linarith
    have hs : (n : ℝ) ^ 2 ≤ ((n : ℝ) - r) ^ 2 := sq_le_sq.mpr habs
    apply (div_le_div_iff₀ hY hN).2
    nlinarith

/-- The pointwise far-field term has a uniform integer-Cauchy majorant. -/
theorem farField_error_le_intCauchy {X0 : ℝ} (i : ℤ) (hy : 2 < |(i : ℝ) - X0|) :
    2 / ((i : ℝ) - X0) ^ 2 ≤ 32 * intCauchy (i - ⌊X0⌋) := by
  let r := Int.fract X0
  let n := i - ⌊X0⌋
  have hr0 : 0 ≤ r := Int.fract_nonneg X0
  have hr1 : r < 1 := Int.fract_lt_one X0
  have hX : X0 = (⌊X0⌋ : ℝ) + r := (Int.floor_add_fract X0).symm
  have hy' : (i : ℝ) - X0 = (n : ℝ) - r := by
    calc
      (i : ℝ) - X0 = (i : ℝ) - ((⌊X0⌋ : ℝ) + r) :=
        congrArg (fun z : ℝ => (i : ℝ) - z) hX
      _ = (n : ℝ) - r := by
        dsimp [n]
        push_cast
        ring
  rw [hy'] at hy ⊢
  have hy0 : (n : ℝ) - r ≠ 0 := by
    intro h
    rw [h, abs_zero] at hy
    norm_num at hy
  have hySq : 4 < ((n : ℝ) - r) ^ 2 := by nlinarith [sq_abs ((n : ℝ) - r)]
  have hsmall : 2 / ((n : ℝ) - r) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_ne_zero hy0)]
    linarith
  by_cases hn : 2 ≤ |n|
  · calc
      _ ≤ 8 / (1 + ((n : ℝ) - r) ^ 2) := two_div_sq_le_eight_cauchy hy
      _ = 8 * (1 / (1 + ((n : ℝ) - r) ^ 2)) := by ring
      _ ≤ 8 * (4 / (1 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (cauchy_sub_fract_le_four hr0 hr1 hn) (by norm_num)
      _ = 32 * intCauchy n := by unfold intCauchy; ring
  · have hn1 : |n| ≤ 1 := by omega
    have hnR1 : (n : ℝ) ^ 2 ≤ 1 := by
      apply (sq_le_one_iff_abs_le_one (n : ℝ)).2
      exact_mod_cast hn1
    have hN : 0 < 1 + (n : ℝ) ^ 2 := by positivity
    have hone : (1 : ℝ) ≤ 32 * intCauchy n := by
      unfold intCauchy
      rw [mul_one_div]
      apply (le_div_iff₀ hN).2
      nlinarith
    exact hsmall.trans hone

/-- A uniform finite-set bound, independent of `X0` and of the set. -/
theorem sum_farField_error_le (S : Finset ℤ) (X0 : ℝ)
    (hS : ∀ i ∈ S, 2 < |(i : ℝ) - X0|) :
    (∑ i ∈ S, 2 / ((i : ℝ) - X0) ^ 2) ≤
      32 * ∑' n : ℤ, intCauchy n := by
  let m := ⌊X0⌋
  calc
    _ ≤ ∑ i ∈ S, 32 * intCauchy (i - m) := by
      apply Finset.sum_le_sum
      intro i hi
      exact farField_error_le_intCauchy i (hS i hi)
    _ = 32 * ∑ n ∈ S.image (fun i => i - m), intCauchy n := by
      rw [Finset.mul_sum, Finset.sum_image (sub_left_injective.injOn)]
    _ ≤ 32 * ∑' n : ℤ, intCauchy n := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 32)
      exact summable_intCauchy.sum_le_tsum _ (fun n _ => intCauchy_nonneg n)

/-- The finite mean-zero rounding error summed over an arbitrary far-field
window, with one uniform constant. -/
theorem abs_sum_weighted_log_roundingError_le_farField {ι : Type*}
    (s : Finset ι) (w δ : ι → ℝ) (S : Finset ℤ) (X0 : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hmean : ∑ k ∈ s, w k * δ k = 0)
    (hS : ∀ i ∈ S, 2 < |(i : ℝ) - X0|)
    (hδ : ∀ k ∈ s, |δ k| < 1) :
    |∑ i ∈ S, ∑ k ∈ s, w k *
      (Real.log |(i : ℝ) - X0 - δ k| - Real.log |(i : ℝ) - X0|)| ≤
      32 * ∑' n : ℤ, intCauchy n := by
  calc
    _ ≤ ∑ i ∈ S, |∑ k ∈ s, w k *
        (Real.log |(i : ℝ) - X0 - δ k| - Real.log |(i : ℝ) - X0|)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, 2 / ((i : ℝ) - X0) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_weighted_log_roundingError_le_two_div_sq s w δ _ hw hsum hmean
        (hS i hi) hδ
    _ ≤ _ := sum_farField_error_le S X0 hS

end LargestTypicalDegrees
