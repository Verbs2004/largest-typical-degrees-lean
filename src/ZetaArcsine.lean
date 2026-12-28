import ArcsineConstant
import CotangentReal

open scoped BigOperators Real Nat Complex
open Finset Filter Topology
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The zeta tail term in the paper's rapidly converging evaluation of `A_h`. -/
noncomputable def arcsineZetaTerm (h : ℕ) (j : ℕ) : ℝ :=
  (riemannZeta (2 * (j + 2) : ℕ)).re /
    (4 ^ (j + 2) * (h : ℝ) ^ (2 * (j + 1)))

/-- Exact zeta-series expansion of the Sturmian reference constant `A_h`.
The `j = 0` term of the normalized cotangent expansion supplies `2/3`;
the displayed tail starts at zeta(4). -/
theorem sturmianRoundingIntegral_eq_zeta {h : ℕ} (hh : 2 ≤ h) :
    sturmianRoundingIntegral h = 2 / 3 + 16 / π ^ 2 * ∑' j : ℕ, arcsineZetaTerm h j := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  let x : ℝ := 1 / (2 * (h : ℝ))
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have hxabs : |x| < 1 := by
    rw [abs_of_pos hxpos]
    dsimp [x]
    rw [div_lt_one (by positivity)]
    linarith
  have hnorm := normalized_cot_expansion hx0 hxabs
  have hs := summable_cot_zeta_columns hxabs
  have hz2 : (riemannZeta (2 : ℕ)).re = π ^ 2 / 6 := by
    norm_num [riemannZeta_two]
    norm_cast
  have htrans : sturmianRoundingIntegral h =
      -2 / (π ^ 2 * x ^ 2) * (π * x * cot (π * x) - 1) := by
    rw [sturmianRoundingIntegral_eq (show 1 ≤ h by omega)]
    have hang : π * x = π / (2 * (h : ℝ)) := by dsimp [x]; ring
    rw [hang]
    dsimp [x]
    field_simp [hhne, pi_ne_zero]
    ring
  rw [hnorm] at htrans
  have hA : sturmianRoundingIntegral h =
      4 / (π ^ 2 * x ^ 2) *
        ∑' j : ℕ, (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1)) := by
    calc
      _ = _ := htrans
      _ = _ := by ring
  have hfirst : 4 / (π ^ 2 * x ^ 2) *
      ((riemannZeta (2 * (0 + 1) : ℕ)).re * x ^ (2 * (0 + 1))) = 2 / 3 := by
    norm_num [riemannZeta_two]
    norm_cast
    field_simp [hx0, pi_ne_zero]
    ring
  have htail : 4 / (π ^ 2 * x ^ 2) *
      (∑' j : ℕ, (riemannZeta (2 * (j + 1 + 1) : ℕ)).re * x ^ (2 * (j + 1 + 1))) =
      16 / π ^ 2 * ∑' j : ℕ, arcsineZetaTerm h j := by
    calc
      _ = ∑' j : ℕ, 4 / (π ^ 2 * x ^ 2) *
          ((riemannZeta (2 * (j + 1 + 1) : ℕ)).re * x ^ (2 * (j + 1 + 1))) :=
        tsum_mul_left.symm
      _ = ∑' j : ℕ, 16 / π ^ 2 * arcsineZetaTerm h j := by
        apply tsum_congr
        intro j
        have he : 2 * (j + 1 + 1) = 2 * (j + 1) + 2 := by omega
        have hj : j + 2 = (j + 1) + 1 := by omega
        have h4 : (4 : ℝ) ^ (j + 1) = 2 ^ (2 * (j + 1)) := by
          rw [pow_mul]
          norm_num
        dsimp [x, arcsineZetaTerm]
        rw [he, pow_add, hj, pow_succ]
        simp only [div_pow, one_pow, mul_pow, ← h4]
        field_simp [hhne, pi_ne_zero]
        ring
      _ = _ := tsum_mul_left
  rw [hA, hs.tsum_eq_zero_add, mul_add, hfirst, htail]

lemma arcsineZetaTerm_nonneg (h j : ℕ) : 0 ≤ arcsineZetaTerm h j := by
  unfold arcsineZetaTerm
  exact div_nonneg (real_riemannZeta_nonneg (by omega)) (by positivity)

/-- Summability of each zeta tail, inherited from the cotangent double series. -/
lemma summable_arcsineZetaTerm {h : ℕ} (hh : 2 ≤ h) :
    Summable (arcsineZetaTerm h) := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  let x : ℝ := 1 / (2 * (h : ℝ))
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have hxabs : |x| < 1 := by
    rw [abs_of_pos hxpos]
    dsimp [x]
    rw [div_lt_one (by positivity)]
    linarith
  let f : ℕ → ℝ := fun j => (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1))
  have hf : Summable (fun j => f (j + 1)) := by
    apply (summable_nat_add_iff (f := f) 1).2
    exact summable_cot_zeta_columns hxabs
  have hf' := hf.mul_left (1 / (4 * x ^ 2))
  apply hf'.congr
  intro j
  have h4 : (4 : ℝ) ^ (j + 1) = 2 ^ (2 * (j + 1)) := by
    rw [pow_mul]
    norm_num
  dsimp [f, x, arcsineZetaTerm]
  rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by omega, pow_add,
    show j + 2 = (j + 1) + 1 by omega, pow_succ]
  simp only [div_pow, one_pow, mul_pow, ← h4]
  field_simp [hhne]
  ring

/-- Exact row sum of the zeta tail. -/
theorem tsum_arcsineZetaTerm {h : ℕ} (hh : 2 ≤ h) :
    (∑' j : ℕ, arcsineZetaTerm h j) =
      (sturmianRoundingIntegral h - 2 / 3) * (π ^ 2 / 16) := by
  have h := sturmianRoundingIntegral_eq_zeta hh
  field_simp [pi_ne_zero] at h ⊢
  linarith

end LargestTypicalDegrees.ExactEvaluations
