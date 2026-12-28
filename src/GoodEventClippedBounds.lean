/-
Explicit global and Hamming-sensitivity bounds for the finite clipped energy.
-/
import GoodEventEnergy

noncomputable section

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees

lemma card_startBox (N h : ℕ) : (startBox N h).card = 2 * N + h := by
  simp [startBox, Int.card_Icc]
  omega

/-- The unweighted hook coefficients through `J` have the same logarithmic
bound as their `h`-weighted counterparts. -/
theorem sum_Icc_hookCoeff_le_two_mul_one_add_log {J : ℕ} (hJ : 1 ≤ J) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h) ≤
      2 * (1 + Real.log (J : ℝ)) := by
  calc
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h) ≤
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h * (h : ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have hh1 : 1 ≤ h := by
        have := (Finset.mem_Icc.mp hh).1
        omega
      have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hc := hookCoeff_nonneg_all h
      have hm := mul_nonneg hc (sub_nonneg.mpr hhR)
      nlinarith
    _ ≤ 2 * (1 + Real.log (J : ℝ)) := sum_Icc_hookCoeff_mul_cast_le hJ

/-- A global bound for any finite family of starts and lags.  This is the
bound used outside the good event in the mean-transfer estimate. -/
theorem abs_clippedWindowEnergy_le_mul_sum_card
    {R : ℝ} (hR : 0 ≤ R) (lags : Finset ℕ) (starts : ℕ → Finset ℤ)
    (x : ℤ → ℝ) :
    |clippedWindowEnergy R hookCoeff lags starts x| ≤
      R ^ 2 * ∑ h ∈ lags, ((starts h).card : ℝ) * hookCoeff h := by
  classical
  unfold clippedWindowEnergy
  calc
    |∑ h ∈ lags, ∑ a ∈ starts h,
        hookCoeff h * (clip R (windowSum x a h)) ^ 2| ≤
      ∑ h ∈ lags, |∑ a ∈ starts h,
        hookCoeff h * (clip R (windowSum x a h)) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ lags, ∑ a ∈ starts h,
        |hookCoeff h * (clip R (windowSum x a h)) ^ 2| := by
      apply Finset.sum_le_sum
      intro h _hh
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ lags, ∑ a ∈ starts h, R ^ 2 * hookCoeff h := by
      apply Finset.sum_le_sum
      intro h _hh
      apply Finset.sum_le_sum
      intro a _ha
      have hclip : |clip R (windowSum x a h)| ≤ R := abs_clip_le hR
      have hs : (clip R (windowSum x a h)) ^ 2 ≤ R ^ 2 := by
        have H := pow_le_pow_left₀ (abs_nonneg (clip R (windowSum x a h))) hclip 2
        simpa only [sq_abs] using H
      rw [abs_mul, abs_of_nonneg (hookCoeff_nonneg_all h),
        abs_of_nonneg (sq_nonneg (clip R (windowSum x a h)))]
      calc
        hookCoeff h * (clip R (windowSum x a h)) ^ 2 ≤
            hookCoeff h * R ^ 2 :=
          mul_le_mul_of_nonneg_left hs (hookCoeff_nonneg_all h)
        _ = R ^ 2 * hookCoeff h := by ring
    _ = R ^ 2 * ∑ h ∈ lags, ((starts h).card : ℝ) * hookCoeff h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- On the standard start boxes, the global bound is at most a linear window
factor times the logarithmic coefficient sum. -/
theorem abs_clippedWindowEnergy_startBox_le
    {N J : ℕ} {R : ℝ} (hR : 0 ≤ R) (hJ : 1 ≤ J) (x : ℤ → ℝ) :
    |clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N) x| ≤
      2 * R ^ 2 * ((2 * N + J : ℕ) : ℝ) * (1 + Real.log (J : ℝ)) := by
  have hbase := abs_clippedWindowEnergy_le_mul_sum_card
    hR (Finset.Icc 2 J) (startBox N) x
  have hsum : (∑ h ∈ Finset.Icc 2 J, ((startBox N h).card : ℝ) * hookCoeff h) ≤
      ((2 * N + J : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 2 J, hookCoeff h := by
    calc
      _ ≤ ∑ h ∈ Finset.Icc 2 J, ((2 * N + J : ℕ) : ℝ) * hookCoeff h := by
        apply Finset.sum_le_sum
        intro h hh
        have hhJ : h ≤ J := (Finset.mem_Icc.mp hh).2
        have hcast : ((2 * N + h : ℕ) : ℝ) ≤ ((2 * N + J : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_le_add_left hhJ (2 * N))
        rw [card_startBox]
        exact mul_le_mul_of_nonneg_right hcast (hookCoeff_nonneg_all h)
      _ = ((2 * N + J : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 2 J, hookCoeff h := by
        rw [Finset.mul_sum]
  have hcoeff := sum_Icc_hookCoeff_le_two_mul_one_add_log hJ
  have hK : 0 ≤ ((2 * N + J : ℕ) : ℝ) := by positivity
  calc
    |clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N) x| ≤
        R ^ 2 * ∑ h ∈ Finset.Icc 2 J, ((startBox N h).card : ℝ) * hookCoeff h := hbase
    _ ≤ R ^ 2 * (((2 * N + J : ℕ) : ℝ) *
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg R)
    _ = (R ^ 2 * ((2 * N + J : ℕ) : ℝ)) *
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h := by ring
    _ ≤ (R ^ 2 * ((2 * N + J : ℕ) : ℝ)) *
        (2 * (1 + Real.log (J : ℝ))) :=
      mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (sq_nonneg R) hK)
    _ = 2 * R ^ 2 * ((2 * N + J : ℕ) : ℝ) *
        (1 + Real.log (J : ℝ)) := by ring

/-- Logarithmic Hamming-Lipschitz bound for the actual clipped window energy. -/
theorem abs_clippedWindowEnergy_update_sub_le_log
    {N J : ℕ} {R : ℝ} (hR : 0 ≤ R) (hJ : 1 ≤ J)
    (x : ℤ → ℝ) (i : ℤ) (v : ℝ) (hv : |v - x i| ≤ 1) :
    |clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N)
        (Function.update x i v) -
      clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N) x| ≤
      2 * (2 * R + 1) * (1 + Real.log (J : ℝ)) := by
  have h := abs_clippedWindowEnergy_update_sub_le R hookCoeff
    (Finset.Icc 2 J) (startBox N) x i v
      (fun h _hh => hookCoeff_nonneg_all h) hR hv
  have hs := sum_Icc_hookCoeff_mul_cast_le hJ
  have hfactor : 0 ≤ 2 * R + 1 := by linarith
  calc
    _ ≤ (2 * R + 1) * ∑ h ∈ Finset.Icc 2 J, hookCoeff h * h := h
    _ = (2 * R + 1) * ∑ h ∈ Finset.Icc 2 J, hookCoeff h * (h : ℝ) := by
      norm_num
    _ ≤ (2 * R + 1) * (2 * (1 + Real.log (J : ℝ))) :=
      mul_le_mul_of_nonneg_left hs hfactor
    _ = 2 * (2 * R + 1) * (1 + Real.log (J : ℝ)) := by ring

end LargestTypicalDegrees.Concentration
