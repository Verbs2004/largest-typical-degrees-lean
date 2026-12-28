import CotangentReal

open scoped BigOperators Real Nat Complex
open Finset Filter Topology
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The coefficient `c_h = log(h²/(h²-1))` from the tent decomposition. -/
noncomputable def arcsineHookCoeff (h : ℕ) : ℝ :=
  Real.log ((h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1))

/-- The elementary logarithmic ratio whose differences are the hook coefficients. -/
noncomputable def arcsineLogRatio (k : ℕ) : ℝ := Real.log (k + 1) - Real.log k

@[simp] theorem arcsineLogRatio_zero : arcsineLogRatio 0 = 0 := by simp [arcsineLogRatio]

@[simp] theorem arcsineLogRatio_one : arcsineLogRatio 1 = Real.log 2 := by
  norm_num [arcsineLogRatio]

theorem arcsineLogRatio_eq_log_div {k : ℕ} (hk : 0 < k) :
    arcsineLogRatio k = Real.log ((k + 1 : ℝ) / k) := by
  unfold arcsineLogRatio
  rw [Real.log_div (by positivity) (by positivity)]

theorem arcsineHookCoeff_eq_logRatio_sub (k : ℕ) :
    arcsineHookCoeff (k + 2) = arcsineLogRatio (k + 1) - arcsineLogRatio (k + 2) := by
  rw [arcsineLogRatio_eq_log_div (Nat.succ_pos k),
    arcsineLogRatio_eq_log_div (by omega : 0 < k + 2)]
  unfold arcsineHookCoeff
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hden : (3 + (k : ℝ) * 4 + (k : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hk1, hk2, hden]
  linear_combination (2 + (k : ℝ)) * (mul_inv_cancel₀ hden)

theorem arcsineLogRatio_nonneg (k : ℕ) : 0 ≤ arcsineLogRatio k := by
  cases k with
  | zero => simp
  | succ k =>
      unfold arcsineLogRatio
      apply sub_nonneg.mpr
      apply Real.log_le_log (by positivity)
      push_cast
      linarith

theorem arcsineHookCoeff_nonneg (h : ℕ) : 0 ≤ arcsineHookCoeff h := by
  rcases h with _ | _ | k
  · simp [arcsineHookCoeff]
  · simp [arcsineHookCoeff]
  · unfold arcsineHookCoeff
    apply Real.log_nonneg
    have hd : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 1 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
    rw [le_div_iff₀ hd]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]

theorem tendsto_arcsineLogRatio : Tendsto arcsineLogRatio atTop (𝓝 0) :=
  Real.tendsto_log_nat_add_one_sub_log

theorem sum_arcsineHookCoeff_tail (K N : ℕ) :
    (∑ n ∈ range N, arcsineHookCoeff (K + 2 + n)) =
      arcsineLogRatio (K + 1) - arcsineLogRatio (K + 1 + N) := by
  rw [← sum_range_sub' (fun n => arcsineLogRatio (K + 1 + n)) N]
  apply sum_congr rfl
  intro n _
  rw [show K + 2 + n = (K + 1 + n) + 1 by omega,
    show K + 1 + (n + 1) = K + 2 + n by omega]
  have h := arcsineHookCoeff_eq_logRatio_sub (K + n)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem hasSum_arcsineHookCoeff_tail (K : ℕ) :
    HasSum (fun n => arcsineHookCoeff (K + 2 + n)) (arcsineLogRatio (K + 1)) := by
  have hnonneg (n : ℕ) : 0 ≤ arcsineHookCoeff (K + 2 + n) := arcsineHookCoeff_nonneg _
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
  have hlim : Tendsto (fun N => arcsineLogRatio (K + 1) - arcsineLogRatio (K + 1 + N))
      atTop (𝓝 (arcsineLogRatio (K + 1) - 0)) := by
    apply tendsto_const_nhds.sub
    exact tendsto_arcsineLogRatio.comp
      (show Tendsto (fun N : ℕ => K + 1 + N) atTop atTop by
        convert tendsto_add_atTop_nat (K + 1) using 1
        funext N
        exact Nat.add_comm _ _)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Filter.Eventually.of_forall (sum_arcsineHookCoeff_tail K)]
  intro N hN
  exact hN.symm

/-- The total coefficient sum from `h = 2` is `log 2`. -/
theorem hasSum_arcsineHookCoeff_from_two :
    HasSum (fun n => arcsineHookCoeff (n + 2)) (Real.log 2) := by
  simpa [Nat.add_comm] using hasSum_arcsineHookCoeff_tail 0

/-- The power-series summand for `c_h`, indexed by `k = 0,1,...`. -/
noncomputable def arcsineHookSeriesTerm (h k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) * (h : ℝ) ^ (2 * (k + 1)))

theorem hasSum_arcsineHookSeriesTerm {h : ℕ} (hh : 2 ≤ h) :
    HasSum (arcsineHookSeriesTerm h) (arcsineHookCoeff h) := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hh0
  have hx : |(1 : ℝ) / (h : ℝ) ^ 2| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith [sq_nonneg ((h : ℝ) - 1)]
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hform : arcsineHookCoeff h = -Real.log (1 - 1 / (h : ℝ) ^ 2) := by
    unfold arcsineHookCoeff
    have hden : (h : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg ((h : ℝ) - 1)]
    rw [show (h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1) = (1 - 1 / (h : ℝ) ^ 2)⁻¹ by
      field_simp [hhne, hden]]
    rw [Real.log_inv]
  rw [hform]
  apply hs.congr_fun
  intro k
  unfold arcsineHookSeriesTerm
  simp only [div_pow, one_pow, ← pow_mul]
  field_simp [hhne]

/-- The shifted Dirichlet tail of zeta. -/
theorem real_riemannZeta_sub_one_eq_tsum {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).re - 1 = ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ k := by
  rw [real_riemannZeta_eq_tsum hk]
  have hr0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr hk
  have hrs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ k) 1).2 hr0
    simpa [Nat.cast_add, Nat.cast_one] using hs
  rw [hrs.tsum_eq_zero_add]
  norm_num [Nat.cast_add, Nat.cast_one]
  ring

/-- The shifted zeta tail is nonnegative. -/
theorem real_riemannZeta_sub_one_nonneg {k : ℕ} (hk : 1 < k) :
    0 ≤ (riemannZeta (k : ℂ)).re - 1 := by
  rw [real_riemannZeta_sub_one_eq_tsum hk]
  exact tsum_nonneg (fun n => by positivity)

end LargestTypicalDegrees.ExactEvaluations
