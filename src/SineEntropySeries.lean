/-
Infinite series completing the entropy evaluation for the discrete sine process.
The finite sine-kernel integrals are in `SineInterval.lean`; this file proves the
logarithmic tail and Abel-summation identities independently.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The hook coefficient `c_h`, extended by its natural formula to all natural
numbers.  It vanishes at `h = 0, 1`. -/
noncomputable def sineEnergyCoeff (h : ℕ) : ℝ :=
  Real.log ((h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1))

/-- `log (k + 1) - log k`, with Lean's convention `log 0 = 0`. -/
noncomputable def logRatio (k : ℕ) : ℝ := Real.log (k + 1) - Real.log k

@[simp] theorem logRatio_zero : logRatio 0 = 0 := by simp [logRatio]

theorem logRatio_eq_log_div {k : ℕ} (hk : 0 < k) :
    logRatio k = Real.log ((k + 1 : ℝ) / k) := by
  unfold logRatio
  rw [Real.log_div (by positivity) (by positivity)]

/-- The hook coefficients are successive differences of `logRatio`. -/
theorem sineEnergyCoeff_eq_logRatio_sub (k : ℕ) :
    sineEnergyCoeff (k + 2) = logRatio (k + 1) - logRatio (k + 2) := by
  rw [logRatio_eq_log_div (Nat.succ_pos k), logRatio_eq_log_div (by omega : 0 < k + 2)]
  unfold sineEnergyCoeff
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
  field_simp [hk1, hk2, hk3]
  ring_nf
  have hknorm : 3 + (k : ℝ) * 4 + (k : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hknorm]
  ring

theorem logRatio_nonneg (k : ℕ) : 0 ≤ logRatio k := by
  cases k with
  | zero => simp
  | succ k =>
      unfold logRatio
      apply sub_nonneg.mpr
      apply Real.log_le_log (by positivity)
      push_cast
      linarith

theorem sineEnergyCoeff_nonneg (h : ℕ) : 0 ≤ sineEnergyCoeff h := by
  rcases h with _ | _ | k
  · simp [sineEnergyCoeff]
  · simp [sineEnergyCoeff]
  · rw [sineEnergyCoeff_eq_logRatio_sub,
      logRatio_eq_log_div (Nat.succ_pos k),
      logRatio_eq_log_div (by omega : 0 < k + 2)]
    apply sub_nonneg.mpr
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]

theorem tendsto_logRatio : Tendsto logRatio atTop (𝓝 0) :=
  Real.tendsto_log_nat_add_one_sub_log

/-- Finite hook-coefficient tails telescope exactly. -/
theorem sum_sineEnergyCoeff_tail (K N : ℕ) :
    (∑ n ∈ range N, sineEnergyCoeff (K + 2 + n)) =
      logRatio (K + 1) - logRatio (K + 1 + N) := by
  rw [← sum_range_sub' (fun n => logRatio (K + 1 + n)) N]
  apply sum_congr rfl
  intro n _
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    sineEnergyCoeff_eq_logRatio_sub (K + n)

/-- Every hook-coefficient tail starting at an index at least two has its exact
logarithmic sum. -/
theorem hasSum_sineEnergyCoeff_tail (K : ℕ) :
    HasSum (fun n => sineEnergyCoeff (K + 2 + n)) (logRatio (K + 1)) := by
  have hnonneg (n : ℕ) : 0 ≤ sineEnergyCoeff (K + 2 + n) :=
    sineEnergyCoeff_nonneg _
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
  have hlim : Tendsto (fun N => logRatio (K + 1) - logRatio (K + 1 + N)) atTop
      (𝓝 (logRatio (K + 1) - 0)) := by
    apply tendsto_const_nhds.sub
    have hs := (tendsto_add_atTop_iff_nat (f := logRatio) (l := 𝓝 0) (K + 1)).2
      tendsto_logRatio
    simpa [Nat.add_comm] using hs
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Filter.Eventually.of_forall (sum_sineEnergyCoeff_tail K)]
  intro N hN
  exact hN.symm

@[simp] theorem logRatio_one : logRatio 1 = Real.log 2 := by
  norm_num [logRatio]

/-- The total hook-coefficient sum from `h = 2` is `log 2`. -/
theorem hasSum_sineEnergyCoeff_from_two :
    HasSum (fun n => sineEnergyCoeff (n + 2)) (Real.log 2) := by
  simpa [Nat.add_comm] using hasSum_sineEnergyCoeff_tail 0

/-- The nonnegative logarithmic-difference series arising after Tonelli. -/
noncomputable def logDiffTerm (k : ℕ) : ℝ :=
  (Real.log (k + 1) - Real.log k) / (2 * (k : ℝ) + 1)

@[simp] theorem logDiffTerm_zero : logDiffTerm 0 = 0 := by simp [logDiffTerm]

theorem logDiffTerm_nonneg (k : ℕ) : 0 ≤ logDiffTerm k := by
  change 0 ≤ logRatio k / (2 * (k : ℝ) + 1)
  exact div_nonneg (logRatio_nonneg k) (by positivity)

/-- A quadratic majorant for the logarithmic-difference terms. -/
theorem logDiffTerm_le_one_div_sq {k : ℕ} (hk : 0 < k) :
    logDiffTerm k ≤ 1 / (k : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log ((k + 1 : ℝ) / k) ≤ 1 / k := by
    calc
      Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / k := by field_simp; ring
  rw [← logRatio_eq_log_div hk] at hlog
  unfold logDiffTerm
  change logRatio k / (2 * (k : ℝ) + 1) ≤ 1 / (k : ℝ) ^ 2
  have hden : (k : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
  calc
    logRatio k / (2 * (k : ℝ) + 1) ≤ (1 / k) / (2 * (k : ℝ) + 1) := by
      exact div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ (1 / k) / k := by
      exact div_le_div_of_nonneg_left (by positivity) hkR hden
    _ = 1 / (k : ℝ) ^ 2 := by ring

/-- Summability of the logarithmic-difference series. -/
theorem summable_logDiffTerm : Summable logDiffTerm := by
  apply Summable.of_nonneg_of_le (fun k => logDiffTerm_nonneg k) _
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  intro k
  cases k with
  | zero => simp
  | succ k => exact logDiffTerm_le_one_div_sq (Nat.succ_pos k)

/-- The boundary sequence in the Abel-summation step. -/
noncomputable def abelBoundary (k : ℕ) : ℝ := Real.log k / (2 * (k : ℝ) - 1)

/-- The transformed series with odd-denominator differences. -/
noncomputable def abelTerm (k : ℕ) : ℝ :=
  Real.log k * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1))

theorem abelBoundary_zero : abelBoundary 0 = 0 := by simp [abelBoundary]

theorem tendsto_abelBoundary : Tendsto abelBoundary atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 2 (-1) 1 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold abelBoundary
  simpa [Function.comp_def, sub_eq_add_neg] using h

private theorem two_mul_natCast_sub_one_ne_zero (k : ℕ) : 2 * (k : ℝ) - 1 ≠ 0 := by
  intro h
  have hkR : 2 * (k : ℝ) = 1 := by linarith
  have hkN : 2 * k = 1 := by exact_mod_cast hkR
  omega

/-- Pointwise Abel identity, valid also at `k = 0` with Lean's `log 0 = 0`. -/
theorem logDiffTerm_eq_abelTerm (k : ℕ) :
    logDiffTerm k = abelTerm k + abelBoundary (k + 1) - abelBoundary k := by
  unfold logDiffTerm abelTerm abelBoundary
  push_cast
  have hlo := two_mul_natCast_sub_one_ne_zero k
  have hhi : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hhi' : 1 + 2 * (k : ℝ) ≠ 0 := by positivity
  have hhi'' : 1 + (k : ℝ) * 2 ≠ 0 := by positivity
  field_simp [hlo, hhi, hhi', hhi'']
  ring_nf
  field_simp [hhi'']
  ring

/-- Exact finite Abel summation. -/
theorem sum_logDiffTerm_eq (N : ℕ) :
    (∑ k ∈ range N, logDiffTerm k) =
      (∑ k ∈ range N, abelTerm k) + abelBoundary N := by
  calc
    (∑ k ∈ range N, logDiffTerm k) =
        ∑ k ∈ range N, (abelTerm k + (abelBoundary (k + 1) - abelBoundary k)) := by
      apply sum_congr rfl
      intro k _
      rw [logDiffTerm_eq_abelTerm]
      abel
    _ = (∑ k ∈ range N, abelTerm k) +
        ∑ k ∈ range N, (abelBoundary (k + 1) - abelBoundary k) := by
      rw [sum_add_distrib]
    _ = _ := by rw [sum_range_sub, abelBoundary_zero, sub_zero]

theorem abelTerm_nonneg (k : ℕ) : 0 ≤ abelTerm k := by
  rcases k with _ | _ | k
  · simp [abelTerm]
  · simp [abelTerm]
  · unfold abelTerm
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    apply mul_nonneg
    · apply Real.log_nonneg (x := (k : ℝ) + 1 + 1)
      nlinarith
    · apply sub_nonneg.mpr
      have h1 : (0 : ℝ) < 2 * ((k : ℝ) + 1 + 1) - 1 := by
        nlinarith
      have h2 : 2 * ((k : ℝ) + 1 + 1) - 1 ≤
          2 * ((k : ℝ) + 1 + 1) + 1 := by linarith
      exact one_div_le_one_div_of_le h1 h2

/-- Abel summation identifies the two infinite logarithmic series. -/
theorem hasSum_abelTerm :
    HasSum abelTerm (∑' k, logDiffTerm k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg abelTerm_nonneg _).2
  have hd := summable_logDiffTerm.hasSum.tendsto_sum_nat
  have hlim := hd.sub tendsto_abelBoundary
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Filter.Eventually.of_forall (sum_logDiffTerm_eq)]
  intro N hN
  rw [hN]
  abel

theorem summable_abelTerm : Summable abelTerm := ⟨_, hasSum_abelTerm⟩

@[simp] theorem tsum_abelTerm : (∑' k, abelTerm k) = ∑' k, logDiffTerm k :=
  hasSum_abelTerm.tsum_eq

/-- The odd harmonic sum appearing in the evaluated discrete sine variance. -/
noncomputable def oddHarmonic (h : ℕ) : ℝ :=
  ∑ k ∈ range h, 1 / (2 * (k : ℝ) + 1)

/-- Nonnegative double-series term; the first index is the odd-harmonic index
and the second is the hook lag. -/
noncomputable def sineDoubleTerm (k h : ℕ) : ℝ :=
  if k < h then sineEnergyCoeff h / (2 * (k : ℝ) + 1) else 0

theorem sineDoubleTerm_nonneg (k h : ℕ) : 0 ≤ sineDoubleTerm k h := by
  unfold sineDoubleTerm
  split_ifs
  · exact div_nonneg (sineEnergyCoeff_nonneg h) (by positivity)
  · exact le_rfl

/-- The explicit column sums: the zeroth column is `log 2`, while later columns
are the logarithmic-difference terms. -/
noncomputable def sineColumnSum (k : ℕ) : ℝ :=
  if k = 0 then Real.log 2 else logDiffTerm k

theorem hasSum_sineDoubleTerm_zero :
    HasSum (sineDoubleTerm 0) (Real.log 2) := by
  have htail := hasSum_sineEnergyCoeff_from_two.mul_right (1 / (2 * (0 : ℝ) + 1))
  norm_num at htail
  have hshift : HasSum (fun n => sineDoubleTerm 0 (n + 2)) (Real.log 2) := by
    apply htail.congr_fun
    intro n
    simp [sineDoubleTerm]
  have hzero : (∑ i ∈ range 2, sineDoubleTerm 0 i) = 0 := by
    norm_num [sum_range_succ, sineDoubleTerm, sineEnergyCoeff]
  have h := (hasSum_nat_add_iff (f := sineDoubleTerm 0) (g := Real.log 2) 2).1 hshift
  rw [hzero, add_zero] at h
  exact h

theorem hasSum_sineDoubleTerm_succ (K : ℕ) :
    HasSum (sineDoubleTerm (K + 1)) (logDiffTerm (K + 1)) := by
  have htail := (hasSum_sineEnergyCoeff_tail K).mul_right
    (1 / (2 * (K + 1 : ℝ) + 1))
  have hshift : HasSum (fun n => sineDoubleTerm (K + 1) (n + (K + 2)))
      (logRatio (K + 1) * (1 / (2 * (K + 1 : ℝ) + 1))) := by
    apply htail.congr_fun
    intro n
    simp only [sineDoubleTerm, if_pos (by omega : K + 1 < n + (K + 2))]
    push_cast
    rw [show n + (K + 2) = K + 2 + n by omega]
    ring_nf
  have hzero : (∑ i ∈ range (K + 2), sineDoubleTerm (K + 1) i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    simp [sineDoubleTerm, show ¬ K + 1 < i by omega]
  have h := (hasSum_nat_add_iff (f := sineDoubleTerm (K + 1))
    (g := logRatio (K + 1) * (1 / (2 * (K + 1 : ℝ) + 1))) (K + 2)).1 hshift
  rw [hzero, add_zero] at h
  have hval : logRatio (K + 1) * (1 / (2 * (K + 1 : ℝ) + 1)) =
      logDiffTerm (K + 1) := by
    unfold logDiffTerm logRatio
    push_cast
    ring
  rwa [hval] at h

theorem hasSum_sineDoubleTerm (k : ℕ) :
    HasSum (sineDoubleTerm k) (sineColumnSum k) := by
  cases k with
  | zero => simpa [sineColumnSum] using hasSum_sineDoubleTerm_zero
  | succ k => simpa [sineColumnSum] using hasSum_sineDoubleTerm_succ k

theorem sineColumnSum_eq_update :
    sineColumnSum = Function.update logDiffTerm 0 (Real.log 2) := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [sineColumnSum]
  · simp [sineColumnSum, hk]

theorem hasSum_sineColumnSum :
    HasSum sineColumnSum (Real.log 2 + ∑' k, logDiffTerm k) := by
  rw [sineColumnSum_eq_update]
  simpa using summable_logDiffTerm.hasSum.update 0 (Real.log 2)

theorem summable_sineColumnSum : Summable sineColumnSum :=
  hasSum_sineColumnSum.summable

theorem summable_sineDoubleTerm_uncurry :
    Summable (Function.uncurry sineDoubleTerm) := by
  apply (summable_prod_of_nonneg (fun p => sineDoubleTerm_nonneg p.1 p.2)).2
  constructor
  · intro k
    exact (hasSum_sineDoubleTerm k).summable
  · have hs := summable_sineColumnSum
    apply hs.congr
    intro k
    exact (hasSum_sineDoubleTerm k).tsum_eq.symm

/-- Summability in the opposite order is automatic from nonnegativity and the
same Tonelli criterion; this finite-support proof is used for the commutation
theorem below. -/
theorem summable_sineDoubleTerm_flip (h : ℕ) :
    Summable (fun k => sineDoubleTerm k h) := by
  apply summable_of_ne_finset_zero (s := range h)
  intro k hk
  simp only [mem_range, not_lt] at hk
  simp [sineDoubleTerm, hk]

theorem tsum_sineDoubleTerm_flip (h : ℕ) :
    (∑' k, sineDoubleTerm k h) = sineEnergyCoeff h * oddHarmonic h := by
  rw [tsum_eq_sum (s := range h) (fun k hk => by
    simp only [mem_range, not_lt] at hk
    simp [sineDoubleTerm, hk])]
  unfold oddHarmonic
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  simp [sineDoubleTerm, hk, div_eq_mul_inv, mul_comm]

/-- Tonelli's theorem evaluates the weighted odd-harmonic series by columns. -/
theorem tsum_energyCoeff_mul_oddHarmonic_eq_columns :
    (∑' h, sineEnergyCoeff h * oddHarmonic h) = ∑' k, sineColumnSum k := by
  have hcomm := summable_sineDoubleTerm_uncurry.tsum_comm'
    (fun k => (hasSum_sineDoubleTerm k).summable) summable_sineDoubleTerm_flip
  calc
    (∑' h, sineEnergyCoeff h * oddHarmonic h) =
        ∑' h, ∑' k, sineDoubleTerm k h :=
      tsum_congr (fun h => (tsum_sineDoubleTerm_flip h).symm)
    _ = ∑' k, ∑' h, sineDoubleTerm k h := hcomm
    _ = ∑' k, sineColumnSum k :=
      tsum_congr (fun k => (hasSum_sineDoubleTerm k).tsum_eq)

/-- The two-sided difference of odd reciprocals is `2 / (4 k² - 1)`. -/
noncomputable def entropyLogTerm (k : ℕ) : ℝ :=
  2 * Real.log k / (4 * (k : ℝ) ^ 2 - 1)

theorem abelTerm_eq_entropyLogTerm (k : ℕ) : abelTerm k = entropyLogTerm k := by
  unfold abelTerm entropyLogTerm
  have hlo := two_mul_natCast_sub_one_ne_zero k
  have hhi : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hden : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by
    rw [show 4 * (k : ℝ) ^ 2 - 1 =
      (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) by ring]
    exact mul_ne_zero hlo hhi
  have hden' : -1 + (k : ℝ) ^ 2 * 4 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  field_simp [hlo, hhi, hden]
  ring_nf
  field_simp [hden']
  ring

/-- Exact unscaled series in the discrete sine entropy formula. -/
theorem tsum_energyCoeff_mul_oddHarmonic :
    (∑' h, sineEnergyCoeff h * oddHarmonic h) =
      Real.log 2 + ∑' k, entropyLogTerm k := by
  rw [tsum_energyCoeff_mul_oddHarmonic_eq_columns, hasSum_sineColumnSum.tsum_eq,
    ← tsum_abelTerm]
  congr 1
  apply tsum_congr
  intro k
  exact abelTerm_eq_entropyLogTerm k

end LargestTypicalDegrees
