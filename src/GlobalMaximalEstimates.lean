import HeightEstimate
import LargestTypicalDegreesIntegration

/-!
# Global maximal-degree estimates

Bridges the sharp logarithmic height theorem to the accepted finite-support
Maya/interval-energy development.  All sums and comparisons here are
unconditional.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Real-valued bilateral partial sums, normalized at zero. -/
def realPartialSums (x : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ i ∈ range n, x i
  | .negSucc n => -∑ i ∈ range (n + 1), x (-(i + 1 : ℕ))

@[simp] theorem realPartialSums_zero (x : ℤ → ℝ) : realPartialSums x 0 = 0 := by
  simp [realPartialSums]

/-- One-step recurrence for the real bilateral partial sums. -/
theorem realPartialSums_step (x : ℤ → ℝ) (j : ℤ) :
    realPartialSums x (j + 1) - realPartialSums x j = x j := by
  cases j with
  | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) by
        simp [Int.ofNat_eq_natCast]]
      simp [realPartialSums, sum_range_succ]
  | negSucc n =>
      cases n with
      | zero =>
          rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by
            simp [Int.negSucc_eq, Int.ofNat_eq_natCast]]
          simp [realPartialSums]
      | succ n =>
          rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by
            simp [Int.negSucc_eq]]
          simp only [realPartialSums, sum_range_succ, Int.negSucc_eq]
          push_cast
          ring

/-- A forward interval sum is a difference of real bilateral partial sums. -/
theorem intervalSum_eq_realPartialSums_diff (x : ℤ → ℝ) (r : ℤ) (h : ℕ) :
    intervalSum x r h = realPartialSums x (r + h) - realPartialSums x r := by
  induction h with
  | zero => simp [intervalSum]
  | succ h ih =>
      have hset : Ico r (r + ((h + 1 : ℕ) : ℤ)) =
          insert (r + (h : ℤ)) (Ico r (r + (h : ℤ))) := by
        ext i
        simp only [mem_Ico, mem_insert]
        push_cast
        omega
      rw [intervalSum, hset, sum_insert (by simp)]
      change x (r + (h : ℤ)) + intervalSum x r h = _
      rw [ih]
      have hs : realPartialSums x (r + ((h + 1 : ℕ) : ℤ)) -
          realPartialSums x (r + (h : ℤ)) = x (r + (h : ℤ)) := by
        convert realPartialSums_step x (r + (h : ℤ)) using 1 <;> push_cast <;> ring
      linarith

/-- Cumulative discrepancy centered at the left edge of the support box. -/
noncomputable def cumulativeDiscrepancy (x : ℤ → ℝ) (N : ℕ) (j : ℤ) : ℝ :=
  realPartialSums x j - realPartialSums x (-(N : ℤ) - 1)

/-- The centered cumulative discrepancy has the usual one-step recurrence. -/
theorem cumulativeDiscrepancy_step (x : ℤ → ℝ) (N : ℕ) (j : ℤ) :
    cumulativeDiscrepancy x N (j + 1) - cumulativeDiscrepancy x N j = x j := by
  unfold cumulativeDiscrepancy
  have H := realPartialSums_step x j
  linarith

/-- A forward interval sum is a difference of centered cumulative discrepancies. -/
theorem intervalSum_eq_cumulativeDiscrepancy_diff (x : ℤ → ℝ) (N : ℕ)
    (r : ℤ) (h : ℕ) :
    intervalSum x r h = cumulativeDiscrepancy x N (r + h) - cumulativeDiscrepancy x N r := by
  unfold cumulativeDiscrepancy
  rw [intervalSum_eq_realPartialSums_diff]
  ring

/-- **Finite support of the centered cumulative discrepancy.** -/
theorem cumulativeDiscrepancy_eq_zero_of_notMem_supportBox {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) {j : ℤ} (hj : j ∉ supportBox N) :
    cumulativeDiscrepancy x N j = 0 := by
  simp only [supportBox, mem_Icc, not_and_or, not_le] at hj
  rcases hj with hj | hj
  · let h : ℕ := Int.toNat ((-(N : ℤ) - 1) - j)
    have hh : j + (h : ℤ) = -(N : ℤ) - 1 := by
      dsimp [h]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have H := intervalSum_eq_realPartialSums_diff x j h
    rw [hh] at H
    have hz : intervalSum x j h = 0 := by
      unfold intervalSum
      apply sum_eq_zero
      intro i hi
      apply hx
      simp only [supportBox, mem_Icc, not_and_or, not_le]
      left
      simp only [mem_Ico] at hi
      omega
    rw [hz] at H
    unfold cumulativeDiscrepancy
    linarith
  · let h : ℕ := Int.toNat (j - (-(N : ℤ) - 1))
    have hh : (-(N : ℤ) - 1) + (h : ℤ) = j := by
      dsimp [h]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have H := intervalSum_eq_realPartialSums_diff x (-(N : ℤ) - 1) h
    rw [hh] at H
    have hbox : intervalSum x (-(N : ℤ) - 1) h =
        ∑ i ∈ supportBox N, if i ∈ Ico (-(N : ℤ) - 1) j then x i else 0 := by
      rw [intervalSum_eq_box hx, hh]
    have hfull : intervalSum x (-(N : ℤ) - 1) h = 0 := by
      rw [hbox]
      calc
        (∑ i ∈ supportBox N, if i ∈ Ico (-(N : ℤ) - 1) j then x i else 0) =
            ∑ i ∈ supportBox N, x i := by
          apply sum_congr rfl
          intro i hi
          rw [if_pos]
          simp only [supportBox, mem_Icc] at hi
          simp only [mem_Ico]
          omega
        _ = 0 := hsum
    rw [hfull] at H
    unfold cumulativeDiscrepancy
    linarith

/-- Global sum of squared interval sums is the accepted finite `intervalEnergy`. -/
theorem tsum_intervalSum_sq_eq_intervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0) (h : ℕ) :
    (∑' a : ℤ, (intervalSum x a h) ^ 2) = intervalEnergy N h x := by
  rw [tsum_eq_sum (s := startBox N h)]
  · rfl
  · intro a ha
    have hz : intervalSum x a h = 0 := by
      unfold intervalSum
      apply sum_eq_zero
      intro i hi
      by_cases hiB : i ∈ supportBox N
      · exfalso
        apply ha
        simp only [startBox, mem_Icc]
        simp only [supportBox, mem_Icc] at hiB
        simp only [mem_Ico] at hi
        omega
      · exact hx i hiB
    simp [hz]

/-- The discrete energy of the centered cumulative discrepancy, written with
the accepted `intervalEnergy` at every lag. -/
theorem hHalfEnergy_cumulativeDiscrepancy_eq {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0) :
    hHalfEnergy (cumulativeDiscrepancy x N) =
      ∑' h : ℕ, 1 / (h : ℝ) ^ 2 * intervalEnergy N h x := by
  unfold hHalfEnergy
  apply tsum_congr
  intro h
  rw [← tsum_intervalSum_sq_eq_intervalEnergy hx h]
  congr 1
  apply tsum_congr
  intro a
  rw [intervalSum_eq_cumulativeDiscrepancy_diff]

/-- The inverse-square coefficient is dominated by the hook coefficient at
every lag `h ≥ 2`. -/
theorem one_div_sq_le_hookCoeff {h : ℕ} (hh : 2 ≤ h) :
    1 / (h : ℝ) ^ 2 ≤ hookCoeff h := by
  have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hpos : (0 : ℝ) < (h : ℝ) := by linarith
  have hden : (0 : ℝ) < (h : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((h : ℝ) - 1)]
  have hy : 0 < ((h : ℝ) ^ 2 - 1) / (h : ℝ) ^ 2 := div_pos hden (sq_pos_of_pos hpos)
  have H := Real.log_le_sub_one_of_pos hy
  have hinv : Real.log (((h : ℝ) ^ 2 - 1) / (h : ℝ) ^ 2) = -hookCoeff h := by
    rw [show ((h : ℝ) ^ 2 - 1) / (h : ℝ) ^ 2 =
      ((h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1))⁻¹ by
        field_simp [ne_of_gt hpos, ne_of_gt hden]]
    rw [Real.log_inv]
    rfl
  have hcalc : ((h : ℝ) ^ 2 - 1) / (h : ℝ) ^ 2 - 1 = -1 / (h : ℝ) ^ 2 := by
    field_simp [ne_of_gt hpos]
    ring
  rw [hinv, hcalc] at H
  have H' := neg_le_neg H
  simp only [neg_neg, neg_div, one_div] at H'
  simpa only [one_div] using H'

/-- Summability of the inverse-square weighted interval energies. -/
theorem summable_inverseSquare_intervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    Summable (fun h : ℕ => 1 / (h : ℝ) ^ 2 * intervalEnergy N h x) := by
  have hu : ∀ j ∉ supportBox N, cumulativeDiscrepancy x N j = 0 :=
    fun j hj => cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum hj
  have H := summable_hHalfEnergy_terms (supportBox N) (cumulativeDiscrepancy x N) hu
  apply H.congr
  intro h
  rw [← tsum_intervalSum_sq_eq_intervalEnergy hx h]
  congr 1
  apply tsum_congr
  intro a
  rw [intervalSum_eq_cumulativeDiscrepancy_diff]

/-- The inverse-square energy is bounded by the lag-one term plus the full
hook-coefficient interval energy. -/
theorem inverseSquare_intervalEnergy_le {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    (∑' h : ℕ, 1 / (h : ℝ) ^ 2 * intervalEnergy N h x) ≤
      intervalEnergy N 1 x + totalIntervalEnergy N x := by
  let a : ℕ → ℝ := fun h => 1 / (h : ℝ) ^ 2 * intervalEnergy N h x
  let c : ℕ → ℝ := fun h => if h = 1 then 0 else a h
  have ha := summable_inverseSquare_intervalEnergy hx hsum
  have hc : Summable c := by
    apply Summable.of_nonneg_of_le (f := a)
    · intro h
      dsimp [c]
      split_ifs
      · positivity
      · exact mul_nonneg (by positivity) (intervalEnergy_nonneg _ _ _)
    · intro h
      dsimp [c]
      split_ifs with hh
      · exact mul_nonneg (by positivity) (intervalEnergy_nonneg _ _ _)
      · exact le_rfl
    · exact ha
  have hb := summable_bulkEnergyTerm hx hsum
  have hcomp : (∑' h : ℕ, c h) ≤ totalIntervalEnergy N x := by
    unfold totalIntervalEnergy
    apply Summable.tsum_le_tsum _ hc hb
    intro h
    by_cases hh1 : h = 1
    · subst h
      simp [c, bulkEnergyTerm]
    · by_cases hh2 : 2 ≤ h
      · dsimp [c, bulkEnergyTerm]
        simp only [hh1, hh2, if_false, if_true]
        exact mul_le_mul_of_nonneg_right (one_div_sq_le_hookCoeff hh2)
          (intervalEnergy_nonneg _ _ _)
      · have h0 : h = 0 := by omega
        subst h
        simp [c, a, bulkEnergyTerm]
  calc
    (∑' h : ℕ, 1 / (h : ℝ) ^ 2 * intervalEnergy N h x) =
        a 1 + ∑' h : ℕ, if h = 1 then 0 else a h := by
      exact ha.tsum_eq_add_tsum_ite 1
    _ = intervalEnergy N 1 x + ∑' h : ℕ, c h := by simp [a, c]
    _ ≤ intervalEnergy N 1 x + totalIntervalEnergy N x := by linarith [hcomp]

/-- **Height estimate in the accepted interval-energy normalization.** -/
theorem abs_cumulativeDiscrepancy_le {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) (j : ℤ) :
    |cumulativeDiscrepancy x N j| ≤ Real.pi⁻¹ *
      √(intervalEnergy N 1 x + totalIntervalEnergy N x) *
        √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) := by
  have hu : ∀ i ∉ supportBox N, cumulativeDiscrepancy x N i = 0 :=
    fun i hi => cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum hi
  have henergy : hHalfEnergy (cumulativeDiscrepancy x N) ≤
      intervalEnergy N 1 x + totalIntervalEnergy N x := by
    rw [hHalfEnergy_cumulativeDiscrepancy_eq hx]
    exact inverseSquare_intervalEnergy_le hx hsum
  have hbase : cumulativeDiscrepancy x N (-(N : ℤ) - 1) = 0 := by
    simp [cumulativeDiscrepancy]
  have hlog : 0 ≤ 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  by_cases hj : j ∈ supportBox N
  · have H := abs_apply_le_of_dist (supportBox N) (cumulativeDiscrepancy x N) hu
      j (-(N : ℤ) - 1) ((2 * N + 1 : ℕ) : ℤ) (by omega) (by
        simp only [supportBox, mem_Icc] at hj
        rw [abs_le]
        constructor <;> omega) hbase
    have hsqrt : √(hHalfEnergy (cumulativeDiscrepancy x N)) ≤
        √(intervalEnergy N 1 x + totalIntervalEnergy N x) := Real.sqrt_le_sqrt henergy
    have hmul : (Real.pi⁻¹ * √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)))) *
        √(hHalfEnergy (cumulativeDiscrepancy x N)) ≤
        (Real.pi⁻¹ * √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)))) *
          √(intervalEnergy N 1 x + totalIntervalEnergy N x) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    calc
      |cumulativeDiscrepancy x N j| ≤ Real.pi⁻¹ * √(hHalfEnergy (cumulativeDiscrepancy x N)) *
          √(1 + 8 * Real.log (Real.pi * (((2 * N + 1 : ℕ) : ℤ) : ℝ))) := H
      _ ≤ Real.pi⁻¹ * √(intervalEnergy N 1 x + totalIntervalEnergy N x) *
          √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm, Int.cast_natCast] using hmul
  · rw [hu j hj, abs_zero]
    positivity

end LargestTypicalDegrees
