import LinearDiscrepancy

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- A length-`h` forward window sum of a sequence. -/
noncomputable def windowSum (h : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ r ∈ Finset.range h, v (i + r)

/-- A finite weighted sum of window sums, as in the coefficient `b_i` of the
linear discrepancy term. -/
noncomputable def weightedWindowSum (c : ℕ → ℝ) (lags : Finset ℕ)
    (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ h ∈ lags, c h * windowSum h v i

/-- First differences of a window sum are controlled by the corresponding
first differences in every shift. -/
theorem abs_windowSum_sub_le (h : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    |windowSum h v (i + 1) - windowSum h v i| ≤
      ∑ r ∈ Finset.range h, |v (i + 1 + r) - v (i + r)| := by
  rw [windowSum, windowSum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Total variation of a length-`h` window sum, assuming a uniform bound for
each shifted variation segment. -/
theorem sum_range_abs_windowSum_sub_le {h n : ℕ} (v : ℕ → ℝ) (K : ℝ)
    (hV : ∀ r < h, (∑ i ∈ Finset.range n, |v (i + 1 + r) - v (i + r)|) ≤ K) :
    (∑ i ∈ Finset.range n, |windowSum h v (i + 1) - windowSum h v i|) ≤
      (h : ℝ) * K := by
  calc
    (∑ i ∈ Finset.range n, |windowSum h v (i + 1) - windowSum h v i|) ≤
        ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range h, |v (i + 1 + r) - v (i + r)| := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_windowSum_sub_le h v i
    _ = ∑ r ∈ Finset.range h, ∑ i ∈ Finset.range n, |v (i + 1 + r) - v (i + r)| :=
      Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range h, K := by
      apply Finset.sum_le_sum
      intro r hr
      exact hV r (Finset.mem_range.1 hr)
    _ = (h : ℝ) * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Each shift of the sawtooth coefficient has variation at most `4h`, so its
length-`h` window sum has variation at most `4h²`. -/
theorem sum_range_abs_windowSum_roundingS_le {h : ℕ} (m : ℕ → ℝ) (hm : Antitone m)
    (hm0 : m 0 ≤ (h : ℝ)) (hmnonneg : ∀ a, 0 ≤ m a) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      |windowSum h (fun a => roundingS (m a)) (i + 1) -
        windowSum h (fun a => roundingS (m a)) i|) ≤ 4 * (h : ℝ) ^ 2 := by
  have hV : ∀ r < h, (∑ i ∈ Finset.range n,
      |roundingS (m (i + 1 + r)) - roundingS (m (i + r))|) ≤ 4 * (h : ℝ) := by
    intro r hr
    let mr : ℕ → ℝ := fun a => m (a + r)
    have hmr : Antitone mr := by
      intro a b hab
      exact hm (Nat.add_le_add_right hab r)
    have hmr0 : mr 0 ≤ (h : ℝ) := by
      simpa only [mr, Nat.zero_add] using (hm (Nat.zero_le r)).trans hm0
    have hmrnonneg : ∀ a, 0 ≤ mr a := fun a => hmnonneg _
    have hv := sum_range_abs_roundingS_shift_le_four_mul mr hmr n h hmr0 (hmrnonneg n)
    simpa only [mr] using hv
  calc
    (∑ i ∈ Finset.range n,
      |windowSum h (fun a => roundingS (m a)) (i + 1) -
        windowSum h (fun a => roundingS (m a)) i|) ≤
        (h : ℝ) * (4 * (h : ℝ)) := by
      apply sum_range_abs_windowSum_sub_le _ (4 * (h : ℝ))
      exact hV
    _ = 4 * (h : ℝ) ^ 2 := by ring

/-- Total variation of a weighted sum is bounded by the weighted variations. -/
theorem sum_range_abs_weightedWindowSum_sub_le {n : ℕ}
    (c : ℕ → ℝ) (lags : Finset ℕ) (B : ℕ → ℕ → ℝ) (K : ℕ → ℝ) (hc : ∀ h ∈ lags, 0 ≤ c h)
    (hV : ∀ h ∈ lags, (∑ i ∈ Finset.range n, |B h (i + 1) - B h i|) ≤ K h) :
    (∑ i ∈ Finset.range n,
      |(∑ h ∈ lags, c h * B h (i + 1)) - ∑ h ∈ lags, c h * B h i|) ≤
      ∑ h ∈ lags, c h * K h := by
  have hpoint (i : ℕ) :
      |(∑ h ∈ lags, c h * B h (i + 1)) - ∑ h ∈ lags, c h * B h i| ≤
        ∑ h ∈ lags, c h * |B h (i + 1) - B h i| := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      |∑ h ∈ lags, c h * (B h (i + 1) - B h i)| ≤
          ∑ h ∈ lags, |c h * (B h (i + 1) - B h i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h ∈ lags, c h * |B h (i + 1) - B h i| := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [abs_mul, abs_of_nonneg (hc h hh)]
  calc
    (∑ i ∈ Finset.range n,
      |(∑ h ∈ lags, c h * B h (i + 1)) - ∑ h ∈ lags, c h * B h i|) ≤
        ∑ i ∈ Finset.range n, ∑ h ∈ lags, c h * |B h (i + 1) - B h i| := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint i
    _ = ∑ h ∈ lags, c h * ∑ i ∈ Finset.range n, |B h (i + 1) - B h i| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mul_sum]
    _ ≤ ∑ h ∈ lags, c h * K h := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (hV h hh) (hc h hh)

/-- Explicit finite coefficient-variation estimate. With the paper's weights
`c_h`, the total variation through lag `J` is at most `8J` (before any fixed
cutoff-boundary contribution). -/
theorem sum_range_abs_weightedWindowSum_roundingS_le_eight_mul
    (m : ℕ → ℕ → ℝ) (hm : ∀ h, Antitone (m h))
    (hm0 : ∀ h, m h 0 ≤ (h : ℝ)) (hmnonneg : ∀ h a, 0 ≤ m h a) (n J : ℕ) :
    (∑ i ∈ Finset.range n,
      |(∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          windowSum h (fun a => roundingS (m h a)) (i + 1)) -
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          windowSum h (fun a => roundingS (m h a)) i|) ≤
      8 * (J : ℝ) := by
  let B : ℕ → ℕ → ℝ := fun h i => windowSum h (fun a => roundingS (m h a)) i
  have hV : ∀ h ∈ Finset.Icc 2 J,
      (∑ i ∈ Finset.range n, |B h (i + 1) - B h i|) ≤ 4 * (h : ℝ) ^ 2 := by
    intro h hh
    exact sum_range_abs_windowSum_roundingS_le (m h) (hm h) (hm0 h) (hmnonneg h) n
  have hv := sum_range_abs_weightedWindowSum_sub_le hookCoeff (Finset.Icc 2 J) B
    (fun h => 4 * (h : ℝ) ^ 2) (fun h hh => hookCoeff_nonneg_all h) hV
  change (∑ i ∈ Finset.range n,
    |(∑ h ∈ Finset.Icc 2 J, hookCoeff h * B h (i + 1)) -
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h * B h i|) ≤ 8 * (J : ℝ)
  calc
    (∑ i ∈ Finset.range n,
      |(∑ h ∈ Finset.Icc 2 J, hookCoeff h * B h (i + 1)) -
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h * B h i|) ≤
        ∑ h ∈ Finset.Icc 2 J, hookCoeff h * (4 * (h : ℝ) ^ 2) := hv
    _ ≤ ∑ h ∈ Finset.Icc 2 J, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      have hh2 : 2 ≤ h := (Finset.mem_Icc.1 hh).1
      have hhpos : (0 : ℝ) < (h : ℝ) ^ 2 := by
        positivity
      have hc := hookCoeff_le_two_div_sq h
      have hmul : (h : ℝ) ^ 2 * hookCoeff h ≤ 2 := by
        calc
          (h : ℝ) ^ 2 * hookCoeff h ≤ (h : ℝ) ^ 2 * (2 / (h : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hc hhpos.le
          _ = 2 := by field_simp
      nlinarith
    _ = 8 * (Finset.Icc 2 J).card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 8 * (J : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
      have hc : (Finset.Icc 2 J).card = J + 1 - 2 := Nat.card_Icc 2 J
      have hc' : (Finset.Icc 2 J).card ≤ J := by omega
      exact_mod_cast hc' 

/-- The bounded-height linear-discrepancy estimate, with an explicit constant:
the absolute value is at most `8 * B * J`. For the rounding partition `B = 1`,
this is the `O(J)` assertion in Lemma 4.3(2). -/
theorem abs_weightedWindow_linearDiscrepancy_le_eight_mul
    (m : ℕ → ℕ → ℝ) (hm : ∀ h, Antitone (m h))
    (hm0 : ∀ h, m h 0 ≤ (h : ℝ)) (hmnonneg : ∀ h a, 0 ≤ m h a)
    (U : ℕ → ℝ) (n J : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hU0 : U 0 = 0) (hUn : U n = 0) (hU : ∀ i, |U i| ≤ B) :
    |∑ i ∈ Finset.range n,
      (∑ h ∈ Finset.Icc 2 J, hookCoeff h * windowSum h (fun a => roundingS (m h a)) i) *
        (U (i + 1) - U i)| ≤ 8 * B * (J : ℝ) := by
  let b : ℕ → ℝ := fun i =>
    ∑ h ∈ Finset.Icc 2 J, hookCoeff h * windowSum h (fun a => roundingS (m h a)) i
  have hAbel := abs_sum_range_mul_sub_le b U n B hU0 hUn hU
  have hv := sum_range_abs_weightedWindowSum_roundingS_le_eight_mul
    m hm hm0 hmnonneg (n - 1) J
  change |∑ i ∈ Finset.range n, b i * (U (i + 1) - U i)| ≤ 8 * B * (J : ℝ)
  calc
    |∑ i ∈ Finset.range n, b i * (U (i + 1) - U i)| ≤
        B * ∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i| := hAbel
    _ ≤ B * (8 * (J : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact hv
    _ = 8 * B * (J : ℝ) := by ring

end LargestTypicalDegrees
