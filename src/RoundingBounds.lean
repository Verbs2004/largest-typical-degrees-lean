/- Conditional estimates for adjacent-integer randomized rounding. -/
import FarField
import NearWindowChange

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The conditional expectation of `log |i-Z|` when `Z` is the mean-preserving
randomized rounding of `x` to its two adjacent integers. -/
noncomputable def roundedLogDistance (i : ℤ) (x : ℝ) : ℝ :=
  (1 - Int.fract x) * Real.log |(i : ℝ) - (⌊x⌋ : ℝ)| +
    Int.fract x * Real.log |(i : ℝ) - ((⌊x⌋ + 1 : ℤ) : ℝ)|

/-- The logarithm of the distance between two integer sites is nonnegative,
with Mathlib's convention `log 0 = 0`. -/
theorem log_intDistance_nonneg (i z : ℤ) : 0 ≤ Real.log |(i : ℝ) - (z : ℝ)| := by
  by_cases h : i = z
  · subst z
    simp
  · apply Real.log_nonneg
    have hz : 1 ≤ |i - z| := Int.one_le_abs (sub_ne_zero.mpr h)
    have hzR : (1 : ℝ) ≤ ((|i - z| : ℤ) : ℝ) := by exact_mod_cast hz
    simpa only [Int.cast_abs, Int.cast_sub] using hzR

/-- The rounded logarithmic potential is nonnegative at every real point. -/
theorem roundedLogDistance_nonneg (i : ℤ) (x : ℝ) : 0 ≤ roundedLogDistance i x := by
  unfold roundedLogDistance
  have hr0 := Int.fract_nonneg x
  have hr1 := (Int.fract_lt_one x).le
  exact add_nonneg
    (mul_nonneg (by linarith) (log_intDistance_nonneg i ⌊x⌋))
    (mul_nonneg hr0 (log_intDistance_nonneg i (⌊x⌋ + 1)))

/-- A unit rounding displacement changes an integer log-distance by at most
`log 3` in the near field. -/
theorem log_intDistance_le_log_three_of_near {i z : ℤ} {x : ℝ}
    (hi : |(i : ℝ) - x| ≤ 2) (hz : |(z : ℝ) - x| ≤ 1) :
    Real.log |(i : ℝ) - (z : ℝ)| ≤ Real.log 3 := by
  have hd : |(i : ℝ) - (z : ℝ)| ≤ 3 := by
    calc
      _ ≤ |(i : ℝ) - x| + |x - (z : ℝ)| := abs_sub_le _ _ _
      _ = |(i : ℝ) - x| + |(z : ℝ) - x| := by rw [abs_sub_comm x]
      _ ≤ 3 := by linarith
  by_cases h : i = z
  · subst z
    simp only [sub_self, abs_zero, Real.log_zero]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  · apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h))) hd

/-- Conditional near-field control of the rounded logarithmic potential. -/
theorem roundedLogDistance_le_log_three_of_near {i : ℤ} {x : ℝ}
    (hi : |(i : ℝ) - x| ≤ 2) : roundedLogDistance i x ≤ Real.log 3 := by
  have hr0 := Int.fract_nonneg x
  have hr1 := (Int.fract_lt_one x).le
  have hfloor : ((⌊x⌋ : ℝ) - x) ≤ 0 := by linarith [Int.floor_le x]
  have hfloor1 : -(1 : ℝ) < (⌊x⌋ : ℝ) - x := by
    have := Int.lt_floor_add_one x
    linarith
  have hfs : |(⌊x⌋ : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hnext : |(((⌊x⌋ + 1 : ℤ) : ℝ) - x)| ≤ 1 := by
    rw [abs_le]
    push_cast
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  calc
    roundedLogDistance i x ≤
        (1 - Int.fract x) * Real.log 3 + Int.fract x * Real.log 3 := by
      unfold roundedLogDistance
      exact add_le_add
        (mul_le_mul_of_nonneg_left (log_intDistance_le_log_three_of_near hi hfs) (by linarith))
        (mul_le_mul_of_nonneg_left (log_intDistance_le_log_three_of_near hi hnext) hr0)
    _ = Real.log 3 := by ring

/-- The conditional far-field second-order error for randomized rounding. -/
theorem abs_roundedLogDistance_sub_log_le_two_div_sq {i : ℤ} {x : ℝ}
    (hy : 2 < |(i : ℝ) - x|) :
    |roundedLogDistance i x - Real.log (|(i : ℝ) - x|)| ≤ 2 / ((i : ℝ) - x) ^ 2 := by
  let r := Int.fract x
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  have hx : (⌊x⌋ : ℝ) + r = x := Int.floor_add_fract x
  by_cases hr : r = 0
  · have hfloor : (⌊x⌋ : ℝ) = x := by dsimp [r] at hr; linarith
    simp [roundedLogDistance, r, hr, hfloor]
    positivity
  · let w : Bool → ℝ := fun b => if b then r else 1 - r
    let δ : Bool → ℝ := fun b => if b then 1 - r else -r
    have hw : ∀ k ∈ (Finset.univ : Finset Bool), 0 ≤ w k := by
      intro k hk
      cases k <;> simp [w, hr0, hr1.le]
    have hsum : ∑ k ∈ (Finset.univ : Finset Bool), w k = 1 := by
      simp [w]
    have hmean : ∑ k ∈ (Finset.univ : Finset Bool), w k * δ k = 0 := by
      simp [w, δ]
      ring
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hδ : ∀ k ∈ (Finset.univ : Finset Bool), |δ k| < 1 := by
      intro k hk
      cases k
      · simp [δ, abs_of_nonneg hr0, hr1]
      · simp [δ, abs_of_nonneg (by linarith : 0 ≤ 1 - r), hrpos, hr1]
    have h := abs_weighted_log_roundingError_le_two_div_sq
      (Finset.univ : Finset Bool) w δ ((i : ℝ) - x) hw hsum hmean hy hδ
    have hfalse : (i : ℝ) - x - δ false = (i : ℝ) - (⌊x⌋ : ℝ) := by
      simp only [δ, Bool.false_eq_true, ↓reduceIte]
      dsimp [r] at hx ⊢
      linarith
    have htrue : (i : ℝ) - x - δ true = (i : ℝ) - ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      simp only [δ, ↓reduceIte]
      push_cast
      dsimp [r] at hx ⊢
      linarith
    have hrepr : (∑ k ∈ (Finset.univ : Finset Bool), w k *
        (Real.log |(i : ℝ) - x - δ k| - Real.log |(i : ℝ) - x|)) =
        roundedLogDistance i x - Real.log |(i : ℝ) - x| := by
      simp [w, hfalse, htrue]
      unfold roundedLogDistance
      dsimp [r]
      simp only [Real.log_abs]
      push_cast
      ring
    rw [hrepr] at h
    exact h

/-- At most five integer sites lie in a closed radius-two window. -/
theorem card_nearSites_le_five (S : Finset ℤ) (x : ℝ) :
    (S.filter (fun i : ℤ => |(i : ℝ) - x| ≤ 2)).card ≤ 5 := by
  let m := ⌊x⌋
  have hsub : S.filter (fun i : ℤ => |(i : ℝ) - x| ≤ 2) ⊆ Finset.Icc (m - 2) (m + 2) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [abs_le] at hi'
    rw [Finset.mem_Icc]
    have hm0 : (m : ℝ) ≤ x := Int.floor_le x
    have hm1 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
    constructor
    · have hR : ((m - 2 : ℤ) : ℝ) ≤ (i : ℝ) := by
        push_cast
        linarith [hi'.1]
      exact_mod_cast hR
    · have hR : (i : ℝ) < ((m + 3 : ℤ) : ℝ) := by
        push_cast
        linarith [hi'.2]
      have hZ : i < m + 3 := by exact_mod_cast hR
      omega
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hm : m + 2 + 1 - (m - 2) = 5 := by omega
  rw [hm] at hc
  simpa using hc

end LargestTypicalDegrees
