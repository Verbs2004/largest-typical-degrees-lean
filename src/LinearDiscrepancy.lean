import Discrepancy

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Abel summation for differences of a cumulative discrepancy, with zero
boundary values. -/
theorem sum_range_mul_sub_apply_eq (b U : ℕ → ℝ) (n : ℕ)
    (hU0 : U 0 = 0) (hUn : U n = 0) :
    (∑ i ∈ Finset.range n, b i * (U (i + 1) - U i)) =
      -∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * U (i + 1) := by
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, (U (i + 1) - U i)) = U k := by
    rw [Finset.sum_range_sub, hU0, sub_zero]
  have hb := Finset.sum_range_by_parts b (fun i => U (i + 1) - U i) n
  simp only [smul_eq_mul] at hb
  rw [hb]
  rw [hsum n, hUn, mul_zero, zero_sub]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsum]

/-- The bounded-height, finite-total-variation estimate used for the linear
part of Lemma 4.3. -/
theorem abs_sum_range_mul_sub_le (b U : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hU0 : U 0 = 0) (hUn : U n = 0) (hU : ∀ i, |U i| ≤ B) :
    |∑ i ∈ Finset.range n, b i * (U (i + 1) - U i)| ≤
      B * ∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i| := by
  rw [sum_range_mul_sub_apply_eq b U n hU0 hUn, abs_neg]
  calc
    |∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * U (i + 1)| ≤
        ∑ i ∈ Finset.range (n - 1), |(b (i + 1) - b i) * U (i + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n - 1), B * |b (i + 1) - b i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        |b (i + 1) - b i| * |U (i + 1)| ≤ |b (i + 1) - b i| * B :=
          mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _)
        _ = B * |b (i + 1) - b i| := by ring
    _ = B * ∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i| := by rw [Finset.mul_sum]

/-- The fractional sawtooth coefficient can be written using the floor, which
splits its variation into continuous and jump parts. -/
theorem roundingS_eq_linear_add_floor (m : ℝ) :
    roundingS m = (1 - 2 * m) + 2 * (⌊m⌋ : ℝ) := by
  simp only [roundingS, Int.fract]
  ring

/-- Pointwise variation bound for the Sturmian linear coefficient. -/
theorem abs_roundingS_sub_le (m n : ℝ) :
    |roundingS m - roundingS n| ≤
      2 * |m - n| + 2 * |(⌊m⌋ : ℝ) - (⌊n⌋ : ℝ)| := by
  rw [roundingS_eq_linear_add_floor, roundingS_eq_linear_add_floor]
  have heq : ((1 - 2 * m) + 2 * (⌊m⌋ : ℝ)) -
      ((1 - 2 * n) + 2 * (⌊n⌋ : ℝ)) =
      ((1 - 2 * m) - (1 - 2 * n)) +
        (2 * (⌊m⌋ : ℝ) - 2 * (⌊n⌋ : ℝ)) := by ring
  rw [heq]
  calc
    |((1 - 2 * m) - (1 - 2 * n)) +
        (2 * (⌊m⌋ : ℝ) - 2 * (⌊n⌋ : ℝ))| ≤
      |(1 - 2 * m) - (1 - 2 * n)| +
        |2 * (⌊m⌋ : ℝ) - 2 * (⌊n⌋ : ℝ)| := abs_add_le _ _
    _ = 2 * |m - n| + 2 * |(⌊m⌋ : ℝ) - (⌊n⌋ : ℝ)| := by
      have h1 : (1 - 2 * m) - (1 - 2 * n) = -2 * (m - n) := by ring
      have h2 : 2 * (⌊m⌋ : ℝ) - 2 * (⌊n⌋ : ℝ) =
          2 * ((⌊m⌋ : ℝ) - (⌊n⌋ : ℝ)) := by ring
      rw [h1, h2, abs_mul, abs_mul]
      norm_num

/-- Total variation of one-sided differences of an antitone sequence. -/
theorem sum_range_abs_shift_sub_of_antitone {f : ℕ → ℝ} (hf : Antitone f) (n : ℕ) :
    (∑ i ∈ Finset.range n, |f (i + 1) - f i|) = f 0 - f n := by
  calc
    (∑ i ∈ Finset.range n, |f (i + 1) - f i|) =
        ∑ i ∈ Finset.range n, (f i - f (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_nonpos (sub_nonpos.2 (hf (Nat.le_succ i))), neg_sub]
    _ = f 0 - f n := Finset.sum_range_sub' f n

/-- The `4h`-type total-variation estimate for `s(m_a)` when the window
means decrease. The final expression is at most `4h` whenever both `m` and
its floor decrease from at most `h` to at least `0`. -/
theorem sum_range_abs_roundingS_shift_le (m : ℕ → ℝ) (hm : Antitone m) (n : ℕ) :
    (∑ i ∈ Finset.range n, |roundingS (m (i + 1)) - roundingS (m i)|) ≤
      2 * ((m 0 - m n) + ((⌊m 0⌋ : ℝ) - (⌊m n⌋ : ℝ))) := by
  let F : ℕ → ℝ := fun i => (⌊m i⌋ : ℝ)
  have hF : Antitone F := by
    intro i j hij
    change (⌊m j⌋ : ℝ) ≤ (⌊m i⌋ : ℝ)
    exact_mod_cast Int.floor_le_floor (hm hij)
  calc
    (∑ i ∈ Finset.range n, |roundingS (m (i + 1)) - roundingS (m i)|) ≤
        ∑ i ∈ Finset.range n, (2 * |m (i + 1) - m i| +
          2 * |F (i + 1) - F i|) := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_roundingS_sub_le _ _
    _ = 2 * (∑ i ∈ Finset.range n, |m (i + 1) - m i|) +
          2 * (∑ i ∈ Finset.range n, |F (i + 1) - F i|) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * (m 0 - m n) + 2 * (F 0 - F n) := by
      rw [sum_range_abs_shift_sub_of_antitone hm,
        sum_range_abs_shift_sub_of_antitone hF]
    _ = 2 * ((m 0 - m n) + ((⌊m 0⌋ : ℝ) - (⌊m n⌋ : ℝ))) := by
      dsimp [F]
      ring

/-- Under the endpoint bounds from the paper, the variation is at most `4h`. -/
theorem sum_range_abs_roundingS_shift_le_four_mul (m : ℕ → ℝ) (hm : Antitone m)
    (n h : ℕ) (hm0 : m 0 ≤ (h : ℝ)) (hmn : 0 ≤ m n) :
    (∑ i ∈ Finset.range n, |roundingS (m (i + 1)) - roundingS (m i)|) ≤
      4 * (h : ℝ) := by
  have hf0 : (⌊m 0⌋ : ℝ) ≤ (h : ℝ) := (Int.floor_le _).trans hm0
  have hfn : (0 : ℝ) ≤ (⌊m n⌋ : ℝ) := by
    have hz : (0 : ℤ) ≤ ⌊m n⌋ := Int.floor_nonneg.2 hmn
    exact_mod_cast hz
  have hv := sum_range_abs_roundingS_shift_le m hm n
  linarith

end LargestTypicalDegrees
