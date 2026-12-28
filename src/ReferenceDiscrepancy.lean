import Discrepancy

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Exact telescoping of a length-`h` shift over a range of length at least
`h`: only the first and last `h` terms remain. -/
theorem sum_range_shift_sub {p : ℕ → ℝ} {h n : ℕ} (hhn : h ≤ n) :
    (∑ a ∈ Finset.range n, (p a - p (a + h))) =
      (∑ a ∈ Finset.range h, p a) - ∑ a ∈ Finset.range h, p (n + a) := by
  have h1 : (∑ a ∈ Finset.range n, p a) =
      (∑ a ∈ Finset.range h, p a) + ∑ a ∈ Finset.range (n - h), p (h + a) := by
    have he := Finset.sum_range_add p h (n - h)
    rw [Nat.add_sub_of_le hhn] at he
    exact he
  have h2 : (∑ a ∈ Finset.range n, p (a + h)) =
      (∑ a ∈ Finset.range (n - h), p (h + a)) + ∑ a ∈ Finset.range h, p (n + a) := by
    have he := Finset.sum_range_add (fun a => p (a + h)) (n - h) h
    rw [Nat.sub_add_cancel hhn] at he
    calc
      (∑ a ∈ Finset.range n, p (a + h)) =
          (∑ a ∈ Finset.range (n - h), p (a + h)) +
            ∑ a ∈ Finset.range h, p ((n - h) + a + h) := he
      _ = (∑ a ∈ Finset.range (n - h), p (h + a)) +
            ∑ a ∈ Finset.range h, p (n + a) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          rw [add_comm a h]
        · apply Finset.sum_congr rfl
          intro a ha
          congr 1
          omega
  rw [Finset.sum_sub_distrib, h1, h2]
  ring

/-- For a nonnegative antitone profile, a shifted difference sum over a
sufficiently long finite range is at most `h * p 0`. -/
theorem sum_range_shift_sub_le {p : ℕ → ℝ} (hp : Antitone p) (hp0 : ∀ a, 0 ≤ p a)
    {h n : ℕ} (hhn : h ≤ n) :
    (∑ a ∈ Finset.range n, (p a - p (a + h))) ≤ (h : ℝ) * p 0 := by
  rw [sum_range_shift_sub hhn]
  have htail : 0 ≤ ∑ a ∈ Finset.range h, p (n + a) := by
    apply Finset.sum_nonneg
    intro a ha
    exact hp0 _
  have hhead : (∑ a ∈ Finset.range h, p a) ≤ (h : ℝ) * p 0 := by
    calc
      (∑ a ∈ Finset.range h, p a) ≤ (Finset.range h).card • p 0 := by
        apply Finset.sum_le_card_nsmul
        intro a ha
        exact hp (Nat.zero_le a)
      _ = (h : ℝ) * p 0 := by rw [nsmul_eq_mul, Finset.card_range]
  linarith

/-- Pointwise comparison of a window mean with its endpoint approximation. -/
theorem abs_roundingQ_window_sub_le {p : ℕ → ℝ} {m : ℕ → ℝ} {h : ℕ} (a : ℕ)
    (hm : (h : ℝ) * p (a + h) ≤ m a ∧ m a ≤ (h : ℝ) * p a) :
    |roundingQ (m a) - roundingQ ((h : ℝ) * p a)| ≤ (h : ℝ) * (p a - p (a + h)) := by
  calc
    |roundingQ (m a) - roundingQ ((h : ℝ) * p a)| ≤ |m a - (h : ℝ) * p a| :=
      roundingQ_lipschitz _ _
    _ = (h : ℝ) * p a - m a := by rw [abs_of_nonpos (sub_nonpos.2 hm.2), neg_sub]
    _ ≤ (h : ℝ) * (p a - p (a + h)) := by linarith [hm.1]

/-- Finite-range form of the `h²` reference-discrepancy estimate in equation
(4.4). -/
theorem sum_abs_roundingQ_window_sub_le_sq {p : ℕ → ℝ} (hp : Antitone p)
    (hpnonneg : ∀ a, 0 ≤ p a) (hp0 : p 0 ≤ 1) {m : ℕ → ℝ} {h n : ℕ}
    (hhn : h ≤ n)
    (hm : ∀ a < n, (h : ℝ) * p (a + h) ≤ m a ∧ m a ≤ (h : ℝ) * p a) :
    (∑ a ∈ Finset.range n, |roundingQ (m a) - roundingQ ((h : ℝ) * p a)|) ≤
      (h : ℝ) ^ 2 := by
  calc
    (∑ a ∈ Finset.range n, |roundingQ (m a) - roundingQ ((h : ℝ) * p a)|) ≤
        ∑ a ∈ Finset.range n, (h : ℝ) * (p a - p (a + h)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact abs_roundingQ_window_sub_le a (hm a (Finset.mem_range.1 ha))
    _ = (h : ℝ) * ∑ a ∈ Finset.range n, (p a - p (a + h)) := by
      rw [Finset.mul_sum]
    _ ≤ (h : ℝ) * ((h : ℝ) * p 0) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
      exact sum_range_shift_sub_le hp hpnonneg hhn
    _ ≤ (h : ℝ) ^ 2 := by
      have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith

end LargestTypicalDegrees
