import ArcsineRoundedYoungDiagram

/-!
# Support-box invariance of interval energy
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- Enlarging a support box does not change any fixed-lag interval energy. -/
theorem intervalEnergy_eq_of_le {N M : ℕ} (hNM : N ≤ M)
    {x : ℤ → ℝ} (hx : ∀ i ∉ supportBox N, x i = 0) (h : ℕ) :
    intervalEnergy N h x = intervalEnergy M h x := by
  have hsub : startBox N h ⊆ startBox M h := by
    intro a ha
    have hNM' : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast hNM
    simp only [startBox, Finset.mem_Icc] at ha ⊢
    omega
  unfold intervalEnergy
  apply Finset.sum_subset hsub
  intro a haM haN
  have hz : intervalSum x a h = 0 := by
    unfold intervalSum
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hxi
    have hiN : i ∈ supportBox N := by
      by_contra hiN
      exact hxi (hx i hiN)
    have haN' : a ∈ startBox N h := by
      have hNM' : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast hNM
      simp only [startBox, Finset.mem_Icc] at haM ⊢
      simp only [Finset.mem_Ico] at hi
      simp only [supportBox, Finset.mem_Icc] at hiN
      omega
    exact haN haN'
  rw [hz]
  norm_num

/-- The full infinite interval energy is invariant under support-box
enlargement. -/
theorem totalIntervalEnergy_eq_of_le {N M : ℕ} (hNM : N ≤ M)
    {x : ℤ → ℝ} (hx : ∀ i ∉ supportBox N, x i = 0) :
    totalIntervalEnergy N x = totalIntervalEnergy M x := by
  unfold totalIntervalEnergy
  apply tsum_congr
  intro h
  by_cases hh : 2 ≤ h
  · simp [bulkEnergyTerm, hh, intervalEnergy_eq_of_le hNM hx h]
  · simp [bulkEnergyTerm, hh]

end LargestTypicalDegrees
