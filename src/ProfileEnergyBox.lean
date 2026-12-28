import HookEnergyExpansion

/-!
# Invariance of vacuum-reference profile energy under box enlargement
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Enlarging a symmetric box does not change the particle--hole interaction
of a profile equal to the vacuum outside the smaller box. -/
theorem lowerInteraction_cellBox_eq_of_le {R N : ℕ} (hRN : R ≤ N) (rho : ℤ → ℝ)
    (hrho : ∀ i, i ∉ cellBox R → rho i = vacuumProfile i) :
    lowerInteraction (cellBox N) (fun i j => rho i * (1 - rho j) * logDist i j) =
      lowerInteraction (cellBox R) (fun i j => rho i * (1 - rho j) * logDist i j) := by
  have hsub : cellBox R ⊆ cellBox N := by
    intro i hi
    simp only [cellBox, mem_Icc] at hi ⊢
    omega
  simp only [lowerInteraction, ← Finset.sum_product']
  symm
  apply Finset.sum_subset (Finset.product_subset_product hsub hsub)
  rintro ⟨i, j⟩ hpN hpR
  simp only [Finset.mem_product] at hpN hpR
  by_cases hij : j < i
  · simp only [hij, if_true]
    by_cases hi : i ∈ cellBox R
    · have hj : j ∉ cellBox R := by
        intro hj
        exact hpR ⟨hi, hj⟩
      have hj0 : j < 0 := by
        by_contra! hj0
        have hjR : (R : ℤ) < j := by
          simp only [cellBox, mem_Icc, not_and_or, not_le] at hj
          rcases hj with hj | hj
          · omega
          · exact hj
        have hiR : i ≤ (R : ℤ) := by
          have hi' := hi
          simp only [cellBox, mem_Icc] at hi'
          exact hi'.2
        omega
      rw [hrho j hj]
      simp [vacuumProfile, hj0]
    · rw [hrho i hi]
      by_cases hi0 : 0 ≤ i
      · simp [vacuumProfile, hi0]
      · have hi0' : i < 0 := by omega
        have hj : j ∉ cellBox R := by
          intro hj
          have hiR : i < -(R : ℤ) := by
            simp only [cellBox, mem_Icc, not_and_or, not_le] at hi
            rcases hi with hi | hi
            · exact hi
            · omega
          have hjR : -(R : ℤ) ≤ j := by
            have hj' := hj
            simp only [cellBox, mem_Icc] at hj'
            exact hj'.1
          omega
        rw [hrho j hj]
        have hj0 : j < 0 := by omega
        simp [vacuumProfile, hj0]
  · simp [hij]

/-- The finite profile energy is independent of the box once the box contains
all deviations of the reference profile from the vacuum. -/
theorem profileEnergy_cellBox_eq_of_le {R N : ℕ} (hRN : R ≤ N) (t : ℝ) (rho : ℤ → ℝ)
    (hrho : ∀ i, i ∉ cellBox R → rho i = vacuumProfile i) :
    profileEnergy (cellBox N) t rho = profileEnergy (cellBox R) t rho := by
  have hsub : cellBox R ⊆ cellBox N := by
    intro i hi
    simp only [cellBox, mem_Icc] at hi ⊢
    omega
  have hlin : (∑ i ∈ cellBox N, ((i : ℝ) + 1 / 2) * (rho i - vacuumProfile i)) =
      ∑ i ∈ cellBox R, ((i : ℝ) + 1 / 2) * (rho i - vacuumProfile i) := by
    symm
    apply Finset.sum_subset hsub
    intro i hiN hiR
    rw [hrho i hiR]
    ring
  rw [profileEnergy_eq_particleHole, profileEnergy_eq_particleHole, hlin,
    lowerInteraction_cellBox_eq_of_le hRN rho hrho]

end LargestTypicalDegrees
