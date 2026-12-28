import HookCounts
import GeneralHookProbability

/-!
# General-lag local hook counts

The finite Maya count of hooks of length `k` is reindexed by the hole site.
At that site it is precisely the same translated-configuration event whose
probability is computed in `GeneralHookProbability`.
-/

noncomputable section

open Set Function Finset
open scoped BigOperators

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Translation of a bilateral configuration by an integer site. -/
def translateConfiguration (a : ℤ) (eta : ℤ → ℤ) : ℤ → ℤ := fun j => eta (a + j)

/-- The event defining a hook of length `k`, seen at its hole site in a genuine
Maya configuration, is exactly a hole--particle pair at distance `k`. -/
theorem translateConfiguration_eta_mem_hookEvent (μ : YoungDiagram) (k : ℕ) (a : ℤ) :
    translateConfiguration a (eta μ) ∈ hookEvent k ↔
      hole μ a ∧ particle μ (a + (k : ℤ)) := by
  simp [translateConfiguration, hookEvent, eta, hole]

/-- Hole sites of the Maya inversions of length `k`. -/
def mayaHookStarts (μ : YoungDiagram) (k : ℕ) : Finset ℤ := by
  classical
  exact (siteBox μ.card).filter fun a => hole μ a ∧ particle μ (a + (k : ℤ))

@[simp] theorem mem_mayaHookStarts {μ : YoungDiagram} {k : ℕ} {a : ℤ} :
    a ∈ mayaHookStarts μ k ↔
      a ∈ siteBox μ.card ∧ hole μ a ∧ particle μ (a + (k : ℤ)) := by
  classical simp [mayaHookStarts]

/-- At fixed lag, projecting an inversion to its hole site is bijective. -/
theorem card_mayaHookPairs_eq_card_starts (μ : YoungDiagram) (k : ℕ) :
    (mayaHookPairs μ k).card = (mayaHookStarts μ k).card := by
  classical
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨i, j⟩ hp
    have hp' := mem_mayaHookPairs.mp hp
    have hinv := (mem_inversionFinset_card (μ := μ) (i, j)).mp hp'.1
    have hbox := (mem_inversionFinset.mp hp'.1).1
    have hdist : i - j = (k : ℤ) := by
      have hnonneg : 0 ≤ i - j := by omega
      rw [← hp'.2, Int.toNat_of_nonneg hnonneg]
    have hboxj : j ∈ siteBox μ.card := (Finset.mem_product.mp hbox).2
    refine mem_mayaHookStarts.mpr ⟨hboxj, hinv.2.2, ?_⟩
    have heq : j + (k : ℤ) = i := by omega
    rw [heq]
    exact hinv.2.1
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    have hp₁' := mem_mayaHookPairs.mp hp₁
    have hp₂' := mem_mayaHookPairs.mp hp₂
    have hinv₁ := (mem_inversionFinset_card (μ := μ) (i₁, j₁)).mp hp₁'.1
    have hinv₂ := (mem_inversionFinset_card (μ := μ) (i₂, j₂)).mp hp₂'.1
    have hd₁ : i₁ - j₁ = (k : ℤ) := by
      have hnonneg : 0 ≤ i₁ - j₁ := by omega
      rw [← hp₁'.2, Int.toNat_of_nonneg hnonneg]
    have hd₂ : i₂ - j₂ = (k : ℤ) := by
      have hnonneg : 0 ≤ i₂ - j₂ := by omega
      rw [← hp₂'.2, Int.toNat_of_nonneg hnonneg]
    dsimp only at heq
    subst j₂
    have : i₁ = i₂ := by omega
    subst i₂
    rfl
  · intro a ha
    have ha' := mem_mayaHookStarts.mp ha
    have hk : 0 < k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      subst k
      simp only [Nat.cast_zero, add_zero] at ha'
      exact ha'.2.1 ha'.2.2
    have hinv : a < a + (k : ℤ) ∧ particle μ (a + (k : ℤ)) ∧ hole μ a := by
      exact ⟨by omega, ha'.2.2, ha'.2.1⟩
    have hbox := mayaPair_mem_siteBox_card μ ⟨(a + (k : ℤ), a), hinv⟩
    refine ⟨(a + (k : ℤ), a), ?_, rfl⟩
    apply mem_mayaHookPairs.mpr
    refine ⟨(mem_inversionFinset_card (μ := μ) _).mpr hinv, ?_⟩
    simp

/-- Exact finite hook count indexed by hole sites rather than ordered pairs. -/
theorem hookCount_eq_card_mayaHookStarts (μ : YoungDiagram) (k : ℕ) :
    hookCount μ k = (mayaHookStarts μ k).card := by
  rw [hookCount_eq_card_mayaHookPairs, card_mayaHookPairs_eq_card_starts]

/-- Paper-facing finite counting formula: `hookCount` is the empirical number
of translated Maya configurations belonging to `hookEvent k`. -/
theorem hookCount_eq_sum_translated_hookEvent (μ : YoungDiagram) (k : ℕ) :
    hookCount μ k = ∑ a ∈ siteBox μ.card,
      if translateConfiguration a (eta μ) ∈ hookEvent k then 1 else 0 := by
  rw [hookCount_eq_card_mayaHookStarts]
  simp only [mayaHookStarts, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [translateConfiguration_eta_mem_hookEvent]
  by_cases h : hole μ a ∧ particle μ (a + (k : ℤ)) <;> simp [h]

end LargestTypicalDegrees
