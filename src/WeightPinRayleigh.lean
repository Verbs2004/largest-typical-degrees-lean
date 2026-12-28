/-
Pairwise Rayleigh inequalities for raw coordinate conditionings.
-/
import AffineRayleigh
import WeightPairwiseNAIntegration

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vary one coordinate in the all-ones assignment. -/
noncomputable def pinOne (e : ι) (t : ℝ) : ι → ℝ := Function.update (fun _ => 1) e t

@[simp] lemma weightA_one (μ : Finset ι → ℝ) (i j : ι) :
    weightA μ i j (fun _ => 1) = ∑ S : Finset ι, if i ∈ S ∧ j ∈ S then μ S else 0 := by
  simp [weightA]

@[simp] lemma weightB_one (μ : Finset ι → ℝ) (i j : ι) :
    weightB μ i j (fun _ => 1) = ∑ S : Finset ι, if i ∈ S ∧ j ∉ S then μ S else 0 := by
  simp [weightB]

@[simp] lemma weightC_one (μ : Finset ι → ℝ) (i j : ι) :
    weightC μ i j (fun _ => 1) = ∑ S : Finset ι, if i ∉ S ∧ j ∈ S then μ S else 0 := by
  simp [weightC]

@[simp] lemma weightD_one (μ : Finset ι → ℝ) (i j : ι) :
    weightD μ i j (fun _ => 1) = ∑ S : Finset ι, if i ∉ S ∧ j ∉ S then μ S else 0 := by
  simp [weightD]

lemma weightA_pinOne (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (t : ℝ) :
    weightA μ i j (pinOne e t) = weightA (weightCondZero e μ) i j (fun _ => 1) +
      t * weightA (weightCondOne e μ) i j (fun _ => 1) := by
  unfold weightA weightCondZero weightCondOne pinOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase]
      simp
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightB_pinOne (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (t : ℝ) :
    weightB μ i j (pinOne e t) = weightB (weightCondZero e μ) i j (fun _ => 1) +
      t * weightB (weightCondOne e μ) i j (fun _ => 1) := by
  unfold weightB weightCondZero weightCondOne pinOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase]
      simp
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightC_pinOne (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (t : ℝ) :
    weightC μ i j (pinOne e t) = weightC (weightCondZero e μ) i j (fun _ => 1) +
      t * weightC (weightCondOne e μ) i j (fun _ => 1) := by
  unfold weightC weightCondZero weightCondOne pinOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase]
      simp
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightD_pinOne (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (t : ℝ) :
    weightD μ i j (pinOne e t) = weightD (weightCondZero e μ) i j (fun _ => 1) +
      t * weightD (weightCondOne e μ) i j (fun _ => 1) := by
  unfold weightD weightCondZero weightCondOne pinOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase]
      simp
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

end LargestTypicalDegrees.Concentration.Phase16
