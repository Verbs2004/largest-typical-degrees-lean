/-
Closure of the nonnegative-point Rayleigh property under raw conditioning.
-/
import WeightPinRayleigh

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Rayleigh comparison at every nonnegative real external field. -/
def RayleighNonnegative (μ : Finset ι → ℝ) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ x : ι → ℝ, (∀ l, 0 ≤ x l) →
    weightA μ i j x * weightD μ i j x ≤ weightB μ i j x * weightC μ i j x

lemma rayleighNonnegative_of_strongRayleigh {μ : Finset ι → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) (hSR : StrongRayleighRealPolynomial (weightPolynomial μ)) :
    RayleighNonnegative μ := by
  intro i j hij x hx
  exact weightA_mul_weightD_le_weightB_mul_weightC hμ hij hx hSR

lemma weightA_pin (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) (t : ℝ) :
    weightA μ i j (Function.update x e t) = weightA (weightCondZero e μ) i j x +
      t * weightA (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightA weightCondZero weightCondOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase, Finset.prod_update_of_mem hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightB_pin (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) (t : ℝ) :
    weightB μ i j (Function.update x e t) = weightB (weightCondZero e μ) i j x +
      t * weightB (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightB weightCondZero weightCondOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase, Finset.prod_update_of_mem hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightC_pin (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) (t : ℝ) :
    weightC μ i j (Function.update x e t) = weightC (weightCondZero e μ) i j x +
      t * weightC (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightC weightCondZero weightCondOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase, Finset.prod_update_of_mem hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightD_pin (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) (t : ℝ) :
    weightD μ i j (Function.update x e t) = weightD (weightCondZero e μ) i j x +
      t * weightD (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightD weightCondZero weightCondOne
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true, ↓reduceIte]
      rw [Finset.prod_update_of_mem hebase, Finset.prod_update_of_mem hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · have hebase : e ∉ (S.erase i).erase j := by
        intro hmem'
        exact he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem'))
      simp [he, Finset.prod_update_of_notMem hebase]
  · simp [hmem]

lemma weightA_condOne_scale (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) :
    weightA (weightCondOne e μ) i j x =
      x e * weightA (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightA weightCondOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true]
      rw [Finset.prod_update_of_mem hebase, ← Finset.mul_prod_erase _ _ hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · simp [he]
  · simp [hmem]

lemma weightB_condOne_scale (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) :
    weightB (weightCondOne e μ) i j x =
      x e * weightB (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightB weightCondOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true]
      rw [Finset.prod_update_of_mem hebase, ← Finset.mul_prod_erase _ _ hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · simp [he]
  · simp [hmem]

lemma weightC_condOne_scale (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) :
    weightC (weightCondOne e μ) i j x =
      x e * weightC (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightC weightCondOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true]
      rw [Finset.prod_update_of_mem hebase, ← Finset.mul_prod_erase _ _ hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · simp [he]
  · simp [hmem]

lemma weightD_condOne_scale (μ : Finset ι → ℝ) {i j e : ι}
    (hie : i ≠ e) (hje : j ≠ e) (x : ι → ℝ) :
    weightD (weightCondOne e μ) i j x =
      x e * weightD (weightCondOne e μ) i j (Function.update x e 1) := by
  unfold weightD weightCondOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · simp only [hmem, if_true]
    by_cases he : e ∈ S
    · have hebase : e ∈ (S.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hje.symm, Finset.mem_erase.mpr ⟨hie.symm, he⟩⟩
      simp only [he, if_true]
      rw [Finset.prod_update_of_mem hebase, ← Finset.mul_prod_erase _ _ hebase]
      simp [mul_comm, Finset.sdiff_singleton_eq_erase]
      ring
    · simp [he]
  · simp [hmem]

lemma rayleigh_condZero_of_ne {μ : Finset ι → ℝ} (h : RayleighNonnegative μ)
    {i j e : ι} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (x : ι → ℝ) (hx : ∀ l, 0 ≤ x l) :
    weightA (weightCondZero e μ) i j x * weightD (weightCondZero e μ) i j x ≤
      weightB (weightCondZero e μ) i j x * weightC (weightCondZero e μ) i j x := by
  have hnonneg : ∀ l, 0 ≤ Function.update x e 0 l := by
    intro l
    by_cases hle : l = e
    · subst l
      simp
    · simp [Function.update_of_ne hle, hx]
  have H := h i j hij (Function.update x e 0) hnonneg
  simpa only [weightA_pin μ hie hje, weightB_pin μ hie hje,
    weightC_pin μ hie hje, weightD_pin μ hie hje, zero_mul, add_zero] using H

lemma rayleigh_condOne_of_ne {μ : Finset ι → ℝ} (h : RayleighNonnegative μ)
    {i j e : ι} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (x : ι → ℝ) (hx : ∀ l, 0 ≤ x l) :
    weightA (weightCondOne e μ) i j x * weightD (weightCondOne e μ) i j x ≤
      weightB (weightCondOne e μ) i j x * weightC (weightCondOne e μ) i j x := by
  let a0 := weightA (weightCondZero e μ) i j x
  let b0 := weightB (weightCondZero e μ) i j x
  let c0 := weightC (weightCondZero e μ) i j x
  let d0 := weightD (weightCondZero e μ) i j x
  let a1 := weightA (weightCondOne e μ) i j (Function.update x e 1)
  let b1 := weightB (weightCondOne e μ) i j (Function.update x e 1)
  let c1 := weightC (weightCondOne e μ) i j (Function.update x e 1)
  let d1 := weightD (weightCondOne e μ) i j (Function.update x e 1)
  have hcomp : ∀ t : ℝ, 0 ≤ t →
      (a0 + t * a1) * (d0 + t * d1) ≤ (b0 + t * b1) * (c0 + t * c1) := by
    intro t ht
    have hnonneg : ∀ l, 0 ≤ Function.update x e t l := by
      intro l
      by_cases hle : l = e
      · subst l
        simpa using ht
      · simp [Function.update_of_ne hle, hx]
    have H := h i j hij (Function.update x e t) hnonneg
    simpa only [a0, a1, b0, b1, c0, c1, d0, d1,
      weightA_pin μ hie hje, weightB_pin μ hie hje,
      weightC_pin μ hie hje, weightD_pin μ hie hje] using H
  have hlead := leading_sub_nonneg_of_affine_mul_le hcomp
  have hineq : a1 * d1 ≤ b1 * c1 := sub_nonneg.mp hlead
  have hscale := mul_le_mul_of_nonneg_left hineq (sq_nonneg (x e))
  rw [weightA_condOne_scale μ hie hje, weightB_condOne_scale μ hie hje,
    weightC_condOne_scale μ hie hje, weightD_condOne_scale μ hie hje]
  change (x e * a1) * (x e * d1) ≤ (x e * b1) * (x e * c1)
  calc
    (x e * a1) * (x e * d1) = (x e) ^ 2 * (a1 * d1) := by ring
    _ ≤ (x e) ^ 2 * (b1 * c1) := hscale
    _ = (x e * b1) * (x e * c1) := by ring

lemma weightA_condZero_self (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightA (weightCondZero i μ) i j x = 0 := by
  unfold weightA weightCondZero
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · rw [if_pos hmem]
    simp only [hmem.1, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightB_condZero_self (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightB (weightCondZero i μ) i j x = 0 := by
  unfold weightB weightCondZero
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · rw [if_pos hmem]
    simp only [hmem.1, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightA_condZero_right (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightA (weightCondZero j μ) i j x = 0 := by
  unfold weightA weightCondZero
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · rw [if_pos hmem]
    simp only [hmem.2, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightC_condZero_right (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightC (weightCondZero j μ) i j x = 0 := by
  unfold weightC weightCondZero
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · rw [if_pos hmem]
    simp only [hmem.2, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightC_condOne_self (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightC (weightCondOne i μ) i j x = 0 := by
  unfold weightC weightCondOne
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · rw [if_pos hmem]
    simp only [hmem.1, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightD_condOne_self (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightD (weightCondOne i μ) i j x = 0 := by
  unfold weightD weightCondOne
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · rw [if_pos hmem]
    simp only [hmem.1, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightB_condOne_right (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightB (weightCondOne j μ) i j x = 0 := by
  unfold weightB weightCondOne
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · rw [if_pos hmem]
    simp only [hmem.2, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

lemma weightD_condOne_right (μ : Finset ι → ℝ) (i j : ι) (x : ι → ℝ) :
    weightD (weightCondOne j μ) i j x = 0 := by
  unfold weightD weightCondOne
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · rw [if_pos hmem]
    simp only [hmem.2, if_true, if_neg, if_false, not_true, not_false_eq_true, zero_mul]
  · rw [if_neg hmem]

/-- Raw absence conditioning preserves the full nonnegative-point property. -/
theorem rayleighNonnegative_condZero {μ : Finset ι → ℝ}
    (h : RayleighNonnegative μ) (e : ι) : RayleighNonnegative (weightCondZero e μ) := by
  intro i j hij x hx
  by_cases hie : i = e
  · subst e
    rw [weightA_condZero_self, weightB_condZero_self]
    simp
  · by_cases hje : j = e
    · subst e
      rw [weightA_condZero_right, weightC_condZero_right]
      simp
    · exact rayleigh_condZero_of_ne h hij hie hje x hx

/-- Raw presence conditioning preserves the full nonnegative-point property. -/
theorem rayleighNonnegative_condOne {μ : Finset ι → ℝ}
    (h : RayleighNonnegative μ) (e : ι) : RayleighNonnegative (weightCondOne e μ) := by
  intro i j hij x hx
  by_cases hie : i = e
  · subst e
    rw [weightC_condOne_self, weightD_condOne_self]
    simp
  · by_cases hje : j = e
    · subst e
      rw [weightB_condOne_right, weightD_condOne_right]
      simp
    · exact rayleigh_condOne_of_ne h hij hie hje x hx

end LargestTypicalDegrees.Concentration.Phase16
