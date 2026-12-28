/-
Finite Feder--Mihail induction for fixed-rank configuration weights.

The main theorem is deliberately proved at the level of real weights. A class
is closed under coordinate pinning and has the one-coordinate negative
covariance property. Conservation of rank supplies a coordinate of positive
influence, and an exact division-free total-covariance identity gives the
induction. No polynomial-stability assertion is made in this module.

The proof architecture is adapted from the Apache-2.0 QuotientFederMihail
module by aviadr1 (commit d55d8a2b72aa2988145b0b67094228f0443f0fe7),
specialized here to `Finset` configurations and independently rechecked with
Lean 4.33.1. See `PROVENANCE.md`.
-/
import ConditionalNegativeAssociation

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A functional is determined by membership at coordinates in `A`. -/
def WeightDependsOn (A : Finset ι) (f : Finset ι → ℝ) : Prop :=
  ∀ S T : Finset ι, (∀ i ∈ A, (i ∈ S ↔ i ∈ T)) → f S = f T

/-- Monotone functional on the Boolean lattice. -/
def WeightIncreasing (f : Finset ι → ℝ) : Prop :=
  ∀ S T : Finset ι, S ⊆ T → f S ≤ f T

/-- Total, possibly unnormalized, mass. -/
def weightMass (μ : Finset ι → ℝ) : ℝ := ∑ S, μ S

/-- Division-free covariance: `mass * E[f*g] - E[f] * E[g]`. -/
def weightCov (μ f g : Finset ι → ℝ) : ℝ :=
  weightMass μ * (∑ S, μ S * f S * g S) -
    (∑ S, μ S * f S) * (∑ S, μ S * g S)

/-- Real occupancy indicator. -/
def weightInd (e : ι) (S : Finset ι) : ℝ := if e ∈ S then 1 else 0

/-- Unnormalized conditioning on absence of `e`. -/
def weightCondZero (e : ι) (μ : Finset ι → ℝ) : Finset ι → ℝ :=
  fun S => if e ∉ S then μ S else 0

/-- Unnormalized conditioning on presence of `e`. -/
def weightCondOne (e : ι) (μ : Finset ι → ℝ) : Finset ι → ℝ :=
  fun S => if e ∈ S then μ S else 0

/-- Every coordinate is negatively correlated with every increasing functional
on the other coordinates. -/
def WeightCNA1 (μ : Finset ι → ℝ) : Prop :=
  ∀ (e : ι) (f : Finset ι → ℝ), WeightIncreasing f →
    WeightDependsOn (Finset.univ.erase e) f → weightCov μ (weightInd e) f ≤ 0

/-- Weights supported on one rank. -/
def WeightFixedRank (d : ℕ) (μ : Finset ι → ℝ) : Prop :=
  ∀ S, μ S ≠ 0 → S.card = d

/-- The exact closure hypotheses used by the induction. -/
structure WeightFederMihailClass (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  mem : (Finset ι → ℝ) → Prop
  nonneg : ∀ μ, mem μ → ∀ S, 0 ≤ μ S
  fixedRank : ∀ μ, mem μ → WeightFixedRank d μ
  closed_zero : ∀ μ, mem μ → ∀ e, mem (weightCondZero e μ)
  closed_one : ∀ μ, mem μ → ∀ e, mem (weightCondOne e μ)
  cna1 : ∀ μ, mem μ → WeightCNA1 μ

lemma weightCov_comm (μ f g : Finset ι → ℝ) :
    weightCov μ f g = weightCov μ g f := by
  unfold weightCov
  have h : (∑ S, μ S * f S * g S) = ∑ S, μ S * g S * f S :=
    Finset.sum_congr rfl fun S _ => by ring
  rw [h]
  ring

lemma weightCov_const_right (μ f : Finset ι → ℝ) (c : ℝ) :
    weightCov μ f (fun _ => c) = 0 := by
  unfold weightCov weightMass
  have h1 : (∑ S, μ S * f S * c) = (∑ S, μ S * f S) * c := by
    rw [Finset.sum_mul]
  have h2 : (∑ S, μ S * c) = (∑ S, μ S) * c := by
    rw [Finset.sum_mul]
  rw [h1, h2]
  ring

lemma weightCov_add_right (μ f g₁ g₂ : Finset ι → ℝ) :
    weightCov μ f (fun S => g₁ S + g₂ S) = weightCov μ f g₁ + weightCov μ f g₂ := by
  unfold weightCov
  have h1 : (∑ S, μ S * f S * (g₁ S + g₂ S)) =
      (∑ S, μ S * f S * g₁ S) + (∑ S, μ S * f S * g₂ S) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  have h2 : (∑ S, μ S * (g₁ S + g₂ S)) =
      (∑ S, μ S * g₁ S) + (∑ S, μ S * g₂ S) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1, h2]
  ring

lemma weightCov_sum_right {α : Type*} (s : Finset α) (μ f : Finset ι → ℝ)
    (g : α → Finset ι → ℝ) :
    weightCov μ f (fun S => ∑ a ∈ s, g a S) = ∑ a ∈ s, weightCov μ f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightCov_const_right]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [weightCov_add_right, ih]

@[simp] lemma sum_weightInd (S : Finset ι) :
    (∑ e : ι, weightInd e S) = (S.card : ℝ) := by
  classical
  simp [weightInd]

lemma weightCov_card_eq_zero {d : ℕ} {μ : Finset ι → ℝ}
    (hμ : WeightFixedRank d μ) (f : Finset ι → ℝ) :
    weightCov μ f (fun S => (S.card : ℝ)) = 0 := by
  have hzero : ∀ φ : Finset ι → ℝ,
      (∑ S, μ S * φ S * (S.card : ℝ)) = ∑ S, μ S * φ S * (d : ℝ) := by
    intro φ
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : μ S = 0
    · simp [hS]
    · rw [hμ S hS]
  have hsecond := hzero (fun _ => 1)
  simp only [Pi.one_apply, mul_one] at hsecond
  have hc : weightCov μ f (fun S => (S.card : ℝ)) =
      weightCov μ f (fun _ => (d : ℝ)) := by
    unfold weightCov
    rw [hzero f, hsecond]
  rw [hc]
  exact weightCov_const_right μ f d

lemma weightMass_nonneg {μ : Finset ι → ℝ} (hμ : ∀ S, 0 ≤ μ S) :
    0 ≤ weightMass μ :=
  Finset.sum_nonneg fun S _ => hμ S

/-- Exact total-covariance identity along a Boolean coordinate. -/
theorem weight_law_of_total_covariance (μ f g : Finset ι → ℝ) (e : ι) :
    weightMass (weightCondZero e μ) * weightMass (weightCondOne e μ) * weightCov μ f g =
    weightMass μ *
      (weightMass (weightCondOne e μ) * weightCov (weightCondZero e μ) f g +
       weightMass (weightCondZero e μ) * weightCov (weightCondOne e μ) f g) +
    weightCov μ f (weightInd e) * weightCov μ g (weightInd e) := by
  let Z0 := weightMass (weightCondZero e μ)
  let Z1 := weightMass (weightCondOne e μ)
  let F0 := ∑ S, weightCondZero e μ S * f S
  let F1 := ∑ S, weightCondOne e μ S * f S
  let G0 := ∑ S, weightCondZero e μ S * g S
  let G1 := ∑ S, weightCondOne e μ S * g S
  let H0 := ∑ S, weightCondZero e μ S * f S * g S
  let H1 := ∑ S, weightCondOne e μ S * f S * g S
  have hsplit : ∀ φ : Finset ι → ℝ, (∑ S, μ S * φ S) =
      (∑ S, weightCondZero e μ S * φ S) + (∑ S, weightCondOne e μ S * φ S) := by
    intro φ
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S <;> simp [weightCondZero, weightCondOne, hS]
  have hZ : weightMass μ = Z0 + Z1 := by
    have h := hsplit (fun _ => 1)
    simpa only [weightMass, Z0, Z1, mul_one] using h
  have hF : (∑ S, μ S * f S) = F0 + F1 := hsplit f
  have hG : (∑ S, μ S * g S) = G0 + G1 := hsplit g
  have hH : (∑ S, μ S * f S * g S) = H0 + H1 := by
    have h := hsplit (fun S => f S * g S)
    simpa only [H0, H1, mul_assoc] using h
  have hFind : (∑ S, μ S * f S * weightInd e S) = F1 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S <;> simp [F1, weightCondOne, weightInd, hS]
  have hGind : (∑ S, μ S * g S * weightInd e S) = G1 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S <;> simp [G1, weightCondOne, weightInd, hS]
  have hind : (∑ S, μ S * weightInd e S) = Z1 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S <;> simp [Z1, weightMass, weightCondOne, weightInd, hS]
  have hcov_fg : weightCov μ f g = (Z0 + Z1) * (H0 + H1) - (F0 + F1) * (G0 + G1) := by
    unfold weightCov
    rw [hZ, hH, hF, hG]
  have hcov_0 : weightCov (weightCondZero e μ) f g = Z0 * H0 - F0 * G0 := rfl
  have hcov_1 : weightCov (weightCondOne e μ) f g = Z1 * H1 - F1 * G1 := rfl
  have hcov_fe : weightCov μ f (weightInd e) = (Z0 + Z1) * F1 - (F0 + F1) * Z1 := by
    unfold weightCov
    rw [hZ, hFind, hF, hind]
  have hcov_ge : weightCov μ g (weightInd e) = (Z0 + Z1) * G1 - (G0 + G1) * Z1 := by
    unfold weightCov
    rw [hZ, hGind, hG, hind]
  change Z0 * Z1 * weightCov μ f g =
    weightMass μ * (Z1 * weightCov (weightCondZero e μ) f g +
      Z0 * weightCov (weightCondOne e μ) f g) +
    weightCov μ f (weightInd e) * weightCov μ g (weightInd e)
  rw [hZ, hcov_fg, hcov_0, hcov_1, hcov_fe, hcov_ge]
  ring

/-- Positive influence from conservation of rank. -/
lemma weight_exists_coordinate_nonneg_cov {d : ℕ} {μ : Finset ι → ℝ}
    (hμ : WeightFixedRank d μ) (hCNA1 : WeightCNA1 μ)
    {A : Finset ι} (hAne : A.Nonempty) {f : Finset ι → ℝ}
    (hf_inc : WeightIncreasing f) (hf_dep : WeightDependsOn A f) :
    ∃ e ∈ A, 0 ≤ weightCov μ f (weightInd e) := by
  have hsum_zero : (∑ e : ι, weightCov μ f (weightInd e)) = 0 := by
    rw [← weightCov_sum_right]
    simpa using weightCov_card_eq_zero hμ f
  have hsplit : (∑ e : ι, weightCov μ f (weightInd e)) =
      (∑ e ∈ A, weightCov μ f (weightInd e)) +
        ∑ e ∈ Finset.univ \ A, weightCov μ f (weightInd e) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A)]
    ring
  have hout_nonpos : (∑ e ∈ Finset.univ \ A, weightCov μ f (weightInd e)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro e he
    have heA : e ∉ A := (Finset.mem_sdiff.mp he).2
    have hdep_erase : WeightDependsOn (Finset.univ.erase e) f := by
      intro S T hEq
      apply hf_dep
      intro i hiA
      apply hEq i
      exact Finset.mem_erase.mpr ⟨fun hie => heA (hie ▸ hiA), Finset.mem_univ i⟩
    rw [weightCov_comm]
    exact hCNA1 e f hf_inc hdep_erase
  have hsumA_nonneg : 0 ≤ ∑ e ∈ A, weightCov μ f (weightInd e) := by
    linarith
  by_contra hall
  push Not at hall
  have hlt : (∑ e ∈ A, weightCov μ f (weightInd e)) < 0 :=
    Finset.sum_neg hall hAne
  linarith

/-- Substitute a fixed value at one coordinate. -/
def weightFixCoord (e : ι) (b : Bool) (f : Finset ι → ℝ) : Finset ι → ℝ :=
  fun S => f (cond b (insert e S) (S.erase e))

lemma weightIncreasing_fixCoord (e : ι) (b : Bool) {f : Finset ι → ℝ}
    (hf : WeightIncreasing f) : WeightIncreasing (weightFixCoord e b f) := by
  intro S T hST
  cases b
  · exact hf _ _ (Finset.erase_subset_erase e hST)
  · exact hf _ _ (Finset.insert_subset_insert e hST)

lemma weightDependsOn_fixCoord (e : ι) (b : Bool) {A : Finset ι}
    {f : Finset ι → ℝ} (hf : WeightDependsOn A f) :
    WeightDependsOn (A.erase e) (weightFixCoord e b f) := by
  intro S T hEq
  apply hf
  intro i hiA
  by_cases hie : i = e
  · subst i
    cases b <;> simp [weightFixCoord]
  · have hiErase : i ∈ A.erase e := Finset.mem_erase.mpr ⟨hie, hiA⟩
    have h := hEq i hiErase
    cases b <;> simpa [weightFixCoord, hie] using h

lemma weightCov_condZero_fixCoord (e : ι) (μ f g : Finset ι → ℝ) :
    weightCov (weightCondZero e μ) f g =
      weightCov (weightCondZero e μ) (weightFixCoord e false f) g := by
  unfold weightCov
  have h1 : ∀ φ : Finset ι → ℝ,
      (∑ S, weightCondZero e μ S * f S * φ S) =
        ∑ S, weightCondZero e μ S * weightFixCoord e false f S * φ S := by
    intro φ
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S
    · simp [weightCondZero, hS]
    · simp [weightCondZero, weightFixCoord, hS, Finset.erase_eq_of_notMem hS]
  have h2 := h1 (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1 g, h2]

lemma weightCov_condOne_fixCoord (e : ι) (μ f g : Finset ι → ℝ) :
    weightCov (weightCondOne e μ) f g =
      weightCov (weightCondOne e μ) (weightFixCoord e true f) g := by
  unfold weightCov
  have h1 : ∀ φ : Finset ι → ℝ,
      (∑ S, weightCondOne e μ S * f S * φ S) =
        ∑ S, weightCondOne e μ S * weightFixCoord e true f S * φ S := by
    intro φ
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : e ∈ S
    · simp [weightCondOne, weightFixCoord, hS, Finset.insert_eq_of_mem hS]
    · simp [weightCondOne, hS]
  have h2 := h1 (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1 g, h2]

/-- **Finite Feder--Mihail induction.** Every member of a fixed-rank,
coordinate-pinning-closed class satisfying `WeightCNA1` has full negative
association for monotone functionals on disjoint coordinate sets. -/
theorem weightFederMihail_full_na {d : ℕ} (C : WeightFederMihailClass ι d) :
    ∀ (k : ℕ) (A B : Finset ι), A.card = k → Disjoint A B →
      ∀ (μ : Finset ι → ℝ), C.mem μ →
      ∀ (f g : Finset ι → ℝ),
        WeightIncreasing f → WeightDependsOn A f →
        WeightIncreasing g → WeightDependsOn B g →
        weightCov μ f g ≤ 0 := by
  intro k
  induction k with
  | zero =>
      intro A B hcard _ μ _ f g _ hf_dep _ _
      have hA : A = ∅ := Finset.card_eq_zero.mp hcard
      subst hA
      have hf_const : f = fun _ => f ∅ := funext fun S => hf_dep S ∅ (by simp)
      rw [hf_const, weightCov_comm, weightCov_const_right]
  | succ k ih =>
      intro A B hcard hdisj μ hμ f g hf_inc hf_dep hg_inc hg_dep
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heA, hfe_nn⟩ := weight_exists_coordinate_nonneg_cov
        (C.fixedRank μ hμ) (C.cna1 μ hμ) hAne hf_inc hf_dep
      have heB : e ∉ B := Finset.disjoint_left.mp hdisj heA
      have hg_erase : WeightDependsOn (Finset.univ.erase e) g := by
        intro S T hEq
        apply hg_dep
        intro i hiB
        apply hEq i
        exact Finset.mem_erase.mpr ⟨fun hie => heB (hie ▸ hiB), Finset.mem_univ i⟩
      have hge_np : weightCov μ g (weightInd e) ≤ 0 := by
        rw [weightCov_comm]
        exact C.cna1 μ hμ e g hg_inc hg_erase
      let Z0 := weightMass (weightCondZero e μ)
      let Z1 := weightMass (weightCondOne e μ)
      have hμ_nn : ∀ S, 0 ≤ μ S := C.nonneg μ hμ
      have hZ0_nn : 0 ≤ Z0 := Finset.sum_nonneg fun S _ => by
        by_cases hS : e ∈ S <;> simp [weightCondZero, hS, hμ_nn S]
      have hZ1_nn : 0 ≤ Z1 := Finset.sum_nonneg fun S _ => by
        by_cases hS : e ∈ S <;> simp [weightCondOne, hS, hμ_nn S]
      have hZ_nn : 0 ≤ weightMass μ := weightMass_nonneg hμ_nn
      have hcard_erase : (A.erase e).card = k := by
        rw [Finset.card_erase_of_mem heA, hcard]
        omega
      have hdisj_erase : Disjoint (A.erase e) B :=
        Disjoint.mono_left (Finset.erase_subset e A) hdisj
      have hcov0_np : weightCov (weightCondZero e μ) f g ≤ 0 := by
        rw [weightCov_condZero_fixCoord]
        exact ih (A.erase e) B hcard_erase hdisj_erase (weightCondZero e μ)
          (C.closed_zero μ hμ e) (weightFixCoord e false f) g
          (weightIncreasing_fixCoord e false hf_inc)
          (weightDependsOn_fixCoord e false hf_dep) hg_inc hg_dep
      have hcov1_np : weightCov (weightCondOne e μ) f g ≤ 0 := by
        rw [weightCov_condOne_fixCoord]
        exact ih (A.erase e) B hcard_erase hdisj_erase (weightCondOne e μ)
          (C.closed_one μ hμ e) (weightFixCoord e true f) g
          (weightIncreasing_fixCoord e true hf_inc)
          (weightDependsOn_fixCoord e true hf_dep) hg_inc hg_dep
      by_cases hZ0 : Z0 = 0
      · have hμ_eq : μ = weightCondOne e μ := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => by
            by_cases hS : e ∈ S <;> simp [weightCondZero, hS, hμ_nn S]).mp hZ0
          funext S
          by_cases hS : e ∈ S
          · simp [weightCondOne, hS]
          · have h0 := hall S (Finset.mem_univ S)
            simp [weightCondZero, hS] at h0
            simp [weightCondOne, hS, h0]
        rw [hμ_eq]
        exact hcov1_np
      by_cases hZ1 : Z1 = 0
      · have hμ_eq : μ = weightCondZero e μ := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => by
            by_cases hS : e ∈ S <;> simp [weightCondOne, hS, hμ_nn S]).mp hZ1
          funext S
          by_cases hS : e ∈ S
          · have h0 := hall S (Finset.mem_univ S)
            simp [weightCondOne, hS] at h0
            simp [weightCondZero, hS, h0]
          · simp [weightCondZero, hS]
        rw [hμ_eq]
        exact hcov0_np
      have hZ0_pos : 0 < Z0 := lt_of_le_of_ne hZ0_nn (Ne.symm hZ0)
      have hZ1_pos : 0 < Z1 := lt_of_le_of_ne hZ1_nn (Ne.symm hZ1)
      have htot := weight_law_of_total_covariance μ f g e
      have hterm1 : weightMass μ *
          (Z1 * weightCov (weightCondZero e μ) f g +
            Z0 * weightCov (weightCondOne e μ) f g) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hZ_nn
          (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hZ1_nn hcov0_np)
            (mul_nonpos_of_nonneg_of_nonpos hZ0_nn hcov1_np))
      have hterm2 : weightCov μ f (weightInd e) * weightCov μ g (weightInd e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfe_nn hge_np
      have hprod_np : Z0 * Z1 * weightCov μ f g ≤ 0 := by
        linarith
      exact nonpos_of_mul_nonpos_right hprod_np (mul_pos hZ0_pos hZ1_pos)

end LargestTypicalDegrees.Concentration.Phase16
