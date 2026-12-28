/-
Pairwise negative correlation to one-coordinate negative association.

This is the singleton pivot induction in the finite Feder--Mihail argument.
It complements `WeightFederMihail.lean`, whose full multivariate induction
starts with `WeightCNA1`.
-/
import WeightFederMihailPMF

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First moment of an unnormalized weight. -/
def weightMoment (μ f : Finset ι → ℝ) : ℝ := ∑ S, μ S * f S

/-- Cross-multiplied comparison of two unnormalized laws. -/
def weightBelow (μ ν f : Finset ι → ℝ) : Prop :=
  weightMass ν * weightMoment μ f ≤ weightMass μ * weightMoment ν f

/-- Conditioning indexed by a Boolean value. -/
def weightCond (b : Bool) (e : ι) (μ : Finset ι → ℝ) : Finset ι → ℝ :=
  cond b (weightCondOne e μ) (weightCondZero e μ)

/-- Constancy of the number of occupied coordinates in an active set. -/
def WeightHomogeneousOn (A : Finset ι) (μ : Finset ι → ℝ) : Prop :=
  ∃ r : ℝ, ∀ S, μ S ≠ 0 → (∑ i ∈ A, weightInd i S) = r

/-- Monotonicity for comparisons between two supported configurations. -/
def WeightAcross (A : Finset ι) (μ ν : Finset ι → ℝ) (f : Finset ι → ℝ) : Prop :=
  ∀ S T, μ S ≠ 0 → ν T ≠ 0 →
    (∀ i ∈ A, i ∈ S → i ∈ T) → f S ≤ f T

/-- Pairwise negative correlation in cross-multiplied form. -/
def WeightPairwiseNC (μ : Finset ι → ℝ) : Prop :=
  ∀ i j : ι, i ≠ j → weightBelow (weightCondOne i μ) (weightCondZero i μ) (weightInd j)

/-- The BBL Theorem 4.8 hypotheses, before deriving `WeightCNA1`. -/
structure WeightPairwiseClass (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  mem : (Finset ι → ℝ) → Prop
  nonneg : ∀ μ, mem μ → ∀ S, 0 ≤ μ S
  fixedRank : ∀ μ, mem μ → WeightFixedRank d μ
  closed_zero : ∀ μ, mem μ → ∀ e, mem (weightCondZero e μ)
  closed_one : ∀ μ, mem μ → ∀ e, mem (weightCondOne e μ)
  pairwise : ∀ μ, mem μ → WeightPairwiseNC μ

lemma weightCondZero_nonneg {μ : Finset ι → ℝ} (hμ : ∀ S, 0 ≤ μ S) (e : ι) :
    ∀ S, 0 ≤ weightCondZero e μ S := by
  intro S
  by_cases hS : e ∈ S <;> simp [weightCondZero, hS, hμ S]

lemma weightCondOne_nonneg {μ : Finset ι → ℝ} (hμ : ∀ S, 0 ≤ μ S) (e : ι) :
    ∀ S, 0 ≤ weightCondOne e μ S := by
  intro S
  by_cases hS : e ∈ S <;> simp [weightCondOne, hS, hμ S]

lemma weightMass_split (μ : Finset ι → ℝ) (e : ι) :
    weightMass μ = weightMass (weightCondZero e μ) + weightMass (weightCondOne e μ) := by
  unfold weightMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : e ∈ S <;> simp [weightCondZero, weightCondOne, hS]

lemma weightMoment_split (μ f : Finset ι → ℝ) (e : ι) :
    weightMoment μ f = weightMoment (weightCondZero e μ) f +
      weightMoment (weightCondOne e μ) f := by
  unfold weightMoment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : e ∈ S <;> simp [weightCondZero, weightCondOne, hS]

lemma weightMoment_ind (μ : Finset ι → ℝ) (e : ι) :
    weightMoment μ (weightInd e) = weightMass (weightCondOne e μ) := by
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : e ∈ S <;> simp [weightMoment, weightMass, weightCondOne, weightInd, hS]

lemma weightMoment_pin (μ f : Finset ι → ℝ) (e : ι) :
    weightMoment (weightCondOne e μ) f = weightMoment μ (fun S => weightInd e S * f S) := by
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : e ∈ S <;> simp [weightMoment, weightCondOne, weightInd, hS]

lemma weightMoment_eq_zero_of_mass_eq_zero {μ : Finset ι → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) (h : weightMass μ = 0) (f : Finset ι → ℝ) :
    weightMoment μ f = 0 := by
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => hμ S)).mp h
  simp [weightMoment, fun S => H S (Finset.mem_univ S)]

lemma weightHomogeneousOn_univ {d : ℕ} {μ : Finset ι → ℝ}
    (hμ : WeightFixedRank d μ) : WeightHomogeneousOn Finset.univ μ := by
  refine ⟨(d : ℝ), fun S hS => ?_⟩
  simpa using hμ S hS

lemma weightHomogeneousOn_condZero {A : Finset ι} {μ : Finset ι → ℝ}
    (h : WeightHomogeneousOn A μ) (e : ι) :
    WeightHomogeneousOn (A.erase e) (weightCondZero e μ) := by
  obtain ⟨r, hr⟩ := h
  by_cases heA : e ∈ A
  · refine ⟨r, fun S hS => ?_⟩
    have hμS : μ S ≠ 0 := by
      intro hzero
      simp [weightCondZero, hzero] at hS
    have heS : e ∉ S := by
      by_contra he
      simp [weightCondZero, he] at hS
    rw [← hr S hμS]
    have hsum := A.sum_erase_add (fun i => weightInd i S) heA
    rw [show weightInd e S = 0 by simp [weightInd, heS], add_zero] at hsum
    exact hsum
  · rw [Finset.erase_eq_of_notMem heA]
    refine ⟨r, fun S hS => ?_⟩
    exact hr S (by
      intro hzero
      simp [weightCondZero, hzero] at hS)

lemma weightHomogeneousOn_condOne {A : Finset ι} {μ : Finset ι → ℝ}
    (h : WeightHomogeneousOn A μ) (e : ι) :
    WeightHomogeneousOn (A.erase e) (weightCondOne e μ) := by
  obtain ⟨r, hr⟩ := h
  by_cases heA : e ∈ A
  · refine ⟨r - 1, fun S hS => ?_⟩
    have hμS : μ S ≠ 0 := by
      intro hzero
      simp [weightCondOne, hzero] at hS
    have heS : e ∈ S := by
      by_contra he
      simp [weightCondOne, he] at hS
    have hsum := A.sum_erase_add (fun i => weightInd i S) heA
    rw [show weightInd e S = 1 by simp [weightInd, heS]] at hsum
    rw [← hr S hμS]
    linarith
  · rw [Finset.erase_eq_of_notMem heA]
    refine ⟨r, fun S hS => ?_⟩
    exact hr S (by
      intro hzero
      simp [weightCondOne, hzero] at hS)

lemma weight_sum_influence (A : Finset ι) (μ f : Finset ι → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (hom : WeightHomogeneousOn A μ) :
    (∑ i ∈ A, (weightMass μ * weightMoment (weightCondOne i μ) f -
      weightMoment μ f * weightMass (weightCondOne i μ))) = 0 := by
  obtain ⟨r, hr⟩ := hom
  have H (g : Finset ι → ℝ) :
      (∑ i ∈ A, weightMoment (weightCondOne i μ) g) = weightMoment μ g * r := by
    simp_rw [weightMoment_pin]
    unfold weightMoment
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : μ S = 0
    · simp [hS]
    · rw [← hr S hS, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have H' := H (fun _ => 1)
  simp only [weightMoment, mul_one] at H'
  change (∑ i ∈ A, weightMass (weightCondOne i μ)) = weightMass μ * r at H'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H, H']
  ring

lemma weightBelow_cond_cond_iff (μ f : Finset ι → ℝ) (e : ι) :
    weightBelow (weightCondZero e μ) (weightCondOne e μ) f ↔
      0 ≤ weightMass μ * weightMoment (weightCondOne e μ) f -
        weightMoment μ f * weightMass (weightCondOne e μ) := by
  unfold weightBelow
  rw [weightMass_split μ e, weightMoment_split μ f e]
  constructor <;> intro h <;> linarith

lemma weight_exists_pivot (A : Finset ι) (μ f : Finset ι → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (hom : WeightHomogeneousOn A μ)
    (someBit : ∃ i ∈ A, 0 < weightMass (weightCondOne i μ)) :
    ∃ i ∈ A, 0 < weightMass (weightCondOne i μ) ∧
      weightBelow (weightCondZero i μ) (weightCondOne i μ) f := by
  let D := fun i => weightMass μ * weightMoment (weightCondOne i μ) f -
    weightMoment μ f * weightMass (weightCondOne i μ)
  have he (i) : 0 ≤ D i ↔ weightBelow (weightCondZero i μ) (weightCondOne i μ) f := by
    rw [weightBelow_cond_cond_iff]
  by_contra! h
  have neg (i) (hi : i ∈ A) (hp : 0 < weightMass (weightCondOne i μ)) : D i < 0 :=
    lt_of_not_ge (fun hh => h i hi hp ((he i).mp hh))
  have nonpos (i) (hi : i ∈ A) : D i ≤ 0 := by
    have H : 0 ≤ weightMass (weightCondOne i μ) :=
      weightMass_nonneg (weightCondOne_nonneg hμ i)
    rcases H.eq_or_lt with h0 | hp
    · simp [D, ← h0, weightMoment_eq_zero_of_mass_eq_zero
        (weightCondOne_nonneg hμ i) h0.symm f]
    · exact (neg i hi hp).le
  obtain ⟨i, hi, hp⟩ := someBit
  have H := Finset.sum_neg' nonpos ⟨i, hi, neg i hi hp⟩
  exact (ne_of_lt H) (weight_sum_influence A μ f hμ hom)

lemma weightBelow_pointwise {μ ν f : Finset ι → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) (hν : ∀ S, 0 ≤ ν S)
    (H : ∀ S T, μ S ≠ 0 → ν T ≠ 0 → f S ≤ f T) : weightBelow μ ν f := by
  unfold weightBelow weightMass weightMoment
  rw [mul_comm (∑ S, ν S) (∑ S, μ S * f S)]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  apply Finset.sum_le_sum
  intro T _
  by_cases hS : μ S = 0
  · simp [hS]
  by_cases hT : ν T = 0
  · simp [hT]
  have hSpos : 0 < μ S := lt_of_le_of_ne (hμ S) (Ne.symm hS)
  have hTpos : 0 < ν T := lt_of_le_of_ne (hν T) (Ne.symm hT)
  nlinarith [mul_nonneg (mul_nonneg hSpos.le hTpos.le) (sub_nonneg.mpr (H S T hS hT))]

lemma weight_mix_below (e : ι) (μ ν f : Finset ι → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (hν : ∀ S, 0 ≤ ν S)
    (pos : 0 < weightMass (weightCondOne e μ))
    (order : weightBelow μ ν (weightInd e))
    (pivot : weightBelow (weightCondZero e μ) (weightCondOne e μ) f)
    (H : ∀ b : Bool, weightBelow (weightCond b e μ) (weightCond b e ν) f) :
    weightBelow μ ν f := by
  have h0 := H false
  have h1 := H true
  simp only [weightCond, cond] at h0 h1
  unfold weightBelow at *
  simp only [weightMoment_ind] at order
  rw [weightMass_split μ e, weightMass_split ν e] at order
  rw [weightMass_split μ e, weightMass_split ν e,
    weightMoment_split μ f e, weightMoment_split ν f e]
  let a0 := weightMass (weightCondZero e μ)
  let a1 := weightMass (weightCondOne e μ)
  let b0 := weightMass (weightCondZero e ν)
  let b1 := weightMass (weightCondOne e ν)
  let x0 := weightMoment (weightCondZero e μ) f
  let x1 := weightMoment (weightCondOne e μ) f
  let y0 := weightMoment (weightCondZero e ν) f
  let y1 := weightMoment (weightCondOne e ν) f
  change (b0 + b1) * (x0 + x1) ≤ (a0 + a1) * (y0 + y1)
  change b0 * x0 ≤ a0 * y0 at h0
  change b1 * x1 ≤ a1 * y1 at h1
  change a1 * x0 ≤ a0 * x1 at pivot
  change (b0 + b1) * a1 ≤ (a0 + a1) * b1 at order
  have p : 0 < a1 := pos
  have q : 0 ≤ a0 := weightMass_nonneg (weightCondZero_nonneg hμ e)
  have qb : 0 ≤ b0 := weightMass_nonneg (weightCondZero_nonneg hν e)
  rcases q.eq_or_lt with he | hp
  · have zb : b0 = 0 := by
      by_contra hb0
      have hm := mul_pos (lt_of_le_of_ne qb (Ne.symm hb0)) p
      rw [← he] at order
      linarith
    have zx : x0 = 0 := weightMoment_eq_zero_of_mass_eq_zero
      (weightCondZero_nonneg hμ e) he.symm f
    have zy : y0 = 0 := weightMoment_eq_zero_of_mass_eq_zero
      (weightCondZero_nonneg hν e) zb f
    simpa only [← he, zb, zx, zy, zero_add] using h1
  · have gain : 0 ≤ a0 * b1 - a1 * b0 := by linarith
    apply (mul_le_mul_iff_right₀ (mul_pos hp p)).mp
    nlinarith only [mul_nonneg (mul_nonneg p.le (add_nonneg q p.le)) (sub_nonneg.mpr h0),
      mul_nonneg (mul_nonneg q (add_nonneg q p.le)) (sub_nonneg.mpr h1),
      mul_nonneg gain (sub_nonneg.mpr pivot)]

lemma weightCond_ne_zero_of {b : Bool} {e : ι} {μ : Finset ι → ℝ} {S : Finset ι}
    (h : weightCond b e μ S ≠ 0) : μ S ≠ 0 := by
  intro hzero
  cases b <;> simp [weightCond, weightCondZero, weightCondOne, hzero] at h

lemma weightCond_mem_of_ne_zero {b : Bool} {e : ι} {μ : Finset ι → ℝ} {S : Finset ι}
    (h : weightCond b e μ S ≠ 0) : (e ∈ S ↔ b = true) := by
  cases b
  · by_cases he : e ∈ S
    · simp [weightCond, weightCondZero, he] at h
    · simp [he]
  · by_cases he : e ∈ S
    · simp [he]
    · simp [weightCond, weightCondOne, he] at h

/-- Active-set comparison by the Feder--Mihail pivot induction. -/
theorem weight_compare_family
    (C : Finset ι → (Finset ι → ℝ) → (Finset ι → ℝ) → Prop)
    (nn : ∀ A a b, C A a b → (∀ S, 0 ≤ a S) ∧ (∀ S, 0 ≤ b S))
    (hom : ∀ A a b, C A a b → WeightHomogeneousOn A a)
    (bits : ∀ A a b, C A a b → ∀ i ∈ A, weightBelow a b (weightInd i))
    (pins : ∀ A a b, C A a b → ∀ i ∈ A, ∀ t : Bool,
      C (A.erase i) (weightCond t i a) (weightCond t i b))
    (A : Finset ι) (a b f : Finset ι → ℝ) (hC : C A a b)
    (mono : WeightAcross A a b f) : weightBelow a b f := by
  induction A using Finset.strongInductionOn generalizing a b with
  | _ A ih =>
      obtain ⟨ha, hb⟩ := nn A a b hC
      by_cases someBit : ∃ i ∈ A, 0 < weightMass (weightCondOne i a)
      · obtain ⟨i, hi, pos, pivot⟩ := weight_exists_pivot A a f ha (hom A a b hC) someBit
        apply weight_mix_below i a b f ha hb pos (bits A a b hC i hi) pivot
        intro t
        apply ih (A.erase i) (Finset.erase_ssubset hi) _ _
          (pins A a b hC i hi t)
        intro S T hS hT hxy
        apply mono S T (weightCond_ne_zero_of hS) (weightCond_ne_zero_of hT)
        intro j hj
        by_cases hji : j = i
        · subst j
          simp only [weightCond_mem_of_ne_zero hS, weightCond_mem_of_ne_zero hT]
          exact fun h => h
        · exact hxy j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · apply weightBelow_pointwise ha hb
        intro S T hSa hTb
        apply mono S T hSa hTb
        intro j hjA hjS
        have hapos : 0 < a S := lt_of_le_of_ne (ha S) (Ne.symm hSa)
        have hposatom : 0 < weightCondOne j a S := by
          simp [weightCondOne, hjS, hapos]
        have hpos : 0 < weightMass (weightCondOne j a) :=
          Finset.sum_pos' (fun U _ => weightCondOne_nonneg ha j U)
            ⟨S, Finset.mem_univ S, hposatom⟩
        exact (someBit ⟨j, hjA, hpos⟩).elim

lemma weightCond_comm (s t : Bool) (e j : ι) (μ : Finset ι → ℝ) :
    weightCond s e (weightCond t j μ) = weightCond t j (weightCond s e μ) := by
  funext S
  cases s <;> cases t <;>
    by_cases he : e ∈ S <;> by_cases hj : j ∈ S <;>
      simp [weightCond, weightCondZero, weightCondOne, he, hj]

lemma weightCov_ind_left_eq (μ f : Finset ι → ℝ) (e : ι) :
    weightCov μ (weightInd e) f =
      weightMass (weightCondZero e μ) * weightMoment (weightCondOne e μ) f -
        weightMass (weightCondOne e μ) * weightMoment (weightCondZero e μ) f := by
  unfold weightCov
  have h1 : (∑ S, μ S * weightInd e S * f S) =
      weightMoment μ (fun S => weightInd e S * f S) := by
    simp [weightMoment, mul_assoc]
  rw [h1]
  change weightMass μ * weightMoment μ (fun S => weightInd e S * f S) -
    weightMoment μ (weightInd e) * weightMoment μ f = _
  rw [← weightMoment_pin μ f e, weightMoment_ind,
    weightMass_split μ e, weightMoment_split μ f e]
  ring

/-- **Pairwise negative correlation implies one-coordinate negative
association.** This is the singleton Feder--Mihail pivot theorem. -/
theorem weightCNA1_of_weightPairwiseClass {d : ℕ} (C : WeightPairwiseClass ι d)
    {μ : Finset ι → ℝ} (hμ : C.mem μ) : WeightCNA1 μ := by
  intro e f hf_inc hf_dep
  let P : Finset ι → (Finset ι → ℝ) → Prop :=
    fun A q => C.mem q ∧ WeightHomogeneousOn A q
  let D : Finset ι → (Finset ι → ℝ) → (Finset ι → ℝ) → Prop :=
    fun T a b => e ∉ T ∧ ∃ q, P (insert e T) q ∧
      a = weightCondOne e q ∧ b = weightCondZero e q
  have hbelow : weightBelow (weightCondOne e μ) (weightCondZero e μ) f := by
    refine weight_compare_family D ?_ ?_ ?_ ?_ (Finset.univ.erase e) _ _ f ?_ ?_
    · intro T a b h
      obtain ⟨_, q, hq, rfl, rfl⟩ := h
      exact ⟨weightCondOne_nonneg (C.nonneg q hq.1) e,
        weightCondZero_nonneg (C.nonneg q hq.1) e⟩
    · intro T a b h
      obtain ⟨heT, q, hq, rfl, rfl⟩ := h
      have hc := weightHomogeneousOn_condOne hq.2 e
      rw [Finset.erase_insert heT] at hc
      exact hc
    · intro T a b h j hj
      obtain ⟨heT, q, hq, rfl, rfl⟩ := h
      exact C.pairwise q hq.1 e j (fun hej => heT (hej ▸ hj))
    · intro T a b h j hj t
      obtain ⟨heT, q, hq, rfl, rfl⟩ := h
      have hej : e ≠ j := fun hej => heT (hej ▸ hj)
      have hP : P ((insert e T).erase j) (weightCond t j q) := by
        cases t
        · exact ⟨C.closed_zero q hq.1 j, weightHomogeneousOn_condZero hq.2 j⟩
        · exact ⟨C.closed_one q hq.1 j, weightHomogeneousOn_condOne hq.2 j⟩
      refine ⟨fun he => heT (Finset.mem_of_mem_erase he), weightCond t j q, ?_, ?_, ?_⟩
      · simpa [Finset.erase_insert_of_ne hej] using hP
      · exact weightCond_comm t true j e q
      · exact weightCond_comm t false j e q
    · refine ⟨by simp, μ, ?_, rfl, rfl⟩
      simpa [P, Finset.insert_erase (Finset.mem_univ e)] using
        And.intro hμ (weightHomogeneousOn_univ (C.fixedRank μ hμ))
    · intro S T hS _ hsub
      calc
        f S = f (S.erase e) := hf_dep S (S.erase e) (by
          intro i hi
          have hie : i ≠ e := Finset.ne_of_mem_erase hi
          simp [hie])
        _ ≤ f T := hf_inc _ _ (by
          intro i hi
          apply hsub i
          · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ i⟩
          · exact (Finset.mem_erase.mp hi).2)
  rw [weightCov_ind_left_eq]
  exact sub_nonpos.mpr hbelow

end LargestTypicalDegrees.Concentration.Phase16
