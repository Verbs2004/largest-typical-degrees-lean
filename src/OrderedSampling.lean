/-
The finite random-order extension of a configuration law.

A configuration is sampled first, followed by a uniform ordering of that
configuration.  This file proves the exact projection and atom formulas used
to identify its prefix fibers.
-/
import OrderedLists
import FiniteFiberDisintegration
import Mathlib.Probability.Distributions.Uniform

open scoped BigOperators ENNReal
open Finset List Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of a PMF map along an injective function. -/
lemma pmf_map_apply_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (p : PMF α) (a : α) : p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply]
  calc
    (∑' b, if f a = f b then p b else 0) =
        (if f a = f a then p a else 0) := by
      apply tsum_eq_single a
      intro b hba
      simp only [ite_eq_right_iff]
      intro heq
      exact (hba (hf heq.symm)).elim
    _ = p a := by simp

/-- Normalized PMFs are equal when all their atoms have a common scalar
factor. -/
lemma pmf_eq_of_apply_eq_mul {α : Type*} (ν ρ : PMF α) (c : ℝ≥0∞)
    (h : ∀ a, ν a = c * ρ a) : ν = ρ := by
  have hc : c = 1 := by
    calc
      c = c * ∑' a, ρ a := by rw [ρ.tsum_coe, mul_one]
      _ = ∑' a, c * ρ a := ENNReal.tsum_mul_left.symm
      _ = ∑' a, ν a := tsum_congr fun a => (h a).symm
      _ = 1 := ν.tsum_coe
  apply PMF.ext
  intro a
  rw [h a, hc, one_mul]

/-- Sample a configuration, then a uniform order of that configuration. -/
noncomputable def orderedConfigurationPMF (q : PMF (Finset ι)) :
    PMF (OrderedConfiguration ι) :=
  q.bind fun S => (PMF.uniformOfFintype (OrderList S)).map (fun l => ⟨S, l⟩)

/-- The first marginal of the ordered extension is exactly the original law. -/
lemma orderedConfigurationPMF_map_fst (q : PMF (Finset ι)) :
    (orderedConfigurationPMF q).map Sigma.fst = q := by
  rw [orderedConfigurationPMF, PMF.map_bind]
  have hbranches : (fun S : Finset ι =>
      ((PMF.uniformOfFintype (OrderList S)).map (fun l => ⟨S, l⟩)).map Sigma.fst) =
      fun S => PMF.pure S := by
    funext S
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  rw [hbranches, PMF.bind_pure]

/-- Atoms of the ordered extension are the configuration mass divided by the
number of orders. -/
lemma orderedConfigurationPMF_apply (q : PMF (Finset ι))
    (ω : OrderedConfiguration ι) :
    orderedConfigurationPMF q ω = q ω.1 * (ω.1.card.factorial : ℝ≥0∞)⁻¹ := by
  classical
  rw [orderedConfigurationPMF, PMF.bind_apply]
  have hmap : ((PMF.uniformOfFintype (OrderList ω.1)).map
      (fun l => ⟨ω.1, l⟩)) ω = (PMF.uniformOfFintype (OrderList ω.1)) ω.2 := by
    let a := ω.2
    have heq : (⟨ω.1, a⟩ : OrderedConfiguration ι) = ω := by rfl
    rw [← heq]
    exact pmf_map_apply_of_injective (fun _ _ h => by cases h; rfl) _ a
  calc
    (∑' S : Finset ι, q S *
        ((PMF.uniformOfFintype (OrderList S)).map (fun l => ⟨S, l⟩)) ω) =
        q ω.1 * ((PMF.uniformOfFintype (OrderList ω.1)).map
          (fun l => ⟨ω.1, l⟩)) ω := by
      apply tsum_eq_single ω.1
      intro S hS
      have hzero : ((PMF.uniformOfFintype (OrderList S)).map (fun l => ⟨S, l⟩)) ω = 0 := by
        rw [PMF.map_apply]
        apply ENNReal.tsum_eq_zero.mpr
        intro l
        have hne : ω ≠ ⟨S, l⟩ := by
          intro heq
          exact hS (congrArg Sigma.fst heq).symm
        simp [hne]
      rw [hzero, mul_zero]
    _ = q ω.1 * (PMF.uniformOfFintype (OrderList ω.1)) ω.2 := by rw [hmap]
    _ = q ω.1 * (ω.1.card.factorial : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, OrderList.card]

lemma fst_mem_support_of_orderedConfigurationPMF {q : PMF (Finset ι)}
    {ω : OrderedConfiguration ι} (hω : ω ∈ (orderedConfigurationPMF q).support) :
    ω.1 ∈ q.support := by
  obtain ⟨S, hS, hω'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hω
  obtain ⟨l, _hl, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hω'
  have hseq : S = ω.1 := congrArg Sigma.fst heq
  rwa [hseq] at hS

lemma orderedConfigurationPMF_ne_zero_iff {q : PMF (Finset ι)}
    (ω : OrderedConfiguration ι) :
    orderedConfigurationPMF q ω ≠ 0 ↔ q ω.1 ≠ 0 := by
  rw [orderedConfigurationPMF_apply]
  constructor
  · intro h hq
    exact h (by simp [hq])
  · intro hq
    apply mul_ne_zero hq
    exact ENNReal.inv_ne_zero.mpr (by simp)

/-- Presence event determined by a list of revealed occupied sites. -/
def listPresence (A : List ι) (S : Finset ι) : Prop := A.toFinset ⊆ S

lemma listPresence_mem {A : List ι} {S : Finset ι} :
    S ∈ {T | listPresence A T} ↔ A.toFinset ⊆ S := Iff.rfl

/-- A positive prefix fiber gives a positive presence event. -/
lemma listPresence_witness {q : PMF (Finset ι)} {j : ℕ}
    {ω : OrderedConfiguration ι}
    (hω : ω ∈ (orderedConfigurationPMF q).support) :
    ∃ S, S ∈ {T | listPresence (orderedPrefix j ω) T} ∧ S ∈ q.support := by
  exact ⟨ω.1, orderedPrefix_toFinset_subset j ω,
    fst_mem_support_of_orderedConfigurationPMF hω⟩

end LargestTypicalDegrees.Concentration.Phase13
