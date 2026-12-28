/-
Two-coordinate increments for random occupied-site revelation under CNA.
-/
import OrderedFiltration
import NestedFilter

open scoped BigOperators ENNReal
open Finset List Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9
open LargestTypicalDegrees.Concentration.Phase10
open LargestTypicalDegrees.Concentration.Phase12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Conditional negative association specializes to any presence cylinder. -/
lemma negativeAssociation_listPresence_of_CNA {q : PMF (Finset ι)}
    (hCNA : ConditionalNegativeAssociation q) (A : List ι)
    (h : ∃ S, S ∈ {T | listPresence A T} ∧ S ∈ q.support) :
    NegativeAssociation (q.filter {S | listPresence A S} h) := by
  have h' : ∃ S, S ∩ A.toFinset = A.toFinset ∩ A.toFinset ∧ S ∈ q.support := by
    simpa [listPresence] using h
  have hna := hCNA A.toFinset A.toFinset h'
  simpa [cylinderConditionPMF, listPresence] using hna

/-- Presence conditioning preserves a fixed rank. -/
lemma hasFixedRank_listPresence {q : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank q k) (A : List ι)
    (h : ∃ S, S ∈ {T | listPresence A T} ∧ S ∈ q.support) :
    HasFixedRank (q.filter {S | listPresence A S} h) k := by
  intro S hS
  exact hp S ((PMF.mem_support_iff _ _).mp ((PMF.filter_apply_ne_zero_iff h S).mp hS).2)

lemma listPresence_append_singleton {A : List ι} {x : ι} {S : Finset ι} :
    listPresence (A ++ [x]) S ↔ listPresence A S ∧ x ∈ S := by
  simp [listPresence, List.toFinset_append, Finset.insert_subset_iff, and_comm]

/-- Nested presence conditioning for an appended site. -/
lemma filter_presence_append_singleton {q : PMF (Finset ι)} {A : List ι} {x : ι}
    (hA : ∃ S, S ∈ {T | listPresence A T} ∧ S ∈ q.support)
    (hB : ∃ S, S ∈ {T | listPresence (A ++ [x]) T} ∧ S ∈ q.support) :
    q.filter {S | listPresence (A ++ [x]) S} hB =
      (q.filter {S | listPresence A S} hA).filter {S | x ∈ S} (by
        obtain ⟨S, hS, hqS⟩ := hB
        have hp := listPresence_append_singleton.mp hS
        exact ⟨S, hp.2, (PMF.mem_support_filter_iff _).mpr ⟨hp.1, hqS⟩⟩) := by
  let h1 : ∃ S, x ∈ S ∧ S ∈ (q.filter {T | listPresence A T} hA).support := by
    obtain ⟨S, hS, hqS⟩ := hB
    have hp := listPresence_append_singleton.mp hS
    exact ⟨S, hp.2, (PMF.mem_support_filter_iff _).mpr ⟨hp.1, hqS⟩⟩
  let hEF : ∃ S, S ∈ {T | listPresence A T} ∩ {T | x ∈ T} ∧ S ∈ q.support := by
    obtain ⟨S, hS, hqS⟩ := hB
    have hp := listPresence_append_singleton.mp hS
    exact ⟨S, ⟨hp.1, hp.2⟩, hqS⟩
  have hnested := pmf_filter_filter q {T | listPresence A T} hA {T | x ∈ T} h1 hEF
  have heq : {S | listPresence (A ++ [x]) S} =
      {S | listPresence A S} ∩ {S | x ∈ S} := by
    ext S
    exact listPresence_append_singleton
  simpa only [heq] using hnested.symm

/-- **CNA gives two-unit increments for occupied-site revelation.**  At a
nonterminal step, the fine presence law is the coarse law conditioned on the
next site.  If absence is impossible, the two laws coincide; otherwise the
unconditioned CNA transport theorem supplies the coupling. -/
theorem abs_orderedConditionalMean_succ_sub_le {q : PMF (Finset ι)}
    (hCNA : ConditionalNegativeAssociation q) {k j : ℕ}
    (hp : HasFixedRank q k) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hj : j < k) {ω : OrderedConfiguration ι}
    (hω : ω ∈ (orderedConfigurationPMF q).support) :
    |orderedConditionalMean q f (j + 1) ω - orderedConditionalMean q f j ω| ≤ 2 := by
  have hkpos : 0 < k := by omega
  have hr : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
  let A := orderedNodupPrefix j ω
  let B := orderedNodupPrefix (j + 1) ω
  have hqω := fst_mem_support_of_orderedConfigurationPMF hω
  have hcard : ω.1.card = k := hp ω.1 ((PMF.mem_support_iff _ _).mp hqω)
  have hlenA : A.1.length = j := orderedPrefix_length_of_le (by omega)
  have hlenB : B.1.length = j + 1 := orderedPrefix_length_of_le (by omega)
  have hPA : ∃ z, orderedNodupPrefix j z = A ∧ z ∈ (orderedConfigurationPMF q).support :=
    ⟨ω, rfl, hω⟩
  have hPB : ∃ z, orderedNodupPrefix (j + 1) z = B ∧
      z ∈ (orderedConfigurationPMF q).support := ⟨ω, rfl, hω⟩
  let hA0 : ∃ S, S ∈ {T | listPresence A.1 T} ∧ S ∈ q.support := listPresence_witness hω
  let hB0 : ∃ S, S ∈ {T | listPresence B.1 T} ∧ S ∈ q.support := listPresence_witness hω
  have hmapA : (fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix j) A).map
      Sigma.fst = q.filter {S | listPresence A.1 S} hA0 :=
    map_fiber_orderedPrefix hp hlenA hPA
  have hmapB : (fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix (j + 1)) B).map
      Sigma.fst = q.filter {S | listPresence B.1 S} hB0 :=
    map_fiber_orderedPrefix hp hlenB hPB
  let x : ι := ω.2.1.get ⟨j, by rw [OrderList.length, hcard]; exact hj⟩
  have hprefix : B.1 = A.1 ++ [x] := by
    exact List.take_succ_eq_append_getElem (by rw [OrderList.length, hcard]; exact hj)
  have h1 : ∃ S, x ∈ S ∧ S ∈ (q.filter {T | listPresence A.1 T} hA0).support := by
    obtain ⟨S, hS, hqS⟩ := hB0
    have hparts : listPresence A.1 S ∧ x ∈ S := by
      apply listPresence_append_singleton.mp
      rw [← hprefix]
      exact hS
    exact ⟨S, hparts.2, (PMF.mem_support_filter_iff _).mpr ⟨hparts.1, hqS⟩⟩
  have hBlaw : q.filter {S | listPresence B.1 S} hB0 =
      (q.filter {S | listPresence A.1 S} hA0).filter {S | x ∈ S} h1 := by
    have hB0' : ∃ S, S ∈ {T | listPresence (A.1 ++ [x]) T} ∧ S ∈ q.support := by
      obtain ⟨S, hS, hqS⟩ := hB0
      exact ⟨S, by rwa [← hprefix], hqS⟩
    have hlaw := filter_presence_append_singleton hA0 hB0'
    simpa only [hprefix] using hlaw
  have hpA : HasFixedRank (q.filter {S | listPresence A.1 S} hA0) (k - 1 + 1) := by
    rw [hr]
    exact hasFixedRank_listPresence hp A.1 hA0
  unfold orderedConditionalMean
  change |(∫ S, f S ∂((fiberPMF (orderedConfigurationPMF q)
      (orderedNodupPrefix (j + 1)) B).map Sigma.fst).toMeasure) -
    ∫ S, f S ∂((fiberPMF (orderedConfigurationPMF q)
      (orderedNodupPrefix j) A).map Sigma.fst).toMeasure| ≤ 2
  rw [hmapB, hmapA, hBlaw]
  by_cases h0 : ∃ S, x ∉ S ∧ S ∈ (q.filter {T | listPresence A.1 T} hA0).support
  · rw [abs_sub_comm]
    exact abs_integral_sub_integral_le_of_pmfTransportBound
      (pmfTransportBound_unconditioned_present_of_negativeAssociation
        (negativeAssociation_listPresence_of_CNA hCNA A.1 hA0) x h1 h0 hpA hf)
  · have hpresent : ∀ S ∈ (q.filter {T | listPresence A.1 T} hA0).support, x ∈ S := by
      intro S hS
      by_contra hx
      exact h0 ⟨S, hx, hS⟩
    have hself : (q.filter {T | listPresence A.1 T} hA0).filter {S | x ∈ S} h1 =
        q.filter {T | listPresence A.1 T} hA0 :=
      pmf_filter_eq_self_of_support _ _ _ hpresent
    rw [hself, sub_self, abs_zero]
    norm_num

end LargestTypicalDegrees.Concentration.Phase13
