/-
Configuration projections of finite random-order prefix fibers.
-/
import OrderedSampling
import UnconditionedCNA

open scoped BigOperators ENNReal
open Finset List Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalizing mass of an ordered-prefix fiber. -/
noncomputable def orderedFiberMass (q : PMF (Finset ι)) (j : ℕ) (A : NodupList ι) : ℝ≥0∞ :=
  ∑' ω, {ω | orderedNodupPrefix j ω = A}.indicator (orderedConfigurationPMF q) ω

/-- Orders compatible with a prescribed prefix. -/
abbrev CompatibleOrders (j : ℕ) (A : NodupList ι) (S : Finset ι) :=
  {l : OrderList S // l.1.take j = A.1}

/-- Projecting a prefix fiber to configurations gives the displayed finite
sum over compatible orders. -/
lemma map_fiber_orderedPrefix_apply {q : PMF (Finset ι)} {j : ℕ} {A : NodupList ι}
    (hP : ∃ ω, orderedNodupPrefix j ω = A ∧ ω ∈ (orderedConfigurationPMF q).support)
    (S : Finset ι) :
    ((fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix j) A).map Sigma.fst) S =
      ∑ l : OrderList S, if l.1.take j = A.1 then
        q S * (S.card.factorial : ℝ≥0∞)⁻¹ * (orderedFiberMass q j A)⁻¹ else 0 := by
  classical
  let F : OrderedConfiguration ι → ℝ≥0∞ := fun ω =>
    if S = ω.1 then (fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix j) A) ω else 0
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma]
  have hF : (∑ T : Finset ι, ∑ l : OrderList T, F ⟨T, l⟩) =
      ∑ l : OrderList S, if l.1.take j = A.1 then
        q S * (S.card.factorial : ℝ≥0∞)⁻¹ * (orderedFiberMass q j A)⁻¹ else 0 := by
    calc
      (∑ T : Finset ι, ∑ l : OrderList T, F ⟨T, l⟩) =
          ∑ l : OrderList S, F ⟨S, l⟩ := by
        apply Finset.sum_eq_single S
        · intro T _hT hTS
          apply Finset.sum_eq_zero
          intro l _hl
          simp [F, Ne.symm hTS]
        · intro hS
          exact (hS (Finset.mem_univ S)).elim
      _ = ∑ l : OrderList S, if l.1.take j = A.1 then
          q S * (S.card.factorial : ℝ≥0∞)⁻¹ * (orderedFiberMass q j A)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro l _hl
        dsimp [F]
        by_cases hl : l.1.take j = A.1
        · rw [fiberPMF_apply_of_mem
            (p := orderedConfigurationPMF q) (r := orderedNodupPrefix j) (x := A)
            (a := (⟨S, l⟩ : OrderedConfiguration ι)) (Subtype.ext hl),
            if_pos hl, orderedConfigurationPMF_apply]
          simp [orderedFiberMass]
        · rw [fiberPMF_apply_eq_zero_of_ne
            (p := orderedConfigurationPMF q) (r := orderedNodupPrefix j) (x := A)
            (a := (⟨S, l⟩ : OrderedConfiguration ι)) hP (fun h => hl (congrArg Subtype.val h)), if_neg hl]
          simp
  simp only [F] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro x _hx
  apply Finset.sum_congr rfl
  intro y _hy
  by_cases h : S = x <;> simp [h]

lemma sum_ite_constant {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (P : α → Prop) [DecidablePred P] (c : M) :
    (∑ a, if P a then c else 0) = (Fintype.card (Subtype P)) • c := by
  rw [← Phase10.sum_subtype_ite (fun _ => c) P]
  simp

/-- **Exact configuration law of a random-order prefix fiber.**  On a fixed
rank stratum it is precisely conditioning on presence of the revealed list;
all order-counting normalizations cancel. -/
theorem map_fiber_orderedPrefix {q : PMF (Finset ι)} {k j : ℕ}
    (hp : HasFixedRank q k) {A : NodupList ι}
    (hlen : A.1.length = j)
    (hP : ∃ ω, orderedNodupPrefix j ω = A ∧ ω ∈ (orderedConfigurationPMF q).support) :
    (fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix j) A).map Sigma.fst =
      q.filter {S | listPresence A.1 S} (by
        obtain ⟨⟨S, l⟩, hl, hω⟩ := hP
        exact ⟨S, by
          change A.1.toFinset ⊆ S
          rw [← hl]
          exact orderedPrefix_toFinset_subset j ⟨S, l⟩,
          fst_mem_support_of_orderedConfigurationPMF hω⟩) := by
  classical
  let D : ℝ≥0∞ := ∑' S, {S | listPresence A.1 S}.indicator q S
  let Z : ℝ≥0∞ := orderedFiberMass q j A
  let hA0 : ∃ S, S ∈ {T | listPresence A.1 T} ∧ S ∈ q.support := by
    obtain ⟨⟨S, l⟩, hl, hω⟩ := hP
    exact ⟨S, by
      change A.1.toFinset ⊆ S
      rw [← hl]
      exact orderedPrefix_toFinset_subset j ⟨S, l⟩,
      fst_mem_support_of_orderedConfigurationPMF hω⟩
  have hD0 : D ≠ 0 := by
    intro hzero
    obtain ⟨S, hAS, hS⟩ := hA0
    have hz := ENNReal.tsum_eq_zero.mp hzero S
    have hq : q S ≠ 0 := (PMF.mem_support_iff _ _).mp hS
    simp [D, Set.indicator, hAS, hq] at hz
  have hDtop : D ≠ ∞ := q.tsum_coe_indicator_ne_top _
  apply pmf_eq_of_apply_eq_mul _ _
    (((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * D)
  intro S
  have hformula := map_fiber_orderedPrefix_apply (q := q) (j := j) (A := A) hP S
  by_cases hAS : A.1.toFinset ⊆ S
  · by_cases hqS : q S = 0
    · rw [hformula]
      simp [hqS, PMF.filter_apply, Set.indicator, hAS]
    · have hcardS : S.card = k := hp S hqS
      have hcardA : A.1.toFinset.card = j := by
        rw [List.toFinset_card_of_nodup A.property, hlen]
      have hcardDiff : (S \ A.1.toFinset).card = k - j := by
        rw [Finset.card_sdiff_of_subset hAS, hcardS, hcardA]
      rw [hformula]
      have hsum : (∑ l : OrderList S, if l.1.take j = A.1 then
          q S * (S.card.factorial : ℝ≥0∞)⁻¹ * (orderedFiberMass q j A)⁻¹ else 0) =
          ((k - j).factorial : ℝ≥0∞) *
            (q S * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹) := by
        rw [sum_ite_constant, nsmul_eq_mul]
        have hc := card_prefix_fiber (S := S) (j := j) (A := A.1) A.property hlen hAS
        rw [hcardDiff] at hc
        rw [hc, hcardS]
      rw [hsum]
      change _ = (((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * D) *
        (q.filter {T | listPresence A.1 T} _ S)
      rw [PMF.filter_apply]
      have hmem : S ∈ {T | listPresence A.1 T} := hAS
      rw [Set.indicator_of_mem hmem]
      change _ = (((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * D) *
        (q S * D⁻¹)
      calc
        ((k - j).factorial : ℝ≥0∞) * (q S * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹) =
            ((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * q S := by
              ac_rfl
        _ = ((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * q S *
            (D * D⁻¹) := by
          rw [ENNReal.mul_inv_cancel hD0 hDtop, mul_one]
        _ = (((k - j).factorial : ℝ≥0∞) * (k.factorial : ℝ≥0∞)⁻¹ * Z⁻¹ * D) *
            (q S * D⁻¹) := by ac_rfl
  · have hnot : ∀ l : OrderList S, l.1.take j ≠ A.1 := by
      intro l hl
      apply hAS
      rw [← hl]
      exact orderedPrefix_toFinset_subset j ⟨S, l⟩
    have hnotmem : S ∉ {T | listPresence A.1 T} := hAS
    have hqzero : q.filter {T | listPresence A.1 T} hA0 S = 0 :=
      PMF.filter_apply_eq_zero_of_notMem hA0 hnotmem
    rw [hformula, hqzero, mul_zero]
    apply Finset.sum_eq_zero
    intro l _hl
    rw [if_neg (hnot l)]

end LargestTypicalDegrees.Concentration.Phase13
