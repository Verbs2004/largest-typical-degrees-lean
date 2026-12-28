/-
Homogeneous CNA concentration via a finite random-order extension.

The martingale lives on the ordered configuration space, not on a fictitious
filtration of the original configuration space.  Its initial/terminal values
and deviation event are projected exactly to the original PMF.
-/
import OrderedIncrement

set_option maxHeartbeats 1000000

open scoped BigOperators ENNReal
open Finset List Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

local instance orderedConcentrationMeasurableSpace : MeasurableSpace (OrderedConfiguration ι) := ⊤
local instance orderedConcentrationDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (OrderedConfiguration ι) := ⟨fun _ => by trivial⟩
local instance orderedConcentrationStandardBorelSpace :
    StandardBorelSpace (OrderedConfiguration ι) :=
  standardBorelSpace_of_discreteMeasurableSpace

/-- The ordered Doob martingale has increments bounded by two under CNA. -/
theorem ae_abs_ordered_condExp_succ_sub_le {q : PMF (Finset ι)}
    (hCNA : ConditionalNegativeAssociation q) {k : ℕ}
    (hp : HasFixedRank q k) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) (j : ℕ) :
    let P := orderedConfigurationPMF q
    let ℱ := orderedFiltration (ι := ι) k
    ∀ᵐ ω ∂P.toMeasure,
      |(P.toMeasure[(fun z => f z.1) | ℱ (j + 1)]) ω -
        (P.toMeasure[(fun z => f z.1) | ℱ j]) ω| ≤ 2 := by
  intro P ℱ
  by_cases hj : j < k
  · have hprev := condExp_orderedConditionalMean q f j
    have hnext := condExp_orderedConditionalMean q f (j + 1)
    have hprev' : P.toMeasure[(fun z => f z.1) | ℱ j] =ᵐ[P.toMeasure]
        orderedConditionalMean q f j := by
      simpa [ℱ, orderedFiltration, Nat.min_eq_left (Nat.le_of_lt hj)] using hprev
    have hnext' : P.toMeasure[(fun z => f z.1) | ℱ (j + 1)] =ᵐ[P.toMeasure]
        orderedConditionalMean q f (j + 1) := by
      simpa [ℱ, orderedFiltration, Nat.min_eq_left (Nat.succ_le_of_lt hj)] using hnext
    filter_upwards [hprev', hnext', ae_mem_support P] with ω hprevω hnextω hω
    rw [hprevω, hnextω]
    exact abs_orderedConditionalMean_succ_sub_le hCNA hp hf hj hω
  · have hk : k ≤ j := Nat.le_of_not_gt hj
    apply Filter.Eventually.of_forall
    intro ω
    rw [orderedFiltration_eq_of_ge hk, sub_self, abs_zero]
    norm_num

/-- Initial ordered conditional means are the original expectation almost
surely. -/
lemma ae_ordered_condExp_zero {q : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank q k) (f : Finset ι → ℝ) :
    let P := orderedConfigurationPMF q
    let ℱ := orderedFiltration (ι := ι) k
    P.toMeasure[(fun z => f z.1) | ℱ 0] =ᵐ[P.toMeasure]
      fun _ => ∫ S, f S ∂q.toMeasure := by
  intro P ℱ
  have hcond := condExp_orderedConditionalMean q f 0
  have hcond' : P.toMeasure[(fun z => f z.1) | ℱ 0] =ᵐ[P.toMeasure]
      orderedConditionalMean q f 0 := by
    simpa [ℱ, orderedFiltration] using hcond
  apply hcond'.trans
  filter_upwards [ae_mem_support P] with ω hω
  exact orderedConditionalMean_zero hp f hω

/-- Terminal ordered conditional means are evaluation almost surely. -/
lemma ae_ordered_condExp_terminal {q : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank q k) (f : Finset ι → ℝ) :
    let P := orderedConfigurationPMF q
    let ℱ := orderedFiltration (ι := ι) k
    P.toMeasure[(fun z => f z.1) | ℱ k] =ᵐ[P.toMeasure] fun z => f z.1 := by
  intro P ℱ
  have hcond := condExp_orderedConditionalMean q f k
  have hcond' : P.toMeasure[(fun z => f z.1) | ℱ k] =ᵐ[P.toMeasure]
      orderedConditionalMean q f k := by
    simpa [ℱ, orderedFiltration] using hcond
  apply hcond'.trans
  filter_upwards [ae_mem_support P] with ω hω
  exact orderedConditionalMean_terminal hp f hω

/-- **One-sided homogeneous CNA concentration.**  The $k$-step martingale is
constructed on the finite random-order extension and then projected to the
original law. -/
theorem measureReal_sub_mean_le_exp_of_hasFixedRank_CNA {q : PMF (Finset ι)}
    (hCNA : ConditionalNegativeAssociation q) {k : ℕ}
    (hp : HasFixedRank q k) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    q.toMeasure.real {S | ε ≤ f S - (∫ T, f T ∂q.toMeasure)} ≤
      Real.exp (-ε ^ 2 / (8 * k)) := by
  let P := orderedConfigurationPMF q
  let ℱ := orderedFiltration (ι := ι) k
  let F : OrderedConfiguration ι → ℝ := fun z => f z.1
  let M : ℕ → OrderedConfiguration ι → ℝ := fun j => P.toMeasure[F | ℱ j]
  let m := ∫ S, f S ∂q.toMeasure
  have hM : Martingale M ℱ P.toMeasure := martingale_condExp F ℱ P.toMeasure
  have hbound : ∀ j, ∀ᵐ ω ∂P.toMeasure, |M (j + 1) ω - M j ω| ≤ 2 := by
    intro j
    exact ae_abs_ordered_condExp_succ_sub_le hCNA hp hf j
  have hinitial : M 0 =ᵐ[P.toMeasure] fun _ => m := ae_ordered_condExp_zero hp f
  have hterminal : M k =ᵐ[P.toMeasure] F := ae_ordered_condExp_terminal hp f
  have htail := measureReal_martingale_sub_initial_le_exp hM
    (by norm_num : (0 : ℝ) ≤ 2) hbound k hε
  have hset : {ω | ε ≤ M k ω - M 0 ω} =ᵐ[P.toMeasure]
      {ω | ε ≤ f ω.1 - m} := by
    filter_upwards [hinitial, hterminal] with ω h0 hk
    apply propext
    change (ε ≤ M k ω - M 0 ω ↔ ε ≤ f ω.1 - m)
    rw [h0, hk]
  have horiginal : P.toMeasure.real {ω | ε ≤ f ω.1 - m} ≤
      Real.exp (-ε ^ 2 / (8 * k)) := by
    calc
      P.toMeasure.real {ω | ε ≤ f ω.1 - m} =
          P.toMeasure.real {ω | ε ≤ M k ω - M 0 ω} := measureReal_congr hset.symm
      _ ≤ Real.exp (-ε ^ 2 / (2 * (2 : ℝ) ^ 2 * k)) := htail
      _ = Real.exp (-ε ^ 2 / (8 * k)) := by ring_nf
  have hproj := (measurePreserving_orderedConfigurationPMF q).measureReal_preimage
    (s := {S | ε ≤ f S - m}) (MeasurableSet.of_discrete).nullMeasurableSet
  change P.toMeasure.real (Sigma.fst ⁻¹' {S | ε ≤ f S - m}) = q.toMeasure.real
    {S | ε ≤ f S - m} at hproj
  rw [← hproj]
  exact horiginal

/-- **Two-sided homogeneous CNA concentration**, with the usual factor two. -/
theorem measureReal_abs_sub_mean_le_exp_of_hasFixedRank_CNA {q : PMF (Finset ι)}
    (hCNA : ConditionalNegativeAssociation q) {k : ℕ}
    (hp : HasFixedRank q k) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    q.toMeasure.real {S | ε ≤ |f S - (∫ T, f T ∂q.toMeasure)|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * k)) := by
  let P := orderedConfigurationPMF q
  let ℱ := orderedFiltration (ι := ι) k
  let F : OrderedConfiguration ι → ℝ := fun z => f z.1
  let M : ℕ → OrderedConfiguration ι → ℝ := fun j => P.toMeasure[F | ℱ j]
  let m := ∫ S, f S ∂q.toMeasure
  have hM : Martingale M ℱ P.toMeasure := martingale_condExp F ℱ P.toMeasure
  have hbound : ∀ j, ∀ᵐ ω ∂P.toMeasure, |M (j + 1) ω - M j ω| ≤ 2 := by
    intro j
    exact ae_abs_ordered_condExp_succ_sub_le hCNA hp hf j
  have hinitial : M 0 =ᵐ[P.toMeasure] fun _ => m := ae_ordered_condExp_zero hp f
  have hterminal : M k =ᵐ[P.toMeasure] F := ae_ordered_condExp_terminal hp f
  have htail := measureReal_abs_martingale_sub_initial_le_exp hM
    (by norm_num : (0 : ℝ) ≤ 2) hbound k hε
  have hset : {ω | ε ≤ |M k ω - M 0 ω|} =ᵐ[P.toMeasure]
      {ω | ε ≤ |f ω.1 - m|} := by
    filter_upwards [hinitial, hterminal] with ω h0 hk
    apply propext
    change (ε ≤ |M k ω - M 0 ω| ↔ ε ≤ |f ω.1 - m|)
    rw [h0, hk]
  have horiginal : P.toMeasure.real {ω | ε ≤ |f ω.1 - m|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * k)) := by
    calc
      P.toMeasure.real {ω | ε ≤ |f ω.1 - m|} =
          P.toMeasure.real {ω | ε ≤ |M k ω - M 0 ω|} := measureReal_congr hset.symm
      _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (2 : ℝ) ^ 2 * k)) := htail
      _ = 2 * Real.exp (-ε ^ 2 / (8 * k)) := by ring_nf
  have hproj := (measurePreserving_orderedConfigurationPMF q).measureReal_preimage
    (s := {S | ε ≤ |f S - m|}) (MeasurableSet.of_discrete).nullMeasurableSet
  change P.toMeasure.real (Sigma.fst ⁻¹' {S | ε ≤ |f S - m|}) = q.toMeasure.real
    {S | ε ≤ |f S - m|} at hproj
  rw [← hproj]
  exact horiginal

end LargestTypicalDegrees.Concentration.Phase13
