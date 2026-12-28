/- Nonzero iterated `none`-derivative closure for the integrated strict
strong-Rayleigh predicate. -/
import StableLeading
import OriginalSRBBL

open scoped BigOperators Polynomial Topology
open Finset Filter Set Metric

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

variable {α : Type*}

/-- Stability descends along an injective renaming. -/
theorem strongRayleighRealPolynomial_of_rename_injective {β : Type*}
    {r : β → α} (hr : Function.Injective r) {f : MvPolynomial β ℝ}
    (hf : StrongRayleighRealPolynomial (MvPolynomial.rename r f)) :
    StrongRayleighRealPolynomial f := by
  intro z hz
  let z' : α → ℂ := Function.extend r z (fun _ => Complex.I)
  have hcomp : z' ∘ r = z := Function.extend_comp hr z _
  have hz' : ∀ i, 0 < (z' i).im := by
    intro i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨j, rfl⟩ := hi
      have heq : z' (r j) = z j := congrFun hcomp j
      rw [heq]
      exact hz j
    · have hi' : ¬ ∃ a, r a = i := by simpa [Set.mem_range] using hi
      simp [z', hi', Complex.I_im]
  have heval := hf z' hz'
  rw [MvPolynomial.eval₂_rename, hcomp] at heval
  exact heval

/-- One-step nonzero derivative closure, without finiteness assumptions on the
index type. -/
theorem strongRayleighRealPolynomial_pderiv_none_of_ne_zero_arbitrary
    {f : MvPolynomial (Option α) ℝ} (hf : StrongRayleighRealPolynomial f)
    (hder : pderiv none f ≠ 0) : StrongRayleighRealPolynomial (pderiv none f) := by
  classical
  obtain ⟨s, q, hq⟩ := f.exists_finset_rename
  let t : Finset (Option α) := insert none s
  let e : s → t := fun x => ⟨x, Finset.mem_insert_of_mem x.2⟩
  let q' : MvPolynomial t ℝ := MvPolynomial.rename e q
  have hfq : f = MvPolynomial.rename Subtype.val q' := by
    rw [hq]
    dsimp [q']
    rw [MvPolynomial.rename_rename]
    rfl
  have hstableq : StrongRayleighRealPolynomial q' := by
    apply strongRayleighRealPolynomial_of_rename_injective Subtype.val_injective
    rw [← hfq]
    exact hf
  let j : t := ⟨none, Finset.mem_insert_self none s⟩
  have hjeq : pderiv none f = MvPolynomial.rename Subtype.val (pderiv j q') := by
    rw [hfq]
    exact pderiv_rename Subtype.val_injective j q'
  have hderq : pderiv j q' ≠ 0 := by
    intro hzero
    apply hder
    rw [hjeq, hzero, map_zero]
  let e := (Equiv.optionSubtypeNe j).symm
  have hnone : e j = none := by
    apply (Equiv.optionSubtypeNe j).injective
    simp [e]
  have hstablee : StrongRayleighRealPolynomial (MvPolynomial.rename e q') :=
    strongRayleighRealPolynomial_rename e hstableq
  have hdere : pderiv none (MvPolynomial.rename e q') ≠ 0 := by
    rw [← hnone, pderiv_rename e.injective]
    intro hzero
    apply hderq
    apply MvPolynomial.rename_injective e e.injective
    simpa using hzero
  have hstablee' := strongRayleighRealPolynomial_pderiv_none_of_ne_zero hstablee hdere
  have hstable' : StrongRayleighRealPolynomial (pderiv j q') := by
    apply strongRayleighRealPolynomial_of_rename_injective e.injective
    rwa [← pderiv_rename e.injective, hnone]
  rw [hjeq]
  exact strongRayleighRealPolynomial_rename Subtype.val hstable'

end LargestTypicalDegrees.Concentration.Phase6

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {α : Type*}

/-- Every nonzero iterated `none`-partial derivative of a strict real-stable
polynomial is strict real-stable. -/
theorem stableOptionPDerivIter (α : Type*) : StableOptionPDerivIter α := by
  intro r g hg hne
  induction r generalizing g with
  | zero => exact hg
  | succ r ih =>
      have hprev : optionPDerivIter r g ≠ 0 := by
        intro hzero
        apply hne
        rw [optionPDerivIter_succ, hzero, map_zero]
      have hstable : StrongRayleighRealPolynomial (optionPDerivIter r g) := ih g hg hprev
      rw [optionPDerivIter_succ]
      apply strongRayleighRealPolynomial_pderiv_none_of_ne_zero_arbitrary hstable
      simpa [optionPDerivIter_succ] using hne

/-- The original-SR reduction with only stable option-homogenization left as
an explicit input.  This is not a proof of the homogenization input. -/
theorem bblWeightedAdjacentStability_of_strongRayleigh_of_homogenization
    [Fintype α] [DecidableEq α] {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hhom : StableOptionHomogenization α) :
    BBLWeightedAdjacentStability p :=
  bblWeightedAdjacentStability_of_strongRayleigh hSR hhom (stableOptionPDerivIter α)

/-- Adjacent-rank covering from original SR and the sole remaining
homogenization input. -/
theorem adjacentRankCover_of_original_strongRayleigh_of_homogenization
    [Fintype α] [DecidableEq α] (p : PMF (Finset α))
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    [MeasurableSpace (Finset (Option α))]
    [MeasurableSingletonClass (Finset (Option α))]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hhom : StableOptionHomogenization α) :
    AdjacentRankCover p :=
  adjacentRankCover_of_original_strongRayleigh p hSR hhom (stableOptionPDerivIter α)

end LargestTypicalDegrees.Concentration.Phase20
