/-
Integrated finite homogeneous negative association from pairwise negative
correlation (Borcea--Brändén--Liggett, Theorem 4.8).
-/
import WeightPairwiseNA

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cross-multiplied pairwise condition is ordinary nonpositive covariance
of the two occupancy indicators. -/
lemma weightPairwiseNC_iff_cov {μ : Finset ι → ℝ} :
    WeightPairwiseNC μ ↔
      ∀ i j : ι, i ≠ j → weightCov μ (weightInd i) (weightInd j) ≤ 0 := by
  constructor
  · intro h i j hij
    rw [weightCov_ind_left_eq]
    exact sub_nonpos.mpr (h i j hij)
  · intro h i j hij
    have hc := h i j hij
    rw [weightCov_ind_left_eq] at hc
    exact sub_nonpos.mp hc

/-- Upgrade pairwise hypotheses to the one-coordinate class used by the full
multivariate induction. -/
def WeightPairwiseClass.toFederMihailClass {d : ℕ}
    (C : WeightPairwiseClass ι d) : WeightFederMihailClass ι d where
  mem := C.mem
  nonneg := C.nonneg
  fixedRank := C.fixedRank
  closed_zero := C.closed_zero
  closed_one := C.closed_one
  cna1 := fun μ hμ => weightCNA1_of_weightPairwiseClass C hμ

/-- **Finite homogeneous Feder--Mihail / BBL Theorem 4.8.** Nonnegative
fixed-rank weights, closure under coordinate conditioning, and pairwise
negative correlation imply full negative association at the integrated PMF
`NegativeAssociation` definition. -/
theorem negativeAssociation_of_weightPairwiseClass {d : ℕ}
    (C : WeightPairwiseClass ι d)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    {p : PMF (Finset ι)} (hp : C.mem (configurationWeight p)) :
    NegativeAssociation p :=
  negativeAssociation_of_weightFederMihailClass C.toFederMihailClass hp

/-- Data-only form of `negativeAssociation_of_weightPairwiseClass`. -/
theorem negativeAssociation_of_pairwiseClass_data {d : ℕ}
    (P : (Finset ι → ℝ) → Prop)
    (hnn : ∀ μ, P μ → ∀ S, 0 ≤ μ S)
    (hrank : ∀ μ, P μ → WeightFixedRank d μ)
    (hzero : ∀ μ, P μ → ∀ e, P (weightCondZero e μ))
    (hone : ∀ μ, P μ → ∀ e, P (weightCondOne e μ))
    (hpair : ∀ μ, P μ → WeightPairwiseNC μ)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    {p : PMF (Finset ι)} (hp : P (configurationWeight p)) :
    NegativeAssociation p := by
  let C : WeightPairwiseClass ι d := {
    mem := P
    nonneg := hnn
    fixedRank := hrank
    closed_zero := hzero
    closed_one := hone
    pairwise := hpair
  }
  exact negativeAssociation_of_weightPairwiseClass C hp

end LargestTypicalDegrees.Concentration.Phase16
