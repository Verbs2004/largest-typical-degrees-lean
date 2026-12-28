/-
Stable total-degree Option-homogenization for the integrated strict
strong-Rayleigh predicate.

The analytic input is the ordinary-homogenization theorem from RealRooted;
this module proves the exact bridge to the local polynomial operation.
-/
import OriginalSRBBL
import RealRooted.Hyperbolicity

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {α : Type*}

/-- The integrated upper-half-plane predicate is definitionally the
RealRooted predicate after the standard map/eval identification. -/
theorem mvRealStable_iff_strongRayleighRealPolynomial
    {f : MvPolynomial α ℝ} :
    RealRooted.MvRealStable f ↔ StrongRayleighRealPolynomial f := by
  unfold RealRooted.MvRealStable RealRooted.MvUpperHalfPlaneStable
    RealRooted.MvStableIn RealRooted.complexifyMv StrongRayleighRealPolynomial
  simp only [MvPolynomial.eval_map]
  rfl

lemma ordinaryHomogenization_add {R : Type*} [CommSemiring R]
    (p q : MvPolynomial α R) (d : ℕ) :
    ordinaryHomogenization (p + q) d =
      ordinaryHomogenization p d + ordinaryHomogenization q d := by
  simp only [ordinaryHomogenization, map_add, mul_add]
  rw [Finset.sum_add_distrib]

lemma ordinaryHomogenization_sum {R : Type*} [CommSemiring R] {β : Type*}
    (s : Finset β) (f : β → MvPolynomial α R) (d : ℕ) :
    ordinaryHomogenization (∑ b ∈ s, f b) d =
      ∑ b ∈ s, ordinaryHomogenization (f b) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordinaryHomogenization]
  | @insert b s hb ih => simp [hb, ordinaryHomogenization_add, ih]

lemma ordinaryHomogenization_monomial {R : Type*} [CommSemiring R]
    (d : ℕ) (m : α →₀ ℕ) (a : R) (hm : m.degree ≤ d) :
    ordinaryHomogenization (monomial m a) d =
      monomial (m.mapDomain Option.some + Finsupp.single none (d - m.degree)) a := by
  classical
  unfold ordinaryHomogenization
  simp_rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
  rw [Finset.sum_eq_single m.degree]
  · rw [if_pos rfl, rename_monomial]
    rw [add_comm, monomial_single_add]
  · intro k hk hkm
    simp [hkm]
  · simp [hm]

/-- The two homogenization implementations agree under the support-degree
bound used by the BBL reduction. -/
theorem optionHomogenization_eq_ordinaryHomogenization
    (d : ℕ) (f : MvPolynomial α ℝ)
    (hf : ∀ m ∈ f.support, m.degree ≤ d) :
    optionHomogenization d f = ordinaryHomogenization f d := by
  classical
  unfold optionHomogenization
  conv_rhs => rw [f.as_sum]
  rw [ordinaryHomogenization_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact (ordinaryHomogenization_monomial d m (coeff m f) (hf m hm)).symm

lemma totalDegree_le_of_support_degree_le {d : ℕ} {f : MvPolynomial α ℝ}
    (hf : ∀ m ∈ f.support, m.degree ≤ d) : f.totalDegree ≤ d := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  convert hf m hm using 1 <;> rfl

/-- **Stable Option-homogenization.**  This discharges the exact integrated
closure predicate, with no additional hypotheses. -/
theorem stableOptionHomogenization (α : Type*) : StableOptionHomogenization α := by
  intro d f hf hnn hstable
  have hreal : RealRooted.MvRealStable f :=
    mvRealStable_iff_strongRayleighRealPolynomial.mpr hstable
  have hhom := hreal.ordinaryHomogenization_of_totalDegree_le
    hnn hreal.ne_zero (totalDegree_le_of_support_degree_le hf)
  rw [optionHomogenization_eq_ordinaryHomogenization d f hf]
  exact mvRealStable_iff_strongRayleighRealPolynomial.mp hhom

/-- With homogenization now discharged, the original-SR reduction has exactly
its iterated-derivative closure hypothesis remaining. -/
theorem bblWeightedAdjacentStability_of_strongRayleigh_optionPDerivIter
    [Fintype α] [DecidableEq α] {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hder : StableOptionPDerivIter α) :
    BBLWeightedAdjacentStability p :=
  bblWeightedAdjacentStability_of_strongRayleigh hSR
    (stableOptionHomogenization α) hder

/-- The corresponding covering corollary, again with only derivative closure
left as an explicit hypothesis. -/
theorem adjacentRankCover_of_original_strongRayleigh_optionPDerivIter
    [Fintype α] [DecidableEq α] (p : PMF (Finset α))
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    [MeasurableSpace (Finset (Option α))]
    [MeasurableSingletonClass (Finset (Option α))]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hder : StableOptionPDerivIter α) :
    AdjacentRankCover p :=
  adjacentRankCover_of_original_strongRayleigh p hSR
    (stableOptionHomogenization α) hder

end LargestTypicalDegrees.Concentration.Phase20
