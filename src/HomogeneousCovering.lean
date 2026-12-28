/-
The homogeneous coupling step: stochastic order plus a one-rank difference
upgrades a coupling to Boolean one-site covering.
-/
import RankCovering

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coupling supported on coordinatewise inclusion. -/
def PMFOrderCoupling (ν ρ : PMF (Finset ι)) : Prop :=
  ∃ π : PMF (Finset ι × Finset ι),
    π.map Prod.fst = ν ∧ π.map Prod.snd = ρ ∧
      ∀ z, π z ≠ 0 → z.2 ⊆ z.1

/-- A configuration PMF concentrated on one cardinality. -/
def HasFixedRank (ν : PMF (Finset ι)) (k : ℕ) : Prop :=
  ∀ S, ν S ≠ 0 → S.card = k

lemma CoversByOne.subset {S T : Finset ι} (h : CoversByOne S T) : T ⊆ S := by
  obtain ⟨i, hi, rfl⟩ := h
  exact Finset.subset_insert i T

lemma pmf_fst_atom_ne_zero {ν : PMF (Finset ι)} {π : PMF (Finset ι × Finset ι)}
    (hfst : π.map Prod.fst = ν) {z : Finset ι × Finset ι} (hz : π z ≠ 0) :
    ν z.1 ≠ 0 := by
  rw [← hfst, PMF.map_apply]
  intro hzero
  have h := ENNReal.tsum_eq_zero.mp hzero z
  simp only [Prod.fst] at h
  exact hz (by simpa using h)

lemma pmf_snd_atom_ne_zero {ρ : PMF (Finset ι)} {π : PMF (Finset ι × Finset ι)}
    (hsnd : π.map Prod.snd = ρ) {z : Finset ι × Finset ι} (hz : π z ≠ 0) :
    ρ z.2 ≠ 0 := by
  rw [← hsnd, PMF.map_apply]
  intro hzero
  have h := ENNReal.tsum_eq_zero.mp hzero z
  simp only [Prod.snd] at h
  exact hz (by simpa using h)

lemma coversByOne_of_subset_of_card_succ {S T : Finset ι}
    (hsub : T ⊆ S) (hcard : S.card = T.card + 1) : CoversByOne S T := by
  have hdiffcard : (S \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    simp
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiffcard
  refine ⟨i, ?_, ?_⟩
  · have hiT : i ∈ S \ T := by rw [hi]; simp
    exact (Finset.mem_sdiff.mp hiT).2
  · have hUnion := Finset.union_sdiff_of_subset hsub
    rw [hi] at hUnion
    exact hUnion.symm.trans (by simp [Finset.union_comm])

/-- **Homogeneity turns an order coupling into a covering coupling.**  Ranks
`k+1` and `k` force every ordered pair in the coupling to differ by exactly
one site. -/
theorem pmfCovering_of_orderCoupling_of_fixedRanks {ν ρ : PMF (Finset ι)} {k : ℕ}
    (hν : HasFixedRank ν (k + 1)) (hρ : HasFixedRank ρ k)
    (hcoupling : PMFOrderCoupling ν ρ) : PMFCovering ν ρ := by
  rcases hcoupling with ⟨π, hfst, hsnd, hsupported⟩
  refine ⟨π, hfst, hsnd, fun z hz => ?_⟩
  apply coversByOne_of_subset_of_card_succ (hsupported z hz)
  rw [hν z.1 (pmf_fst_atom_ne_zero hfst hz),
    hρ z.2 (pmf_snd_atom_ne_zero hsnd hz)]

end LargestTypicalDegrees.Concentration.Phase7
