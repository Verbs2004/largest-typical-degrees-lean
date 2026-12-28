/-
Contiguity of the rank support of a Poisson-binomial law and of every finite
strong-Rayleigh count.  The proof uses positive and optional coordinates in
the accepted root-Bernoulli realization.
-/
import RankCovering

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates forced to occur by parameter one. -/
noncomputable def forcedSites (q : ι → Set.Icc (0 : ℝ) 1) : Finset ι :=
  Finset.univ.filter fun i => (q i : ℝ) = 1

/-- Coordinates that can occur, namely those with nonzero parameter. -/
noncomputable def possibleSites (q : ι → Set.Icc (0 : ℝ) 1) : Finset ι :=
  Finset.univ.filter fun i => (q i : ℝ) ≠ 0

lemma forcedSites_subset_possibleSites (q : ι → Set.Icc (0 : ℝ) 1) :
    forcedSites q ⊆ possibleSites q := by
  intro i hi
  simp only [forcedSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [possibleSites, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hi]
  norm_num

lemma bernoulliWeight_ne_zero_iff_forced_subset_possible
    (q : ι → Set.Icc (0 : ℝ) 1) (T : Finset ι) :
    bernoulliSubsetWeight (fun i => (q i : ℝ)) T ≠ 0 ↔
      forcedSites q ⊆ T ∧ T ⊆ possibleSites q := by
  unfold bernoulliSubsetWeight subsetWeight
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨hsuccess, hfailure⟩
    constructor
    · intro i hi
      simp only [forcedSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiT
      have hiC : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
      have h := hfailure i hiC
      change 1 - (q i : ℝ) ≠ 0 at h
      rw [hi] at h
      exact h (sub_self 1)
    · intro i hiT
      simp only [possibleSites, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsuccess i hiT
  · rintro ⟨hforced, hpossible⟩
    constructor
    · intro i hiT
      have hi := hpossible hiT
      simpa only [possibleSites, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    · intro i hiC
      have hiT : i ∉ T := Finset.mem_compl.mp hiC
      have hi : (q i : ℝ) ≠ 1 := by
        intro hi1
        apply hiT
        apply hforced
        simp only [forcedSites, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi1
      have hle := (q i).property.2
      exact sub_ne_zero.mpr (Ne.symm hi)

lemma independentConfiguration_ne_zero_iff (q : ι → Set.Icc (0 : ℝ) 1)
    (T : Finset ι) :
    independentBernoulliConfigurationPMF q T ≠ 0 ↔
      forcedSites q ⊆ T ∧ T ⊆ possibleSites q := by
  rw [← bernoulliWeight_ne_zero_iff_forced_subset_possible]
  constructor
  · intro h hw
    apply h
    unfold independentBernoulliConfigurationPMF
    rw [bernoulliSubsetPMF_apply, hw]
    simp
  · intro hw h
    apply hw
    unfold independentBernoulliConfigurationPMF at h
    rw [bernoulliSubsetPMF_apply] at h
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (bernoulliSubsetWeight_nonneg
      (fun i => (q i).property.1) (fun i => (q i).property.2) T)

/-- Exact positive-rank interval for an independent-Bernoulli configuration. -/
theorem hasRankMass_independent_iff (q : ι → Set.Icc (0 : ℝ) 1) (k : ℕ) :
    HasRankMass (independentBernoulliConfigurationPMF q) k ↔
      (forcedSites q).card ≤ k ∧ k ≤ (possibleSites q).card := by
  constructor
  · rintro ⟨T, hcard, hT⟩
    have hpos : independentBernoulliConfigurationPMF q T ≠ 0 :=
      (PMF.mem_support_iff _ _).mp hT
    have hbounds := (independentConfiguration_ne_zero_iff q T).mp hpos
    rw [← hcard]
    exact ⟨Finset.card_le_card hbounds.1, Finset.card_le_card hbounds.2⟩
  · rintro ⟨hlow, hhigh⟩
    have hforced := forcedSites_subset_possibleSites q
    have hcardDiff : (possibleSites q \ forcedSites q).card =
        (possibleSites q).card - (forcedSites q).card :=
      Finset.card_sdiff_of_subset hforced
    have hn : k - (forcedSites q).card ≤ (possibleSites q \ forcedSites q).card := by
      rw [hcardDiff]
      exact Nat.sub_le_sub_right hhigh _
    obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq hn
    let T := forcedSites q ∪ U
    have hUT : U ⊆ possibleSites q := hU.trans (Finset.sdiff_subset)
    have hdisj : Disjoint (forcedSites q) U := by
      apply Finset.disjoint_left.mpr
      intro i hiF hiU
      have hi := hU hiU
      exact (Finset.mem_sdiff.mp hi).2 hiF
    have hcardT : T.card = k := by
      dsimp [T]
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      exact Nat.add_sub_of_le hlow
    have hforcedT : forcedSites q ⊆ T := by
      dsimp [T]
      exact Finset.subset_union_left
    have hTP : T ⊆ possibleSites q := by
      dsimp [T]
      exact Finset.union_subset hforced hUT
    refine ⟨T, hcardT, (PMF.mem_support_iff _ _).mpr ?_⟩
    exact (independentConfiguration_ne_zero_iff q T).mpr ⟨hforcedT, hTP⟩

/-- Positive ranks have no internal gaps. -/
def RankSupportContiguous (p : PMF (Finset ι)) : Prop :=
  ∀ a k b, HasRankMass p a → HasRankMass p b → a ≤ k → k ≤ b → HasRankMass p k

theorem rankSupportContiguous_independent (q : ι → Set.Icc (0 : ℝ) 1) :
    RankSupportContiguous (independentBernoulliConfigurationPMF q) := by
  intro a k b ha hb hak hkb
  rw [hasRankMass_independent_iff] at ha hb ⊢
  exact ⟨ha.1.trans hak, hkb.trans hb.2⟩

/-- **Contiguous rank support of every finite strong-Rayleigh law.** -/
theorem rankSupportContiguous_of_strongRayleigh {p : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    RankSupportContiguous p := by
  let r := rootBernoulliConfigurationPMF hSR
  let q := rootBernoulliParameters hSR
  have hcount : totalCountPMF r = totalCountPMF p :=
    rootBernoulliCountPMF_eq_totalCountPMF hSR
  have htransfer (k : ℕ) : HasRankMass r k ↔ HasRankMass p k := by
    rw [hasRankMass_iff_totalCountPMF_ne_zero, hasRankMass_iff_totalCountPMF_ne_zero,
      hcount]
  intro a k b ha hb hak hkb
  apply (htransfer k).mp
  exact rankSupportContiguous_independent q a k b
    ((htransfer a).mpr ha) ((htransfer b).mpr hb) hak hkb

end LargestTypicalDegrees.Concentration.Phase7
