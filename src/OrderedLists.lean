/-
Finite orderings of a finset and their prefix/remainder equivalence.

This is the combinatorial basis for occupied-site sampling.  No canonical
ordering of the ambient type is used: the sampled list is an additional
random coordinate.
-/
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Card

open Finset List

namespace LargestTypicalDegrees.Concentration.Phase13

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An ordering of `S`, represented by a permutation of its canonical list. -/
abbrev OrderList (S : Finset ι) := {l : List ι // l ∈ S.toList.permutations}

namespace OrderList

lemma perm {S : Finset ι} (l : OrderList S) : l.1 ~ S.toList :=
  List.mem_permutations.mp l.2

lemma nodup {S : Finset ι} (l : OrderList S) : l.1.Nodup :=
  (List.Perm.nodup_iff (perm l)).2 (Finset.nodup_toList S)

lemma toFinset {S : Finset ι} (l : OrderList S) : l.1.toFinset = S := by
  rw [List.toFinset_eq_of_perm _ _ (perm l), Finset.toList_toFinset]

lemma length {S : Finset ι} (l : OrderList S) : l.1.length = S.card :=
  (perm l).length_eq.trans (Finset.length_toList S)

instance nonempty (S : Finset ι) : Nonempty (OrderList S) :=
  ⟨⟨S.toList, List.mem_permutations.mpr (List.Perm.refl _)⟩⟩

lemma card (S : Finset ι) : Fintype.card (OrderList S) = S.card.factorial := by
  classical
  change S.toList.permutations.attach.toFinset.card = S.card.factorial
  rw [List.toFinset_card_of_nodup
    (List.Nodup.attach (List.nodup_permutations _ (Finset.nodup_toList S))),
    List.length_attach, List.length_permutations, Finset.length_toList]

end OrderList

/-- The ordered configurations: a set together with an ordering of it. -/
abbrev OrderedConfiguration (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Σ S : Finset ι, OrderList S

/-- The first `j` entries of the random ordering. -/
def orderedPrefix (j : ℕ) (ω : OrderedConfiguration ι) : List ι := ω.2.1.take j

/-- Nodup lists form a finite type when the site type is finite. -/
abbrev NodupList (ι : Type*) [Fintype ι] [DecidableEq ι] := {l : List ι // l.Nodup}

lemma orderedPrefix_nodup (j : ℕ) (ω : OrderedConfiguration ι) :
    (orderedPrefix j ω).Nodup :=
  (OrderList.nodup ω.2).take

/-- The revealed prefix, packaged in the finite type used for PMF fibers. -/
def orderedNodupPrefix (j : ℕ) (ω : OrderedConfiguration ι) : NodupList ι :=
  ⟨orderedPrefix j ω, orderedPrefix_nodup j ω⟩

lemma orderedNodupPrefix_apply (j : ℕ) (S : Finset ι) (l : OrderList S) :
    orderedNodupPrefix j ⟨S, l⟩ = (⟨l.1.take j, (OrderList.nodup l).take⟩ : NodupList ι) := rfl

lemma orderedPrefix_length_of_le {j : ℕ} {ω : OrderedConfiguration ι}
    (hj : j ≤ ω.1.card) : (orderedPrefix j ω).length = j := by
  rw [orderedPrefix, List.length_take, OrderList.length]
  exact Nat.min_eq_left hj

lemma orderedPrefix_toFinset_subset (j : ℕ) (ω : OrderedConfiguration ι) :
    (orderedPrefix j ω).toFinset ⊆ ω.1 := by
  rw [← OrderList.toFinset ω.2]
  exact Multiset.toFinset_subset.mpr (List.take_sublist j ω.2.1).subset

/-- A nodup list together with an ordering of its complement is an ordering
of the whole set. -/
lemma perm_append_of_toFinset_union {S : Finset ι} {A R : List ι}
    (hA : A.Nodup) (hR : R.Nodup) (hdisj : List.Disjoint A R)
    (hunion : A.toFinset ∪ R.toFinset = S) : A ++ R ~ S.toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq (hA.append hR hdisj)
    (Finset.nodup_toList S)
  rw [List.toFinset_append, hunion, Finset.toList_toFinset]

/-- Dropping a prefix from an ordering leaves an ordering of the set
difference. -/
lemma drop_perm_of_take_eq {S : Finset ι} {j : ℕ} {A : List ι}
    (l : OrderList S) (htake : l.1.take j = A) :
    l.1.drop j ~ (S \ A.toFinset).toList := by
  have hdecomp : A ++ l.1.drop j = l.1 := by
    rw [← htake, List.take_append_drop]
  have hnodup : (A ++ l.1.drop j).Nodup := by
    rw [hdecomp]
    exact OrderList.nodup l
  apply List.perm_of_nodup_nodup_toFinset_eq
    (List.Nodup.of_append_right hnodup) (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  ext y
  simp only [List.mem_toFinset, Finset.mem_sdiff]
  constructor
  · intro hy
    have hyA : y ∉ A := by
      intro hyA
      exact (List.disjoint_left.mp (List.disjoint_of_nodup_append hnodup)) hyA hy
    have hyL : y ∈ l.1 := by
      rw [← hdecomp, List.mem_append]
      exact Or.inr hy
    have hyS : y ∈ S := by
      rw [← OrderList.toFinset l, List.mem_toFinset]
      exact hyL
    exact ⟨hyS, hyA⟩
  · rintro ⟨hyS, hyA⟩
    have hyL : y ∈ l.1 := by
      have hy' : y ∈ l.1.toFinset := by rwa [OrderList.toFinset l]
      exact List.mem_toFinset.mp hy'
    have hy' : y ∈ A ++ l.1.drop j := by rwa [hdecomp]
    rcases List.mem_append.mp hy' with hy | hy
    · exact (hyA hy).elim
    · exact hy

/-- **Prefix/remainder equivalence.**  Orders with a prescribed nodup prefix
are exactly orders of the remaining set, with that prefix reattached. -/
def prefixRemainderEquiv {S : Finset ι} {j : ℕ} {A : List ι}
    (hA : A.Nodup) (hlen : A.length = j) (hsub : A.toFinset ⊆ S) :
    {l : OrderList S // l.1.take j = A} ≃ OrderList (S \ A.toFinset) where
  toFun l := ⟨l.1.1.drop j, by
    rw [List.mem_permutations]
    exact drop_perm_of_take_eq l.1 l.2⟩
  invFun r := ⟨⟨A ++ r.1, by
    rw [List.mem_permutations]
    apply perm_append_of_toFinset_union hA (OrderList.nodup r)
    · apply List.disjoint_left.mpr
      intro a haA haR
      have haR' : a ∈ S \ A.toFinset := by
        rw [← OrderList.toFinset r, List.mem_toFinset]
        exact haR
      exact (Finset.mem_sdiff.mp haR').2 (List.mem_toFinset.mpr haA)
    · rw [OrderList.toFinset r, Finset.union_sdiff_of_subset hsub]⟩, by
      simp [List.take_append, hlen]⟩
  left_inv l := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    calc
      A ++ List.drop j l.1.1 = l.1.1.take j ++ l.1.1.drop j := by rw [l.2]
      _ = l.1.1 := List.take_append_drop _ _
  right_inv r := by
    apply Subtype.ext
    dsimp
    simp [List.drop_append, hlen]

/-- The number of compatible orders depends only on the residual cardinal. -/
lemma card_prefix_fiber {S : Finset ι} {j : ℕ} {A : List ι}
    (hA : A.Nodup) (hlen : A.length = j) (hsub : A.toFinset ⊆ S) :
    Fintype.card {l : OrderList S // l.1.take j = A} = (S \ A.toFinset).card.factorial := by
  rw [Fintype.card_congr (prefixRemainderEquiv hA hlen hsub), OrderList.card]

end LargestTypicalDegrees.Concentration.Phase13
