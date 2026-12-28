import SymmetricRealCharacterTable
import PartitionKronecker

/-!
# Partition indexing of the arbitrary-rank symmetric character table

Permutation cycle types identify conjugacy classes of `Sym n` with ordinary
partitions of `n`.  The Wedderburn character table has the same finite index
cardinality as the conjugacy classes, so it inherits an actual partition
indexing.  This supplies the index equivalence required by the maximal
Kronecker asymptotic interface.
-/

noncomputable section

open scoped BigOperators Classical
open Finset

namespace LargestTypicalDegrees

local instance instFintypeSymmetricPartitionTable (n : ℕ) :
    Fintype (symmetricRealCharacterTable n).Index :=
  (symmetricRealCharacterTable n).fintypeIndex

/-- The ordinary cycle partition of a permutation, transported to `n`. -/
noncomputable def permPartition {n : ℕ} (g : Sym n) : Nat.Partition n where
  parts := g.partition.parts
  parts_pos := g.partition.parts_pos
  parts_sum := by
    simpa only [Fintype.card_fin] using g.partition.parts_sum

@[simp] theorem parts_permPartition {n : ℕ} (g : Sym n) :
    (permPartition g).parts =
      g.cycleType + Multiset.replicate (n - #g.support) 1 := by
  change g.partition.parts = _
  simpa only [Fintype.card_fin] using (Equiv.Perm.parts_partition (σ := g))

/-- Equality of cycle partitions is exactly conjugacy. -/
theorem permPartition_eq_of_isConj {n : ℕ} {g h : Sym n} :
    IsConj g h ↔ permPartition g = permPartition h := by
  constructor
  · intro hgh
    have hp := Equiv.Perm.partition_eq_of_isConj.mp hgh
    have hparts := congrArg (fun P : (Fintype.card (Fin n)).Partition => P.parts) hp
    apply Nat.Partition.ext
    exact hparts
  · intro hgh
    have hparts := congrArg (fun P : Nat.Partition n => P.parts) hgh
    apply Equiv.Perm.partition_eq_of_isConj.mpr
    apply Nat.Partition.ext
    exact hparts

/-- The cycle partition attached to a conjugacy class. -/
noncomputable def conjClassPartition {n : ℕ} (C : ConjClasses (Sym n)) :
    Nat.Partition n := permPartition (classRep C)

/-- The non-unit parts of an ordinary partition, together with its unit parts,
reconstitute the partition. -/
lemma cycleParts_add_unitParts (P : Nat.Partition n) :
    P.parts.filter (fun a => 2 ≤ a) +
        Multiset.replicate (P.parts.sum - (P.parts.filter (fun a => 2 ≤ a)).sum) 1 =
      P.parts := by
  let m := P.parts.filter (fun a => 2 ≤ a)
  let u := P.parts.filter (fun a => ¬2 ≤ a)
  have hu : u = Multiset.replicate u.card 1 := by
    apply Multiset.eq_replicate_card.2
    intro a ha
    have ha' := Multiset.mem_filter.mp ha
    have hpos := P.parts_pos ha'.1
    omega
  have hsplit : m + u = P.parts :=
    Multiset.filter_add_not (fun a : ℕ => 2 ≤ a) P.parts
  have hsum := congrArg Multiset.sum hsplit
  have husum : u.sum = u.card := by
    rw [hu, Multiset.sum_replicate]
    simp
  have hcard : u.card = P.parts.sum - m.sum := by
    simp only [Multiset.sum_add, husum] at hsum
    omega
  change m + Multiset.replicate (P.parts.sum - m.sum) 1 = P.parts
  rw [← hcard, ← hu]
  exact hsplit

/-- Every ordinary partition is the cycle partition of a permutation. -/
theorem permPartition_surjective {n : ℕ} :
    Function.Surjective (permPartition (n := n)) := by
  intro P
  let m := P.parts.filter (fun a => 2 ≤ a)
  have hm2 : ∀ a ∈ m, 2 ≤ a := by
    intro a ha
    exact (Multiset.mem_filter.mp ha).2
  have hmsum : m.sum ≤ P.parts.sum := by
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.filter_le (fun a => 2 ≤ a) P.parts)
    change m.sum ≤ P.parts.sum
    rw [hu]
    change m.sum ≤ (m + u).sum
    rw [Multiset.sum_add]
    omega
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).2 ⟨by
      simpa only [Fintype.card_fin, P.parts_sum] using hmsum, hm2⟩
  refine ⟨g, ?_⟩
  apply Nat.Partition.ext
  rw [parts_permPartition, hg]
  have hsupp : #g.support = m.sum := by
    rw [← Equiv.Perm.sum_cycleType g, hg]
  rw [hsupp]
  have hP : P.parts.sum = n := P.parts_sum
  have hcount : n - m.sum = P.parts.sum - m.sum := by omega
  rw [hcount]
  exact cycleParts_add_unitParts P

/-- The class-to-cycle-partition map is injective. -/
theorem conjClassPartition_injective {n : ℕ} :
    Function.Injective (conjClassPartition (n := n)) := by
  intro C D hCD
  have hconj : IsConj (classRep C) (classRep D) :=
    permPartition_eq_of_isConj.mpr hCD
  have hmk : ConjClasses.mk (classRep C) = ConjClasses.mk (classRep D) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr hconj
  exact (mk_classRep C).symm.trans (hmk.trans (mk_classRep D))

/-- The class-to-cycle-partition map is surjective. -/
theorem conjClassPartition_surjective {n : ℕ} :
    Function.Surjective (conjClassPartition (n := n)) := by
  intro P
  obtain ⟨g, hg⟩ := permPartition_surjective P
  refine ⟨ConjClasses.mk g, ?_⟩
  have hconj : IsConj (classRep (ConjClasses.mk g)) g :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (mk_classRep (ConjClasses.mk g))
  exact (permPartition_eq_of_isConj.mp hconj).trans hg

/-- Conjugacy classes of the symmetric group are equivalent to ordinary
partitions of its rank. -/
noncomputable def conjClassPartitionEquiv (n : ℕ) :
    ConjClasses (Sym n) ≃ Nat.Partition n :=
  Equiv.ofBijective conjClassPartition
    ⟨conjClassPartition_injective, conjClassPartition_surjective⟩

/-- The index of the Wedderburn character table has the same finite cardinality
as the conjugacy classes. -/
theorem card_symmetricRealCharacterTable_index (n : ℕ) :
    Fintype.card (symmetricRealCharacterTable n).Index =
      Fintype.card (ConjClasses (Sym n)) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (completeFDRepData (Sym n)).card_eq

/-- The actual arbitrary-rank real character table, indexed by ordinary
partitions as required by the maximal-Kronecker interface. -/
noncomputable def symmetricPartitionRealCharacterTable (n : ℕ) :
    PartitionRealCharacterTable n where
  table := symmetricRealCharacterTable n
  indexEquiv := (Fintype.equivOfCardEq (card_symmetricRealCharacterTable_index n)).trans
    (conjClassPartitionEquiv n)

end LargestTypicalDegrees
