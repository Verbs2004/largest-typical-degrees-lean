import StandardTableau

/-!
# Ordinary partitions and Young diagrams

Mathlib represents an ordinary partition by a multiset of positive parts and a
Young diagram by a finite lower set of cells.  This file supplies the canonical
rank-preserving equivalence between the two models.  The row lengths are
sorted in weakly decreasing order.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- Package the cells of a Young diagram by row and by position within the row. -/
noncomputable def cellsRowEquiv (μ : YoungDiagram) :
    μ.cells ≃ Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i) where
  toFun x :=
    ⟨⟨x.1.1, lt_of_lt_of_le (μ.mem_iff_lt_colLen.mp x.2)
        (μ.colLen_anti 0 x.1.2 (Nat.zero_le _))⟩,
      ⟨x.1.2, μ.mem_iff_lt_rowLen.mp x.2⟩⟩
  invFun x :=
    ⟨(x.1.1, x.2.1), μ.mem_iff_lt_rowLen.mpr x.2.2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Sigma.ext (by apply Fin.ext; rfl)
    exact (Fin.heq_ext_iff rfl).2 rfl

private theorem sum_map_range_aux (f : ℕ → ℕ) (k : ℕ) :
    (List.map f (List.range k)).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- The number of cells is the sum of the row lengths. -/
theorem sum_rowLens (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  have hcard : μ.card = ∑ i : Fin (μ.colLen 0), μ.rowLen i := by
    calc
      μ.card = Fintype.card μ.cells := by
        rw [Fintype.card_coe]
      _ = Fintype.card (Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) :=
        Fintype.card_congr (cellsRowEquiv μ)
      _ = ∑ i : Fin (μ.colLen 0), μ.rowLen i := by simp
  rw [hcard, Fin.sum_univ_eq_sum_range]
  exact sum_map_range_aux μ.rowLen (μ.colLen 0)

/-- The number of cells in a diagram constructed from row lengths is the sum
of those lengths. -/
theorem card_ofRowLens {w : List ℕ} {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) : (YoungDiagram.ofRowLens w hw).card = w.sum := by
  rw [← sum_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

/-- The parts of an ordinary partition, sorted into weakly decreasing order. -/
def partitionSortedParts {n : ℕ} (P : Nat.Partition n) : List ℕ :=
  P.parts.sort (· ≥ ·)

theorem partitionSortedParts_sortedGE {n : ℕ} (P : Nat.Partition n) :
    (partitionSortedParts P).SortedGE := by
  exact List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort P.parts (· ≥ ·))

theorem partitionSortedParts_pos {n : ℕ} (P : Nat.Partition n) :
    ∀ x ∈ partitionSortedParts P, 0 < x := by
  intro x hx
  exact P.parts_pos (by simpa only [partitionSortedParts, Multiset.mem_sort] using hx)

theorem partitionSortedParts_sum {n : ℕ} (P : Nat.Partition n) : (partitionSortedParts P).sum = n := by
  have h := congrArg Multiset.sum (Multiset.sort_eq P.parts (· ≥ ·))
  simpa only [Multiset.sum_coe, P.parts_sum, partitionSortedParts] using h

/-- The Young diagram whose rows are the sorted parts of an ordinary partition. -/
def partitionToYoungDiagram {n : ℕ} (P : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (partitionSortedParts P) (partitionSortedParts_sortedGE P)

@[simp] theorem card_partitionToYoungDiagram {n : ℕ} (P : Nat.Partition n) :
    (partitionToYoungDiagram P).card = n := by
  rw [partitionToYoungDiagram, card_ofRowLens (partitionSortedParts_pos P),
    partitionSortedParts_sum P]

@[simp] theorem rowLens_partitionToYoungDiagram {n : ℕ} (P : Nat.Partition n) :
    (partitionToYoungDiagram P).rowLens = partitionSortedParts P := by
  exact YoungDiagram.rowLens_ofRowLens_eq_self (partitionSortedParts_pos P)


/-- The ordinary partition associated to a Young diagram of known rank. -/
def youngDiagramToPartition {n : ℕ} (μ : {μ : YoungDiagram // μ.card = n}) :
    Nat.Partition n where
  parts := μ.1.rowLens
  parts_pos := fun {_} hi => μ.1.pos_of_mem_rowLens _ hi
  parts_sum := by
    rw [Multiset.sum_coe, sum_rowLens]
    exact μ.2

theorem partitionSortedParts_youngDiagramToPartition {n : ℕ}
    (μ : {μ : YoungDiagram // μ.card = n}) :
    partitionSortedParts (youngDiagramToPartition μ) = μ.1.rowLens := by
  apply List.Perm.eq_of_sortedGE (partitionSortedParts_sortedGE _) μ.1.rowLens_sorted
  apply Multiset.coe_eq_coe.mp
  exact Multiset.sort_eq (μ.1.rowLens : Multiset ℕ) (· ≥ ·)

/-- Canonical rank-preserving equivalence between ordinary partitions and Young
diagrams.  This is computable, as in the earlier integration API. -/
def partitionYoungDiagramEquiv (n : ℕ) :
    Nat.Partition n ≃ {μ : YoungDiagram // μ.card = n} where
  toFun P := ⟨partitionToYoungDiagram P, card_partitionToYoungDiagram P⟩
  invFun μ := youngDiagramToPartition μ
  left_inv P := by
    apply Nat.Partition.ext
    change ((partitionToYoungDiagram P).rowLens : Multiset ℕ) = P.parts
    rw [rowLens_partitionToYoungDiagram P]
    exact Multiset.sort_eq P.parts (· ≥ ·)
  right_inv μ := by
    apply Subtype.ext
    change partitionToYoungDiagram (youngDiagramToPartition μ) = μ.1
    unfold partitionToYoungDiagram
    simp only [partitionSortedParts_youngDiagramToPartition]
    exact YoungDiagram.ofRowLens_to_rowLens_eq_self

@[simp] theorem partitionYoungDiagramEquiv_apply_diagram {n : ℕ}
    (P : Nat.Partition n) :
    ((partitionYoungDiagramEquiv n P : {μ : YoungDiagram // μ.card = n}) : YoungDiagram) =
      partitionToYoungDiagram P := rfl

@[simp] theorem partitionYoungDiagramEquiv_apply_card {n : ℕ}
    (P : Nat.Partition n) :
    (partitionYoungDiagramEquiv n P).1.card = n :=
  (partitionYoungDiagramEquiv n P).2

@[simp] theorem partitionYoungDiagramEquiv_symm_apply_parts {n : ℕ}
    (μ : {μ : YoungDiagram // μ.card = n}) :
    ((partitionYoungDiagramEquiv n).symm μ).parts = μ.1.rowLens := rfl

/-- Number of standard tableaux attached directly to an ordinary partition. -/
noncomputable def partitionStandardTableauCount {n : ℕ} (P : Nat.Partition n) : ℕ :=
  StandardYoungTableau.count (partitionYoungDiagramEquiv n P).1

@[simp] theorem partitionStandardTableauCount_def {n : ℕ} (P : Nat.Partition n) :
    partitionStandardTableauCount P = StandardYoungTableau.count (partitionToYoungDiagram P) := rfl

/-- Fixed-rank Young diagrams form a finite type, transported from ordinary partitions. -/
noncomputable instance fintypeDiagramsOfCard (n : ℕ) :
    Fintype {μ : YoungDiagram // μ.card = n} :=
  Fintype.ofEquiv (Nat.Partition n) (partitionYoungDiagramEquiv n)

/-- The ordinary partition number also counts Young diagrams of a fixed rank. -/
theorem card_diagramsOfCard (n : ℕ) :
    Fintype.card {μ : YoungDiagram // μ.card = n} = Fintype.card (Nat.Partition n) :=
  (Fintype.card_congr (partitionYoungDiagramEquiv n)).symm


/-!
## Compatibility with the Phase 4 integration API

The following names expose the earlier integration API as aliases and proved
simp lemmas for the single canonical equivalence above.  No second equivalence
between partitions and Young diagrams is constructed.
-/

/-- A list indexed by an initial segment sums to the corresponding finite sum. -/
lemma sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  exact sum_map_range_aux f n

/-- Phase 4 name for the row-length sum formula. -/
lemma rowLens_sum (μ : YoungDiagram) : μ.rowLens.sum = μ.card :=
  sum_rowLens μ

/-- Young diagrams with a prescribed number of cells. -/
abbrev YoungDiagramOf (n : ℕ) := {μ : YoungDiagram // μ.card = n}

/-- The ordinary partition whose parts are the row lengths of a Young diagram. -/
def partitionOfYoungDiagram (μ : YoungDiagram) : Nat.Partition μ.card :=
  youngDiagramToPartition ⟨μ, rfl⟩

@[simp] lemma parts_partitionOfYoungDiagram (μ : YoungDiagram) :
    (partitionOfYoungDiagram μ).parts = μ.rowLens := rfl

/-- Phase 4 name for decreasingly sorted partition parts. -/
def decreasingParts {n : ℕ} (P : Nat.Partition n) : List ℕ :=
  partitionSortedParts P

lemma decreasingParts_sorted {n : ℕ} (P : Nat.Partition n) :
    (decreasingParts P).SortedGE :=
  partitionSortedParts_sortedGE P

lemma decreasingParts_pos {n : ℕ} (P : Nat.Partition n) :
    ∀ a ∈ decreasingParts P, 0 < a :=
  partitionSortedParts_pos P

lemma decreasingParts_sum {n : ℕ} (P : Nat.Partition n) :
    (decreasingParts P).sum = n :=
  partitionSortedParts_sum P

/-- Phase 4 name for the Young diagram with rows given by a partition. -/
def youngDiagramOfPartition {n : ℕ} (P : Nat.Partition n) : YoungDiagram :=
  partitionToYoungDiagram P

lemma rowLens_youngDiagramOfPartition {n : ℕ} (P : Nat.Partition n) :
    (youngDiagramOfPartition P).rowLens = decreasingParts P :=
  rowLens_partitionToYoungDiagram P

lemma card_youngDiagramOfPartition {n : ℕ} (P : Nat.Partition n) :
    (youngDiagramOfPartition P).card = n :=
  card_partitionToYoungDiagram P

/-- Phase 4 name for the row partition of a fixed-rank Young diagram. -/
def partitionOfYoungDiagramOf {n : ℕ} (μ : YoungDiagramOf n) : Nat.Partition n :=
  youngDiagramToPartition μ

@[simp] lemma partitionYoungDiagramEquiv_apply_val {n : ℕ} (P : Nat.Partition n) :
    (partitionYoungDiagramEquiv n P).1 = youngDiagramOfPartition P := rfl

@[simp] lemma partitionYoungDiagramEquiv_symm_parts {n : ℕ} (μ : YoungDiagramOf n) :
    ((partitionYoungDiagramEquiv n).symm μ).parts = μ.1.rowLens := rfl

/-- The two independently developed diagram constructors are definitionally equal. -/
lemma youngDiagramOfPartition_eq_partitionToYoungDiagram {n : ℕ} (P : Nat.Partition n) :
    youngDiagramOfPartition P = partitionToYoungDiagram P := rfl

/-- The two independently developed inverse constructors are definitionally equal. -/
lemma partitionOfYoungDiagramOf_eq_youngDiagramToPartition {n : ℕ} (μ : YoungDiagramOf n) :
    partitionOfYoungDiagramOf μ = youngDiagramToPartition μ := rfl

end LargestTypicalDegrees
