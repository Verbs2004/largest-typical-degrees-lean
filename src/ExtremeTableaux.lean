import SpechtDegreeInterface

/-!
# Conjugate partitions and the two extreme tableau shapes

The cell posets of the row and column shapes are linearly ordered, so each has
exactly one standard tableau.  Conjugation is transported to ordinary
partitions through the canonical partition/diagram equivalence.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Cells of the one-row ordinary partition are precisely `(0,j)` with `j<n`. -/
theorem mem_indiscrete_partition_diagram {n i j : ℕ} :
    (i, j) ∈ (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1 ↔
      i = 0 ∧ j < n := by
  change (i, j) ∈ partitionToYoungDiagram (Nat.Partition.indiscrete n) ↔ _
  by_cases hn : n = 0
  · subst n
    simp [partitionToYoungDiagram, partitionSortedParts, YoungDiagram.mem_ofRowLens]
  · simp [partitionToYoungDiagram, partitionSortedParts,
      Nat.Partition.indiscrete_parts hn, YoungDiagram.mem_ofRowLens]

/-- The canonical order isomorphism between one-row cells and their labels. -/
noncomputable def indiscreteCellsOrderIso (n : ℕ) :
    (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1.cells ≃o
      Fin (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1.card where
  toFun x := Fin.cast (partitionYoungDiagramEquiv_apply_card (Nat.Partition.indiscrete n)).symm
    ⟨x.1.2, (mem_indiscrete_partition_diagram.mp x.2).2⟩
  invFun y := ⟨(0, y.1), mem_indiscrete_partition_diagram.mpr
    ⟨rfl, (Fin.cast (partitionYoungDiagramEquiv_apply_card
      (Nat.Partition.indiscrete n)) y).2⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (mem_indiscrete_partition_diagram.mp x.2).1.symm
    · rfl
  right_inv y := by
    apply Fin.ext
    rfl
  map_rel_iff' := by
    intro x y
    have hx := (mem_indiscrete_partition_diagram.mp x.2).1
    have hy := (mem_indiscrete_partition_diagram.mp y.2).1
    change x.1.2 ≤ y.1.2 ↔ x ≤ y
    constructor
    · intro h
      exact Prod.mk_le_mk.mpr ⟨by simp [hx, hy], h⟩
    · intro h
      exact h.2

/-- The trivial (one-row) shape has exactly one standard tableau. -/
@[simp] theorem partitionStandardTableauCount_indiscrete (n : ℕ) :
    partitionStandardTableauCount (Nat.Partition.indiscrete n) = 1 := by
  let μ := (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1
  let e := indiscreteCellsOrderIso n
  let T : StandardYoungTableau μ :=
    { entry := e
      bijective := e.bijective
      monotone := e.monotone }
  change StandardYoungTableau.count μ = 1
  rw [StandardYoungTableau.count, Fintype.card_eq_one_iff]
  refine ⟨T, ?_⟩
  intro U
  have hU : StrictMono U.entry := by
    intro x y hxy
    exact lt_of_le_of_ne (U.monotone hxy.le) (fun h => hxy.ne (U.entry_injective h))
  have hf : StrictMono (fun x : Fin μ.card => U.entry (e.symm x)) := by
    exact hU.comp e.symm.strictMono
  apply StandardYoungTableau.ext
  funext x
  have h := congrFun (StrictMono.eq_id hf) (e x)
  rw [e.symm_apply_apply] at h
  exact h

/-- Conjugate an ordinary partition through its Young diagram. -/
noncomputable def partitionConjugate {n : ℕ} (P : Nat.Partition n) : Nat.Partition n :=
  (partitionYoungDiagramEquiv n).symm
    ⟨(partitionYoungDiagramEquiv n P).1.transpose, by
      rw [card_transpose, partitionYoungDiagramEquiv_apply_card]⟩

@[simp] theorem diagram_partitionConjugate {n : ℕ} (P : Nat.Partition n) :
    (partitionYoungDiagramEquiv n (partitionConjugate P)).1 =
      (partitionYoungDiagramEquiv n P).1.transpose := by
  exact congrArg Subtype.val
    ((partitionYoungDiagramEquiv n).apply_symm_apply
      ⟨(partitionYoungDiagramEquiv n P).1.transpose, by
        rw [card_transpose, partitionYoungDiagramEquiv_apply_card]⟩)

/-- Conjugation is an involution on ordinary partitions. -/
@[simp] theorem partitionConjugate_conjugate {n : ℕ} (P : Nat.Partition n) :
    partitionConjugate (partitionConjugate P) = P := by
  apply (partitionYoungDiagramEquiv n).injective
  apply Subtype.ext
  simp only [diagram_partitionConjugate, YoungDiagram.transpose_transpose]

/-- Conjugate partitions have the same standard-tableau degree. -/
@[simp] theorem partitionStandardTableauCount_conjugate {n : ℕ} (P : Nat.Partition n) :
    partitionStandardTableauCount (partitionConjugate P) =
      partitionStandardTableauCount P := by
  unfold partitionStandardTableauCount
  rw [diagram_partitionConjugate, standardTableauCount_transpose]

/-- The sign (one-column) partition, defined as the conjugate row partition. -/
noncomputable def columnPartition (n : ℕ) : Nat.Partition n :=
  partitionConjugate (Nat.Partition.indiscrete n)

/-- The sign shape has exactly one standard tableau. -/
@[simp] theorem partitionStandardTableauCount_columnPartition (n : ℕ) :
    partitionStandardTableauCount (columnPartition n) = 1 := by
  rw [columnPartition, partitionStandardTableauCount_conjugate,
    partitionStandardTableauCount_indiscrete]

/-- The sign partition is an involution exactly when it agrees with the row
partition; this is just conjugation applied to the row shape. -/
@[simp] theorem columnPartition_conjugate (n : ℕ) :
    partitionConjugate (columnPartition n) = Nat.Partition.indiscrete n := by
  rw [columnPartition, partitionConjugate_conjugate]


/-- The partition `1 + ⋯ + 1` of `n`. -/
def onesPartition (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    have h := Multiset.mem_replicate.mp hi
    omega
  parts_sum := by simp

/-- Sorting the all-ones partition gives the list of `n` ones. -/
@[simp] theorem partitionSortedParts_onesPartition (n : ℕ) :
    partitionSortedParts (onesPartition n) = List.replicate n 1 := by
  apply List.Perm.eq_of_sortedGE (partitionSortedParts_sortedGE _)
    (List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl)))
  apply Multiset.coe_eq_coe.mp
  rw [partitionSortedParts, Multiset.sort_eq]
  exact (Multiset.coe_replicate n 1).symm

/-- The all-ones partition has the transpose of the one-row diagram. -/
theorem diagram_onesPartition (n : ℕ) :
    (partitionYoungDiagramEquiv n (onesPartition n)).1 =
      (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1.transpose := by
  ext ⟨i, j⟩
  change (i, j) ∈ partitionToYoungDiagram (onesPartition n) ↔
    (i, j) ∈ (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1.transpose
  rw [YoungDiagram.mem_transpose]
  change (i, j) ∈ partitionToYoungDiagram (onesPartition n) ↔
    (j, i) ∈ (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1
  rw [mem_indiscrete_partition_diagram]
  unfold partitionToYoungDiagram
  simp only [partitionSortedParts_onesPartition]
  rw [YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    simp only [List.length_replicate] at hi
    have hj' : j < 1 := by simpa using hj
    exact ⟨by omega, hi⟩
  · rintro ⟨hj, hi⟩
    refine ⟨by simpa using hi, ?_⟩
    simp only [List.getElem_replicate]
    omega

/-- The column/sign partition is exactly `1 + ⋯ + 1`. -/
theorem columnPartition_eq_onesPartition (n : ℕ) :
    columnPartition n = onesPartition n := by
  apply (partitionYoungDiagramEquiv n).injective
  apply Subtype.ext
  rw [columnPartition, diagram_partitionConjugate]
  exact (diagram_onesPartition n).symm

@[simp] theorem parts_columnPartition (n : ℕ) :
    (columnPartition n).parts = Multiset.replicate n 1 := by
  rw [columnPartition_eq_onesPartition]
  rfl

end

end LargestTypicalDegrees
