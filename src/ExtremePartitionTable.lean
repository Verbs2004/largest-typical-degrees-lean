import ExtremeRepresentations
import SymmetricPartitionCharacterTable

/-!
# Canonical extreme indices of the symmetric partition character table

The Phase 3 partition indexing was arbitrary.  Here it is adjusted at two
points so that the actual trivial representation is indexed by the row
partition and the actual sign representation by the column partition.
-/

noncomputable section

open scoped BigOperators Classical
open CategoryTheory

namespace LargestTypicalDegrees

/-- Swap two target values of an equivalence while preserving another selected
source point. -/
noncomputable def twoPointEquiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (a b : α) (P Q : β) : α ≃ β :=
  let e₁ := e.trans (Equiv.swap (e a) P)
  e₁.trans (Equiv.swap (e₁ b) Q)

@[simp] theorem twoPointEquiv_apply_right {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (a b : α) (P Q : β) :
    twoPointEquiv e a b P Q b = Q := by
  exact Equiv.swap_apply_left _ _

@[simp] theorem twoPointEquiv_apply_left {α β : Type*} [DecidableEq β]
    (e : α ≃ β) {a b : α} (hab : a ≠ b) {P Q : β} (hPQ : P ≠ Q) :
    twoPointEquiv e a b P Q a = P := by
  let e₁ := e.trans (Equiv.swap (e a) P)
  have he₁a : e₁ a = P := by exact Equiv.swap_apply_left _ _
  have he₁b : e₁ b ≠ P := by
    intro h
    apply hab
    apply e₁.injective
    rw [he₁a, h]
  change Equiv.swap (e₁ b) Q (e₁ a) = P
  rw [he₁a]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he₁b) hPQ

/-- One selected point of an equivalence can be assigned a prescribed target. -/
noncomputable def onePointEquiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (a : α) (P : β) : α ≃ β :=
  e.trans (Equiv.swap (e a) P)

@[simp] theorem onePointEquiv_apply {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (a : α) (P : β) : onePointEquiv e a P a = P := by
  exact Equiv.swap_apply_left _ _

/-- Trivial and sign representations are nonisomorphic in rank at least two. -/
theorem not_nonempty_trivial_iso_sign {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (trivialComplexFDRep (Sym n) ≅ signFDRep n) := by
  rintro ⟨i⟩
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have := congrArg Fin.val h
    simp [x, y] at this
  let g : Sym n := Equiv.swap x y
  have hρ := FDRep.Iso.conj_ρ i g
  have hz := congrArg (fun L : Module.End ℂ ℂ => L (1 : ℂ)) hρ
  have hsign : Equiv.Perm.sign g = -1 := by
    dsimp [g]
    exact Equiv.Perm.sign_swap hxy
  change signRepresentation n g (1 : ℂ) =
    (FDRep.isoToLinearEquiv i).conj LinearMap.id (1 : ℂ) at hz
  rw [LinearEquiv.conj_id] at hz
  change signRepresentation n g (1 : ℂ) = (1 : ℂ) at hz
  rw [signRepresentation_apply, hsign] at hz
  norm_num at hz

/-- The trivial and sign indices differ in rank at least two. -/
theorem trivialIndex_ne_signIndex {n : ℕ} (hn : 2 ≤ n)
    (D : CompleteFDRepData (Sym n)) (hG : Ambivalent (Sym n)) :
    D.trivialIndex hG ≠ signIndex D hG := by
  intro h
  have ht := D.trivialIndex_spec hG
  have hs := signIndex_spec D hG
  rw [h] at ht
  exact not_nonempty_trivial_iso_sign hn ⟨ht.some.trans hs.some.symm⟩

/-- The row partition differs from its conjugate column partition in rank at
least two. -/
theorem indiscrete_ne_columnPartition {n : ℕ} (hn : 2 ≤ n) :
    Nat.Partition.indiscrete n ≠ columnPartition n := by
  intro h
  let μ := (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1
  have hn0 : n ≠ 0 := by omega
  have hrows : μ.rowLens = [n] := by
    change (partitionToYoungDiagram (Nat.Partition.indiscrete n)).rowLens = [n]
    rw [rowLens_partitionToYoungDiagram]
    simp [partitionSortedParts, Nat.Partition.indiscrete_parts hn0]
  have hheight : μ.colLen 0 = 1 := by
    rw [← YoungDiagram.length_rowLens, hrows]
    simp
  have hfirst : μ.rowLen 0 = n := by
    have hg := YoungDiagram.get_rowLens (μ := μ) (i := 0)
      (h := by rw [hrows]; simp)
    simpa [hrows] using hg.symm
  have hd := congrArg (fun P : Nat.Partition n => (partitionYoungDiagramEquiv n P).1) h
  change μ = (partitionYoungDiagramEquiv n (columnPartition n)).1 at hd
  rw [columnPartition, diagram_partitionConjugate] at hd
  have hc := congrArg (fun ν : YoungDiagram => ν.colLen 0) hd
  rw [YoungDiagram.colLen_transpose, hheight, hfirst] at hc
  omega

/-- The symmetric partition character table with the actual trivial and sign
representations placed at their combinatorial row and column indices. -/
noncomputable def extremeSymmetricPartitionRealCharacterTable (n : ℕ) :
    PartitionRealCharacterTable n := by
  let D := completeFDRepData (Sym n)
  let hG := ambivalent_sym n
  let e := (symmetricPartitionRealCharacterTable n).indexEquiv
  exact {
    table := (symmetricPartitionRealCharacterTable n).table
    indexEquiv := if hn : 2 ≤ n then
        twoPointEquiv e (D.trivialIndex hG) (signIndex D hG)
          (Nat.Partition.indiscrete n) (columnPartition n)
      else
        onePointEquiv e (D.trivialIndex hG) (Nat.Partition.indiscrete n) }

@[simp] theorem extremeSymmetricPartitionRealCharacterTable_trivial_index (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv
        ((completeFDRepData (Sym n)).trivialIndex (ambivalent_sym n)) =
      Nat.Partition.indiscrete n := by
  unfold extremeSymmetricPartitionRealCharacterTable
  by_cases hn : 2 ≤ n
  · simp only [hn, dite_true]
    exact twoPointEquiv_apply_left _ (trivialIndex_ne_signIndex hn _ _)
      (indiscrete_ne_columnPartition hn)
  · simp only [hn, dite_false]
    exact onePointEquiv_apply _ _ _

@[simp] theorem extremeSymmetricPartitionRealCharacterTable_sign_index {n : ℕ}
    (hn : 2 ≤ n) :
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv
        (signIndex (completeFDRepData (Sym n)) (ambivalent_sym n)) = columnPartition n := by
  unfold extremeSymmetricPartitionRealCharacterTable
  simp only [hn, dite_true]
  exact twoPointEquiv_apply_right _ _ _ _ _

@[simp] theorem extremeSymmetricPartitionRealCharacterTable_sign_index_of_lt_two
    {n : ℕ} (hn : n < 2) :
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv
        (signIndex (completeFDRepData (Sym n)) (ambivalent_sym n)) = columnPartition n := by
  have hn0 : n = 0 ∨ n = 1 := by omega
  rcases hn0 with rfl | rfl
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

@[simp] theorem extremeSymmetricPartitionRealCharacterTable_symm_trivial (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
        (Nat.Partition.indiscrete n) =
      (completeFDRepData (Sym n)).trivialIndex (ambivalent_sym n) := by
  apply (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.injective
  rw [Equiv.apply_symm_apply, extremeSymmetricPartitionRealCharacterTable_trivial_index]

@[simp] theorem extremeSymmetricPartitionRealCharacterTable_symm_sign (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm (columnPartition n) =
      signIndex (completeFDRepData (Sym n)) (ambivalent_sym n) := by
  apply (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.injective
  rw [Equiv.apply_symm_apply]
  by_cases hn : 2 ≤ n
  · exact (extremeSymmetricPartitionRealCharacterTable_sign_index hn).symm
  · exact (extremeSymmetricPartitionRealCharacterTable_sign_index_of_lt_two (n := n) (by omega)).symm

/-- Representation degree equals tableau count at the row index of the
canonically adjusted table. -/
theorem extremeSymmetric_trivial_degree (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
        ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
          (Nat.Partition.indiscrete n)) = 1 := by
  let D := completeFDRepData (Sym n)
  have hi := extremeSymmetricPartitionRealCharacterTable_trivial_index n
  have hinv : (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
      (Nat.Partition.indiscrete n) = D.trivialIndex (ambivalent_sym n) := by
    apply (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.injective
    rw [Equiv.apply_symm_apply, hi]
  rw [hinv]
  exact D.degree_trivialIndex (ambivalent_sym n)

/-- Representation degree equals tableau count at the column index of the
canonically adjusted table. -/
theorem extremeSymmetric_sign_degree (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
        ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
          (columnPartition n)) = 1 := by
  let D := completeFDRepData (Sym n)
  have hi : (extremeSymmetricPartitionRealCharacterTable n).indexEquiv
      (signIndex D (ambivalent_sym n)) = columnPartition n := by
    by_cases hn : 2 ≤ n
    · exact extremeSymmetricPartitionRealCharacterTable_sign_index hn
    · exact extremeSymmetricPartitionRealCharacterTable_sign_index_of_lt_two (by omega)
  have hinv : (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
      (columnPartition n) = signIndex D (ambivalent_sym n) := by
    apply (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.injective
    rw [Equiv.apply_symm_apply, hi]
  rw [hinv]
  exact degree_signIndex D (ambivalent_sym n)

/-- The adjusted trivial index has exactly the combinatorial tableau degree. -/
theorem extremeSymmetric_trivial_degree_eq_tableauCount (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
        ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
          (Nat.Partition.indiscrete n)) =
      partitionStandardTableauCount (Nat.Partition.indiscrete n) := by
  rw [extremeSymmetric_trivial_degree, partitionStandardTableauCount_indiscrete]

/-- The adjusted sign index has exactly the combinatorial tableau degree. -/
theorem extremeSymmetric_sign_degree_eq_tableauCount (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
        ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
          (columnPartition n)) = partitionStandardTableauCount (columnPartition n) := by
  rw [extremeSymmetric_sign_degree, partitionStandardTableauCount_columnPartition]

end LargestTypicalDegrees
