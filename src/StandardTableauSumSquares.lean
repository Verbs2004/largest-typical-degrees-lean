import ForwardCornerRecurrence
import PartitionYoungDiagram

/-!
# The sum of squared standard-tableau counts

Corner addition and deletion give a bijection between the two double sums in
the forward and backward branching recurrences.  Their combination is the
classical identity `∑ (f ^ λ) ^ 2 = n!`, proved here without assuming RSK.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Addable-corner pairs, reindexed as removable-corner pairs. -/
noncomputable def cornerAddRemoveEquiv (n k : ℕ) :
    (Σ μ : {μ : YoungDiagram // μ.card = n},
      {r : Fin k // addableRow μ r}) ≃
    (Σ ν : {ν : YoungDiagram // ν.card = n + 1},
      {r : Fin k // cornerRow ν r}) where
  toFun x :=
    ⟨⟨addCorner x.1.1 x.2.property, by simp [addCorner_card, x.1.property]⟩,
      ⟨x.2.1, cornerRow_addCorner _ x.2.property⟩⟩
  invFun x :=
    ⟨⟨removeCorner x.1.1 x.2.property, by
        rw [removeCorner_card, x.1.property]
        omega⟩,
      ⟨x.2.1, addableRow_removeCorner _ x.2.property⟩⟩
  left_inv x := by
    rcases x with ⟨μ, r⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact removeCorner_addCorner μ.1 r.property
    · apply (Subtype.heq_iff_coe_eq (fun z => by
        dsimp
        rw [removeCorner_addCorner])).mpr
      rfl
  right_inv x := by
    rcases x with ⟨ν, r⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact addCorner_removeCorner ν.1 r.property
    · apply (Subtype.heq_iff_coe_eq (fun z => by
        dsimp
        rw [addCorner_removeCorner])).mpr
      rfl


/-- The unique fixed-cardinality diagram in rank zero has one standard
tableau. -/
theorem standardTableauCount_eq_one_of_card_eq_zero {μ : YoungDiagram}
    (hμ : μ.card = 0) : StandardYoungTableau.count μ = 1 := by
  have hempty : μ = ⊥ := by
    apply YoungDiagram.ext
    exact Finset.card_eq_zero.mp hμ
  subst μ
  have hcard : (⊥ : YoungDiagram).card = 0 := by rfl
  have hle := colLen_le_card (⊥ : YoungDiagram) 0
  rw [hcard] at hle
  have h := standardTableauCount_mul_hookProduct (⊥ : YoungDiagram) (k := 0) hle
  rw [hcard] at h
  simpa [hookProduct, YoungDiagram.cells_bot] using h

/-- The double sum obtained by adding a corner is the double sum obtained by
removing a corner. -/
theorem corner_double_sum (n k : ℕ) :
    (∑ μ : {μ : YoungDiagram // μ.card = n},
      ∑ r : {r : Fin k // addableRow μ r},
        StandardYoungTableau.count (addCorner μ r.property) *
          StandardYoungTableau.count μ) =
    ∑ ν : {ν : YoungDiagram // ν.card = n + 1},
      ∑ r : {r : Fin k // cornerRow ν r},
        StandardYoungTableau.count ν *
          StandardYoungTableau.count (removeCorner ν r.property) := by
  classical
  let F : (Σ μ : {μ : YoungDiagram // μ.card = n},
      {r : Fin k // addableRow μ r}) → ℕ := fun x =>
    StandardYoungTableau.count (addCorner x.1.1 x.2.property) *
      StandardYoungTableau.count x.1.1
  let G : (Σ ν : {ν : YoungDiagram // ν.card = n + 1},
      {r : Fin k // cornerRow ν r}) → ℕ := fun x =>
    StandardYoungTableau.count x.1.1 *
      StandardYoungTableau.count (removeCorner x.1.1 x.2.property)
  change (∑ μ, ∑ r, F ⟨μ, r⟩) = ∑ ν, ∑ r, G ⟨ν, r⟩
  rw [← Fintype.sum_sigma F, ← Fintype.sum_sigma G]
  apply Fintype.sum_equiv (cornerAddRemoveEquiv n k)
  intro x
  rcases x with ⟨μ, r⟩
  dsimp [F, G, cornerAddRemoveEquiv]
  rw [removeCorner_addCorner]

/-- **Sum of squared standard-tableau counts**, proved by forward and backward
corner branching. -/
theorem sum_standardTableauCount_sq (n : ℕ) :
    (∑ μ : {μ : YoungDiagram // μ.card = n},
      (StandardYoungTableau.count μ) ^ 2) = n.factorial := by
  classical
  induction n with
  | zero =>
      letI : Unique {μ : YoungDiagram // μ.card = 0} :=
        { default := ⟨⊥, by simp⟩
          uniq := fun μ => Subtype.ext (YoungDiagram.ext (Finset.card_eq_zero.mp μ.property)) }
      rw [Fintype.sum_unique]
      have hc := standardTableauCount_eq_one_of_card_eq_zero
        (default : {μ : YoungDiagram // μ.card = 0}).property
      rw [hc]
      simp
  | succ n ih =>
      let k := n + 2
      have hforward (μ : {μ : YoungDiagram // μ.card = n}) :
          (n + 1) * StandardYoungTableau.count μ =
            ∑ r : {r : Fin k // addableRow μ r},
              StandardYoungTableau.count (addCorner μ r.property) := by
        have h := standardTableauCount_mul_add_one_eq_sum_addCorner μ.1 (k := k)
          (lt_of_le_of_lt (colLen_le_card μ.1 0) (by rw [μ.property]; simp [k]))
        simpa only [μ.property] using h
      have hbackward (ν : {ν : YoungDiagram // ν.card = n + 1}) :
          StandardYoungTableau.count ν =
            ∑ r : {r : Fin k // cornerRow ν r},
              StandardYoungTableau.count (removeCorner ν r.property) := by
        apply StandardYoungTableau.count_eq_sum_removeCorner
        · exact (colLen_le_card ν.1 0).trans (by rw [ν.property]; simp [k])
        · rw [ν.property]
          omega
      have hmain :
          (n + 1) * (∑ μ : {μ : YoungDiagram // μ.card = n},
            (StandardYoungTableau.count μ) ^ 2) =
          ∑ ν : {ν : YoungDiagram // ν.card = n + 1},
            (StandardYoungTableau.count ν) ^ 2 := by
        calc
          (n + 1) * (∑ μ : {μ : YoungDiagram // μ.card = n},
              (StandardYoungTableau.count μ) ^ 2) =
              ∑ μ : {μ : YoungDiagram // μ.card = n},
                (n + 1) * (StandardYoungTableau.count μ) ^ 2 := by
            rw [Finset.mul_sum]
          _ = ∑ μ : {μ : YoungDiagram // μ.card = n},
              ∑ r : {r : Fin k // addableRow μ r},
                StandardYoungTableau.count (addCorner μ r.property) *
                  StandardYoungTableau.count μ := by
            apply Finset.sum_congr rfl
            intro μ hμ
            rw [← Finset.sum_mul, ← hforward μ]
            ring
          _ = ∑ ν : {ν : YoungDiagram // ν.card = n + 1},
              ∑ r : {r : Fin k // cornerRow ν r},
                StandardYoungTableau.count ν *
                  StandardYoungTableau.count (removeCorner ν r.property) :=
            corner_double_sum n k
          _ = ∑ ν : {ν : YoungDiagram // ν.card = n + 1},
              (StandardYoungTableau.count ν) ^ 2 := by
            apply Finset.sum_congr rfl
            intro ν hν
            rw [← Finset.mul_sum, ← hbackward ν]
            ring
      rw [ih] at hmain
      rw [Nat.factorial_succ]
      exact hmain.symm

/-- The same identity indexed by ordinary partitions. -/
theorem sum_partitionStandardTableauCount_sq (n : ℕ) :
    (∑ P : Nat.Partition n, (partitionStandardTableauCount P) ^ 2) = n.factorial := by
  classical
  calc
    (∑ P : Nat.Partition n, (partitionStandardTableauCount P) ^ 2) =
        ∑ μ : {μ : YoungDiagram // μ.card = n},
          (StandardYoungTableau.count μ) ^ 2 := by
      apply Fintype.sum_equiv (partitionYoungDiagramEquiv n)
      intro P
      rfl
    _ = n.factorial := sum_standardTableauCount_sq n

end

end LargestTypicalDegrees
