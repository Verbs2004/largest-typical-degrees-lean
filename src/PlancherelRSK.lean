import IncreasingSubsequence
import StandardTableauCongr
import HookLengthLog

/-!
# Plancherel tails and the exact RSK interface

The permutation counting is proved in `IncreasingSubsequence`.  This file
defines the actual standard-tableau Plancherel weights and derives their row
and column tail bounds from a precisely stated RSK/first-row equivalence.
No such equivalence is asserted as a proved result here.
-/

open scoped BigOperators
open Function

namespace LargestTypicalDegrees.SideLength

noncomputable section
attribute [local instance] Classical.propDecidable

open LargestTypicalDegrees

/-- The standard-tableau Plancherel weight of a Young diagram. -/
noncomputable def plancherelWeight (μ : YoungDiagram) : ℝ :=
  (StandardYoungTableau.count μ : ℝ) ^ 2 / Nat.factorial μ.card

@[simp] theorem plancherelWeight_pos (μ : YoungDiagram) : 0 < plancherelWeight μ := by
  have hc : 0 < StandardYoungTableau.count μ := standardTableauCount_pos μ
  unfold plancherelWeight
  positivity

@[simp] theorem plancherelWeight_transpose (μ : YoungDiagram) :
    plancherelWeight μ.transpose = plancherelWeight μ := by
  simp [plancherelWeight, standardTableauCount_transpose, card_transpose]

/-- The weight is exactly `exp (-I_n)`. -/
theorem plancherelWeight_eq_exp_neg_information (μ : YoungDiagram) :
    plancherelWeight μ = Real.exp (-tableauInformation μ) := by
  have hc : (StandardYoungTableau.count μ : ℝ) ≠ 0 := by
    exact_mod_cast (standardTableauCount_pos μ).ne'
  have hn : (Nat.factorial μ.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos μ.card).ne'
  have hlog : Real.log (plancherelWeight μ) = -tableauInformation μ := by
    rw [plancherelWeight, Real.log_div (pow_ne_zero 2 hc) hn, Real.log_pow]
    unfold tableauInformation
    push_cast
    ring
  rw [← hlog, Real.exp_log (plancherelWeight_pos μ)]

/-- Plancherel mass of a finite event on diagrams of rank `n`. -/
noncomputable def plancherelEventTail (n : ℕ) (P : YoungDiagramOf n → Prop) : ℝ :=
  ∑ μ : YoungDiagramOf n, if P μ then plancherelWeight μ.1 else 0

/-- Plancherel mass of diagrams whose first row has length at least `k`. -/
noncomputable def plancherelRowTail (n k : ℕ) : ℝ :=
  plancherelEventTail n (fun μ => k ≤ μ.1.rowLen 0)

/-- Plancherel mass of diagrams whose first column has length at least `k`. -/
noncomputable def plancherelColTail (n k : ℕ) : ℝ :=
  plancherelEventTail n (fun μ => k ≤ μ.1.colLen 0)

/-- A point in an event has at most the event's total mass. -/
theorem plancherelWeight_le_eventTail {n : ℕ} {P : YoungDiagramOf n → Prop}
    (μ : YoungDiagramOf n) (hμ : P μ) :
    plancherelWeight μ.1 ≤ plancherelEventTail n P := by
  classical
  unfold plancherelEventTail
  have h := Finset.single_le_sum
    (f := fun ν : YoungDiagramOf n => if P ν then plancherelWeight ν.1 else 0)
    (fun ν (_hν : ν ∈ Finset.univ) => by
      split_ifs
      · exact (plancherelWeight_pos ν.1).le
      · exact le_rfl)
    (Finset.mem_univ μ)
  simpa [hμ] using h

/-- Transposition on fixed-rank Young diagrams. -/
noncomputable def transposeDiagramOf (n : ℕ) : YoungDiagramOf n ≃ YoungDiagramOf n where
  toFun μ := ⟨μ.1.transpose, by rw [card_transpose, μ.2]⟩
  invFun μ := ⟨μ.1.transpose, by rw [card_transpose, μ.2]⟩
  left_inv μ := by apply Subtype.ext; exact YoungDiagram.transpose_transpose μ.1
  right_inv μ := by apply Subtype.ext; exact YoungDiagram.transpose_transpose μ.1

/-- Conjugation symmetry identifies column and row tails. -/
theorem plancherelColTail_eq_rowTail (n k : ℕ) :
    plancherelColTail n k = plancherelRowTail n k := by
  classical
  unfold plancherelColTail plancherelRowTail plancherelEventTail
  apply Fintype.sum_equiv (transposeDiagramOf n)
  intro μ
  by_cases h : k ≤ μ.1.colLen 0
  · have ht : k ≤ (μ.1.transpose).rowLen 0 := by
      simpa only [YoungDiagram.rowLen_transpose] using h
    simp [h, ht, transposeDiagramOf]
  · have ht : ¬ k ≤ (μ.1.transpose).rowLen 0 := by
      simpa only [YoungDiagram.rowLen_transpose] using h
    simp [h, ht, transposeDiagramOf]

/-- Unnormalized Plancherel count of a first-row event. -/
def plancherelRowCount (n k : ℕ) : ℕ :=
  ∑ μ : YoungDiagramOf n,
    if k ≤ μ.1.rowLen 0 then StandardYoungTableau.count μ.1 ^ 2 else 0

/-- The real row tail is the natural count divided by `n!`. -/
theorem plancherelRowTail_eq_count (n k : ℕ) :
    plancherelRowTail n k = (plancherelRowCount n k : ℝ) / Nat.factorial n := by
  classical
  unfold plancherelRowTail plancherelEventTail plancherelRowCount
  calc
    _ = ∑ μ : YoungDiagramOf n,
          (if k ≤ μ.1.rowLen 0 then (StandardYoungTableau.count μ.1 : ℝ) ^ 2 else 0) /
            Nat.factorial n := by
      apply Finset.sum_congr rfl
      intro μ hμ
      rw [plancherelWeight, μ.2]
      split_ifs <;> simp
    _ = (∑ μ : YoungDiagramOf n,
          if k ≤ μ.1.rowLen 0 then (StandardYoungTableau.count μ.1 : ℝ) ^ 2 else 0) /
            Nat.factorial n := by rw [Finset.sum_div]
    _ = _ := by norm_cast

/-- The pairs of standard tableaux of a common fixed-rank shape. -/
abbrev RSKTableauPairs (n : ℕ) := Σ μ : YoungDiagramOf n,
    StandardYoungTableau μ.1 × StandardYoungTableau μ.1

/-- The exact RSK input required for the side-length lemma: a bijection with
pairs of standard tableaux, together with the first-row/LIS characterization.
This is a structure of proof obligations, not an asserted global instance. -/
structure RSKFirstRowEquivalence where
  rsk (n : ℕ) : Equiv.Perm (Fin n) ≃ RSKTableauPairs n
  firstRow (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ (rsk n σ).1.1.rowLen 0 ↔ HasIncreasingSubsequence σ k

/-- Diagram-tableau pairs whose common shape has first row at least `k`. -/
abbrev RSKRowPairs (n k : ℕ) :=
  {x : RSKTableauPairs n // k ≤ x.1.1.rowLen 0}

/-- RSK transports the LIS event exactly to the first-row event. -/
noncomputable def rskBadEquiv (R : RSKFirstRowEquivalence) (n k : ℕ) :
    HasIncreasingSubsequence.Bad n k ≃ RSKRowPairs n k :=
  Equiv.subtypeEquiv (R.rsk n) (fun σ => (R.firstRow n σ k).symm)

@[simp] theorem card_rskRowPairs (n k : ℕ) :
    Fintype.card (RSKRowPairs n k) = plancherelRowCount n k := by
  classical
  calc
    Fintype.card (RSKRowPairs n k) =
        Fintype.card (Σ μ : YoungDiagramOf n,
          {_pq : StandardYoungTableau μ.1 × StandardYoungTableau μ.1 //
            k ≤ μ.1.rowLen 0}) :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
    _ = ∑ μ : YoungDiagramOf n,
          Fintype.card {_pq : StandardYoungTableau μ.1 × StandardYoungTableau μ.1 //
            k ≤ μ.1.rowLen 0} := Fintype.card_sigma
    _ = plancherelRowCount n k := by
      unfold plancherelRowCount
      apply Finset.sum_congr rfl
      intro μ hμ
      by_cases h : k ≤ μ.1.rowLen 0 <;>
        simp [h, StandardYoungTableau.count, pow_two]

/-- The sharp standard-tableau/RSK row-law identity. -/
theorem plancherelRowCount_eq_bad (R : RSKFirstRowEquivalence) (n k : ℕ) :
    plancherelRowCount n k = Fintype.card (HasIncreasingSubsequence.Bad n k) := by
  rw [← card_rskRowPairs, ← Fintype.card_congr (rskBadEquiv R n k)]

/-- Plancherel's first-row law is the uniform LIS law, given the exact RSK
interface. -/
theorem plancherelRowTail_eq_uniform_bad (R : RSKFirstRowEquivalence) (n k : ℕ) :
    plancherelRowTail n k =
      (Fintype.card (HasIncreasingSubsequence.Bad n k) : ℝ) / Nat.factorial n := by
  rw [plancherelRowTail_eq_count, plancherelRowCount_eq_bad R]

/-- Every permutation has the empty increasing subsequence. -/
noncomputable def badZeroEquiv (n : ℕ) :
    HasIncreasingSubsequence.Bad n 0 ≃ Equiv.Perm (Fin n) where
  toFun σ := σ.1
  invFun σ := ⟨σ, ⟨fun i => Fin.elim0 i, by intro i; exact Fin.elim0 i,
    by intro i; exact Fin.elim0 i⟩⟩
  left_inv σ := rfl
  right_inv σ := rfl

@[simp] theorem card_bad_zero (n : ℕ) :
    Fintype.card (HasIncreasingSubsequence.Bad n 0) = Nat.factorial n := by
  rw [Fintype.card_congr (badZeroEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- The Burnside identity, as a corollary of the exact RSK interface at
`k = 0`. -/
theorem sum_standardTableauCount_sq_of_rsk (R : RSKFirstRowEquivalence) (n : ℕ) :
    (∑ μ : YoungDiagramOf n, StandardYoungTableau.count μ.1 ^ 2) = Nat.factorial n := by
  have h := plancherelRowCount_eq_bad R n 0
  unfold plancherelRowCount at h
  simp only [Nat.zero_le, if_true] at h
  rw [h, card_bad_zero]

/-- Total standard-tableau Plancherel mass is one, given the same RSK input. -/
theorem sum_plancherelWeight_of_rsk (R : RSKFirstRowEquivalence) (n : ℕ) :
    (∑ μ : YoungDiagramOf n, plancherelWeight μ.1) = 1 := by
  have hN : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  calc
    (∑ μ : YoungDiagramOf n, plancherelWeight μ.1) =
        (∑ μ : YoungDiagramOf n, (StandardYoungTableau.count μ.1 : ℝ) ^ 2) /
          Nat.factorial n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro μ hμ
      rw [plancherelWeight, μ.2]
    _ = 1 := by
      simp only [← Nat.cast_pow, ← Nat.cast_sum]
      rw [sum_standardTableauCount_sq_of_rsk R]
      exact div_self hN

/-- The paper's sharp exponential Plancherel first-row tail bound. -/
theorem plancherelRowTail_le_exponential (R : RSKFirstRowEquivalence) {n k : ℕ}
    (hk : k ≤ n) :
    plancherelRowTail n k ≤ (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
  rw [plancherelRowTail_eq_uniform_bad R]
  exact HasIncreasingSubsequence.uniform_bad_le_exponential hk

/-- The same bound for the first column, by conjugation. -/
theorem plancherelColTail_le_exponential (R : RSKFirstRowEquivalence) {n k : ℕ}
    (hk : k ≤ n) :
    plancherelColTail n k ≤ (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
  rw [plancherelColTail_eq_rowTail]
  exact plancherelRowTail_le_exponential R hk

end

end LargestTypicalDegrees.SideLength
