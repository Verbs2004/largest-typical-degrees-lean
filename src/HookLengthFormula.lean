import HookFormula
import StandardTableau

/-!
# The standard-tableau hook-length formula
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

private theorem count_bot : StandardYoungTableau.count (⊥ : YoungDiagram) = 1 := by
  let T : StandardYoungTableau (⊥ : YoungDiagram) :=
    { entry := fun x => (Finset.notMem_empty x.1 x.2).elim
      bijective := by
        constructor
        · intro x
          exact (Finset.notMem_empty x.1 x.2).elim
        · intro y
          exact Fin.elim0 y
      monotone := by
        intro x
        exact (Finset.notMem_empty x.1 x.2).elim }
  rw [StandardYoungTableau.count, Fintype.card_eq_one_iff]
  refine ⟨T, ?_⟩
  intro U
  apply StandardYoungTableau.ext
  funext x
  exact (Finset.notMem_empty x.1 x.2).elim

/-- The number of standard tableaux is the Frobenius row value. -/
theorem standardTableauCount_eq_frobeniusValue (μ : YoungDiagram) :
    ∀ {k : ℕ}, μ.colLen 0 ≤ k →
      (StandardYoungTableau.count μ : ℚ) = frobeniusValue (nodes μ k) := by
  generalize hn : μ.card = n
  induction n using Nat.strong_induction_on generalizing μ with
  | h n ih =>
      intro k hk
      by_cases hn0 : n = 0
      · have hμ : μ = ⊥ := by
          apply YoungDiagram.ext
          exact Finset.card_eq_zero.mp (hn.trans hn0)
        subst μ
        rw [frobeniusValue_nodes_eq_hook_quotient _ hk, count_bot]
        simp only [hookProduct, YoungDiagram.cells_bot, Finset.prod_empty,
          Nat.cast_one, div_one]
        change (1 : ℚ) = (Nat.factorial 0 : ℚ)
        norm_num
      · have hc : 0 < μ.card := by omega
        rw [StandardYoungTableau.count_eq_sum_removeCorner μ hk hc,
          frobeniusValue_eq_sum_removeCorner μ hk hc]
        simp only [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hlt : (removeCorner μ r.property).card < n := by
          rw [removeCorner_card]
          omega
        have hk' : (removeCorner μ r.property).colLen 0 ≤ k := by
          apply colLen_zero_le_of_rowLen_eq_zero
          have hz : μ.rowLen k = 0 := rowLen_eq_zero_of_ge_height μ hk
          have hne : k ≠ (r : ℕ) := by omega
          rw [removeCorner_rowLen_of_ne r.property hne, hz]
        exact ih _ hlt (removeCorner μ r.property) rfl hk'

/-- **Hook-length formula**, as an exact natural-number product. -/
theorem standardTableauCount_mul_hookProduct (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    StandardYoungTableau.count μ * hookProduct μ = Nat.factorial μ.card := by
  have h := standardTableauCount_eq_frobeniusValue μ hk
  rw [frobeniusValue_nodes_eq_hook_quotient μ hk] at h
  have hpos : 0 < hookProduct μ := by
    apply Finset.prod_pos
    intro rc hrc
    exact hookLength_pos μ hrc
  have hne : (hookProduct μ : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h' := congrArg (fun x : ℚ => x * (hookProduct μ : ℚ)) h
  rw [div_mul_cancel₀ _ hne] at h'
  exact_mod_cast h'

/-- **Hook-length formula**, in quotient form. -/
theorem standardTableauCount_eq_hook_quotient (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    (StandardYoungTableau.count μ : ℚ) = (Nat.factorial μ.card : ℚ) / (hookProduct μ : ℚ) := by
  rw [standardTableauCount_eq_frobeniusValue μ hk,
    frobeniusValue_nodes_eq_hook_quotient μ hk]

/-- **Hook-length formula**, using natural-number division. -/
theorem standardTableauCount_eq_factorial_div_hookProduct (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    StandardYoungTableau.count μ = Nat.factorial μ.card / hookProduct μ := by
  have hpos : 0 < hookProduct μ := by
    apply Finset.prod_pos
    intro rc hrc
    exact hookLength_pos μ hrc
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (standardTableauCount_mul_hookProduct μ hk)

end LargestTypicalDegrees
