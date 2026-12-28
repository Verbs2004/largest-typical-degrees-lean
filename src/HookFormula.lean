import YoungCorners

/-!
# From the Frobenius row value to the hook-length quotient
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

private theorem nodes_cast_sub (μ : YoungDiagram) {k : ℕ} {i j : Fin k} (hij : i < j) :
    (nodes μ k i : ℚ) - (nodes μ k j : ℚ) = (rowDifference μ i j : ℚ) := by
  have hrow : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
  have hi : (i : ℕ) + 1 ≤ k := by omega
  have hj : (j : ℕ) + 1 ≤ k := by omega
  have hik : ((k - (i : ℕ) - 1 : ℕ) : ℚ) = (k : ℚ) - (i : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - (i : ℕ)), Nat.cast_sub (show (i : ℕ) ≤ k by omega)]
    simp
  have hjk : ((k - (j : ℕ) - 1 : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - (j : ℕ)), Nat.cast_sub (show (j : ℕ) ≤ k by omega)]
    simp
  simp only [nodes, shiftedRow, rowDifference, Nat.cast_add]
  rw [Nat.cast_sub hrow, Nat.cast_sub hij.le, hik, hjk]
  push_cast
  ring

/-- The rational Vandermonde product of shifted rows is the cast of the
natural lower-row difference product. -/
theorem pairProduct_nodes (μ : YoungDiagram) {k : ℕ} :
    pairProduct (fun i => (nodes μ k i : ℚ)) =
      ((∏ r ∈ Finset.range k, ∏ s ∈ Finset.Ico (r + 1) k,
        rowDifference μ r s : ℕ) : ℚ) := by
  simp only [Nat.cast_prod]
  rw [pairProduct, Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  simp only [dif_pos hr]
  refine Finset.prod_bij (fun j hj => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    change r < (j : ℕ) at hj
    rw [Finset.mem_Ico]
    exact ⟨by omega, j.isLt⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro s hs
    rw [Finset.mem_Ico] at hs
    refine ⟨⟨s, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change r < s
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact nodes_cast_sub μ hj

/-- The Frobenius value of a diagram is exactly the hook-length quotient,
as a rational number. -/
theorem frobeniusValue_nodes_eq_hook_quotient (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    frobeniusValue (nodes μ k) = (Nat.factorial μ.card : ℚ) / (hookProduct μ : ℚ) := by
  have hprod := hookProduct_mul_rowDifferences μ hk
  have hposH : 0 < hookProduct μ := by
    apply Finset.prod_pos
    intro rc hrc
    exact hookLength_pos μ hrc
  have hposD : 0 < ∏ r ∈ Finset.range k, ∏ s ∈ Finset.Ico (r + 1) k,
      rowDifference μ r s := by
    apply Finset.prod_pos
    intro r hr
    apply Finset.prod_pos
    intro s hs
    rw [Finset.mem_Ico] at hs
    exact rowDifference_pos (by omega)
  have hH : (hookProduct μ : ℚ) ≠ 0 := by exact_mod_cast hposH.ne'
  have hD : ((∏ r ∈ Finset.range k, ∏ s ∈ Finset.Ico (r + 1) k,
      rowDifference μ r s : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hposD.ne'
  rw [frobeniusValue, nodeSize_nodes μ hk, pairProduct_nodes]
  have hprodQ : (hookProduct μ : ℚ) *
      ((∏ r ∈ Finset.range k, ∏ s ∈ Finset.Ico (r + 1) k,
        rowDifference μ r s : ℕ) : ℚ) =
      ((∏ r ∈ Finset.range k, Nat.factorial (shiftedRow μ k r) : ℕ) : ℚ) := by
    exact_mod_cast hprod
  have hfact : ((∏ r ∈ Finset.range k, Nat.factorial (shiftedRow μ k r) : ℕ) : ℚ) =
      (nodeFactorialProduct (nodes μ k) : ℚ) := by
    simp only [nodeFactorialProduct, nodes, Nat.cast_prod]
    rw [Fin.prod_univ_eq_prod_range
      (fun r => (Nat.factorial (shiftedRow μ k r) : ℚ)) k]
  have hN : (nodeFactorialProduct (nodes μ k) : ℚ) ≠ 0 := by
    have hp : 0 < nodeFactorialProduct (nodes μ k) := by
      apply Finset.prod_pos
      intro i hi
      exact Nat.factorial_pos _
    exact_mod_cast hp.ne'
  rw [hfact] at hprodQ
  field_simp [hH, hD, hN]
  linear_combination hprodQ

end LargestTypicalDegrees
