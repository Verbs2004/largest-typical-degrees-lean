import PlancherelRSK

/-!
# A direct hook-length bound on Plancherel side events

This is independent of RSK.  It controls an individual low-information shape,
not by a generic height estimate, but by the product of hooks in its first row
or column.
-/

open scoped BigOperators

namespace LargestTypicalDegrees.SideLength

noncomputable section
attribute [local instance] Classical.propDecidable

open LargestTypicalDegrees

/-- The arm alone gives a lower bound for every hook in the first row. -/
theorem rowLen_sub_le_hookLength (μ : YoungDiagram) {c : ℕ}
    (hc : c < μ.rowLen 0) : μ.rowLen 0 - c ≤ hookLength μ 0 c := by
  have hcell : (0, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr hc
  have hcol : 0 < μ.colLen c := μ.mem_iff_lt_colLen.mp hcell
  unfold hookLength
  omega

/-- The product of first-row hooks is at least `λ₁!`. -/
theorem factorial_row0_le_prod_hooks (μ : YoungDiagram) :
    Nat.factorial (μ.rowLen 0) ≤
      ∏ c ∈ Finset.range (μ.rowLen 0), hookLength μ 0 c := by
  calc
    Nat.factorial (μ.rowLen 0) = (μ.rowLen 0).descFactorial (μ.rowLen 0) :=
      (Nat.descFactorial_self _).symm
    _ = ∏ c ∈ Finset.range (μ.rowLen 0), (μ.rowLen 0 - c) :=
      Nat.descFactorial_eq_prod_range _ _
    _ ≤ ∏ c ∈ Finset.range (μ.rowLen 0), hookLength μ 0 c := by
      apply Finset.prod_le_prod (fun c hc => Nat.zero_le _)
      intro c hc
      exact rowLen_sub_le_hookLength μ (Finset.mem_range.mp hc)

/-- The first-row hook product divides into the full hook product; in
particular it is no larger, since all remaining hooks are at least one. -/
theorem prod_row0_hooks_le_hookProduct (μ : YoungDiagram) :
    (∏ c ∈ Finset.range (μ.rowLen 0), hookLength μ 0 c) ≤ hookProduct μ := by
  calc
    (∏ c ∈ Finset.range (μ.rowLen 0), hookLength μ 0 c) =
        ∏ rc ∈ μ.row 0, hookLength μ rc.1 rc.2 := by
      rw [YoungDiagram.row_eq_prod, Finset.prod_product]
      simp
    _ ≤ ∏ rc ∈ μ.cells, hookLength μ rc.1 rc.2 := by
      apply Finset.prod_le_prod_of_subset_of_one_le
        (fun rc hrc => (YoungDiagram.mem_row_iff.mp hrc).1)
        (fun rc hrc => Nat.zero_le _)
      intro rc hrc hnot
      exact hookLength_pos μ hrc
    _ = hookProduct μ := rfl

/-- The full hook product is at least the factorial of the first-row length. -/
theorem factorial_row0_le_hookProduct (μ : YoungDiagram) :
    Nat.factorial (μ.rowLen 0) ≤ hookProduct μ :=
  (factorial_row0_le_prod_hooks μ).trans (prod_row0_hooks_le_hookProduct μ)

/-- Any `k ≤ λ₁` has `k! ≤ hookProduct μ`. -/
theorem factorial_le_hookProduct_of_le_row0 (μ : YoungDiagram) {k : ℕ}
    (hk : k ≤ μ.rowLen 0) : Nat.factorial k ≤ hookProduct μ :=
  (Nat.factorial_le hk).trans (factorial_row0_le_hookProduct μ)

/-- Hook-product form of the standard-tableau Plancherel weight. -/
theorem plancherelWeight_eq_hook_quotient (μ : YoungDiagram) :
    plancherelWeight μ =
      (Nat.factorial μ.card : ℝ) / (hookProduct μ : ℝ) ^ 2 := by
  have hH : 0 < hookProduct μ := hookProduct_pos μ
  have hN : (Nat.factorial μ.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos μ.card).ne'
  have hH0 : (hookProduct μ : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have h := standardTableauCount_mul_hookProduct μ (k := μ.colLen 0) le_rfl
  have hR : (StandardYoungTableau.count μ : ℝ) * (hookProduct μ : ℝ) =
      (Nat.factorial μ.card : ℝ) := by exact_mod_cast h
  apply (div_eq_div_iff hN (pow_ne_zero 2 hH0)).2
  calc
    (StandardYoungTableau.count μ : ℝ) ^ 2 * (hookProduct μ : ℝ) ^ 2 =
        ((StandardYoungTableau.count μ : ℝ) * (hookProduct μ : ℝ)) ^ 2 := by ring
    _ = (Nat.factorial μ.card : ℝ) ^ 2 := by rw [hR]
    _ = (Nat.factorial μ.card : ℝ) * Nat.factorial μ.card := by ring

/-- Individual Plancherel mass bound when the first row has length at least
`k`. -/
theorem plancherelWeight_le_of_le_row0 (μ : YoungDiagram) {k : ℕ}
    (hk : k ≤ μ.rowLen 0) :
    plancherelWeight μ ≤
      (Nat.factorial μ.card : ℝ) / (Nat.factorial k : ℝ) ^ 2 := by
  rw [plancherelWeight_eq_hook_quotient]
  have hkpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hle : (Nat.factorial k : ℝ) ≤ hookProduct μ := by
    exact_mod_cast factorial_le_hookProduct_of_le_row0 μ hk
  have hsq : (Nat.factorial k : ℝ) ^ 2 ≤ (hookProduct μ : ℝ) ^ 2 :=
    pow_le_pow_left₀ hkpos.le hle 2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hkpos) hsq

/-- Individual Plancherel mass bound when the first column has length at
least `k`, by conjugation. -/
theorem plancherelWeight_le_of_le_col0 (μ : YoungDiagram) {k : ℕ}
    (hk : k ≤ μ.colLen 0) :
    plancherelWeight μ ≤
      (Nat.factorial μ.card : ℝ) / (Nat.factorial k : ℝ) ^ 2 := by
  have hkt : k ≤ μ.transpose.rowLen 0 := by
    simpa only [YoungDiagram.rowLen_transpose] using hk
  have h := plancherelWeight_le_of_le_row0 μ.transpose hkt
  simpa only [plancherelWeight_transpose, card_transpose] using h

end

end LargestTypicalDegrees.SideLength
