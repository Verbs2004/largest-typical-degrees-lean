import HookLengthFormula

/-!
# Logarithmic form of the hook-length formula
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- Every hook product is positive. -/
theorem hookProduct_pos (μ : YoungDiagram) : 0 < hookProduct μ := by
  apply Finset.prod_pos
  intro rc hrc
  exact hookLength_pos μ hrc

/-- Every Young diagram has a positive number of standard tableaux. -/
theorem standardTableauCount_pos (μ : YoungDiagram) :
    0 < StandardYoungTableau.count μ := by
  have h := standardTableauCount_mul_hookProduct μ (k := μ.colLen 0) le_rfl
  by_contra hn
  have hz : StandardYoungTableau.count μ = 0 := by omega
  rw [hz, zero_mul] at h
  exact (Nat.factorial_pos μ.card).ne h

/-- The real logarithm of a hook product is the sum of the cell logarithms. -/
theorem log_hookProduct (μ : YoungDiagram) :
    Real.log (hookProduct μ : ℝ) =
      ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) := by
  simp only [hookProduct, Nat.cast_prod]
  apply Real.log_prod
  intro rc hrc
  have hp := hookLength_pos μ hrc
  exact_mod_cast hp.ne'

/-- Logarithmic hook-length formula used by the information/energy estimates. -/
theorem log_standardTableauCount (μ : YoungDiagram) :
    Real.log (StandardYoungTableau.count μ : ℝ) =
      Real.log (Nat.factorial μ.card : ℝ) -
        ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) := by
  have hp := standardTableauCount_pos μ
  have hH := hookProduct_pos μ
  have h := standardTableauCount_mul_hookProduct μ (k := μ.colLen 0) le_rfl
  have hreal : (StandardYoungTableau.count μ : ℝ) * (hookProduct μ : ℝ) =
      (Nat.factorial μ.card : ℝ) := by exact_mod_cast h
  have hlog := congrArg Real.log hreal
  have hc : (StandardYoungTableau.count μ : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hH0 : (hookProduct μ : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [Real.log_mul hc hH0, log_hookProduct] at hlog
  linarith

/-- Plancherel information attached to the standard-tableau degree. -/
noncomputable def tableauInformation (μ : YoungDiagram) : ℝ :=
  Real.log (Nat.factorial μ.card : ℝ) - 2 * Real.log (StandardYoungTableau.count μ : ℝ)

/-- The information plus `log n!` is exactly twice the logarithmic hook sum. -/
theorem tableauInformation_eq_two_log_hookProduct (μ : YoungDiagram) :
    tableauInformation μ = 2 * ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) -
      Real.log (Nat.factorial μ.card : ℝ) := by
  rw [tableauInformation, log_standardTableauCount]
  ring

end LargestTypicalDegrees
