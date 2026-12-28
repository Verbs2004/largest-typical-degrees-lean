import RSKMap
import SideLength

/-!
# Unconditional Plancherel side-length consequences of actual RSK
-/

namespace LargestTypicalDegrees.SideLength

open LargestTypicalDegrees
open LargestTypicalDegrees.RSK
open scoped BigOperators

noncomputable section

/-- The uniform LIS law, with no RSK hypothesis. -/
theorem plancherelRowTail_eq_uniform_bad_unconditional (n k : ℕ) :
    plancherelRowTail n k =
      (Fintype.card (HasIncreasingSubsequence.Bad n k) : ℝ) / Nat.factorial n :=
  plancherelRowTail_eq_uniform_bad actualRSKFirstRowEquivalence n k

/-- The sharp Plancherel first-row tail, with no RSK hypothesis. -/
theorem plancherelRowTail_le_exponential_unconditional {n k : ℕ} (hk : k ≤ n) :
    plancherelRowTail n k ≤ (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k :=
  plancherelRowTail_le_exponential actualRSKFirstRowEquivalence hk

/-- The sharp Plancherel first-column tail, with no RSK hypothesis. -/
theorem plancherelColTail_le_exponential_unconditional {n k : ℕ} (hk : k ≤ n) :
    plancherelColTail n k ≤ (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k :=
  plancherelColTail_le_exponential actualRSKFirstRowEquivalence hk

/-- Total standard-tableau Plancherel mass, now also available independently of
the squared-sum corollary through actual RSK. -/
theorem sum_plancherelWeight_unconditional (n : ℕ) :
    (∑ μ : YoungDiagramOf n, plancherelWeight μ.1) = 1 :=
  sum_plancherelWeight_of_rsk actualRSKFirstRowEquivalence n

/-- The paper's side-length lemma, with no RSK hypothesis. -/
theorem sideLength_unconditional {C : ℝ} (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 0 < n → ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ C * Real.sqrt n →
        (μ.1.rowLen 0 : ℝ) < C₀ * Real.sqrt n ∧
        (μ.1.colLen 0 : ℝ) < C₀ * Real.sqrt n :=
  sideLength_of_rsk actualRSKFirstRowEquivalence hC

/-- Numeric maximum form of the unconditional side-length lemma. -/
theorem max_sideLength_unconditional {C : ℝ} (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 0 < n → ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ C * Real.sqrt n →
        (max (μ.1.rowLen 0) (μ.1.colLen 0) : ℝ) < C₀ * Real.sqrt n :=
  max_sideLength_of_rsk actualRSKFirstRowEquivalence hC

end

end LargestTypicalDegrees.SideLength
