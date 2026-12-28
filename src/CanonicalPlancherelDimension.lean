import PlancherelMayaLaw
import SpechtStandardBasis

/-! Standard-tableau form of the actual Plancherel diagram law. -/

open scoped BigOperators NNReal Nat ENNReal Classical

namespace LargestTypicalDegrees.PlancherelMaya

open Poissonized

/-- The actual rank-conditional Plancherel weight is the squared
standard-tableau count divided by the rank factorial. -/
theorem diagramPlancherelWeight_eq_standardTableauCount (n : ℕ)
    (μ : YoungDiagramOf n) :
    diagramPlancherelWeight n μ =
      (StandardYoungTableau.count μ.1 : ℝ) ^ 2 / (n.factorial : ℝ) := by
  have hP : partitionStandardTableauCount ((partitionYoungDiagramEquiv n).symm μ) =
      StandardYoungTableau.count μ.1 := by
    unfold partitionStandardTableauCount
    rw [Equiv.apply_symm_apply]
  rw [diagramPlancherelWeight_eq_spechtFinrank,
    ← partitionStandardTableauCount_eq_finrank_acceptedSaxl, hP]

/-- The Poissonized atom in explicit standard-tableau form. -/
theorem poissonizedPlancherelPMF_apply_standardTableauCount (r : ℝ≥0) (n : ℕ)
    (μ : YoungDiagramOf n) :
    poissonizedPlancherelPMF r ⟨n, μ⟩ = ENNReal.ofReal
      (poissonWeight r n *
        ((StandardYoungTableau.count μ.1 : ℝ) ^ 2 / (n.factorial : ℝ))) := by
  rw [poissonizedPlancherelPMF_apply, diagramPlancherelWeight_eq_standardTableauCount,
    ← ENNReal.ofReal_mul (poissonWeight_nonneg r n)]

#print axioms LargestTypicalDegrees.PlancherelMaya.diagramPlancherelWeight_eq_standardTableauCount
#print axioms LargestTypicalDegrees.PlancherelMaya.poissonizedPlancherelPMF_apply_standardTableauCount

end LargestTypicalDegrees.PlancherelMaya
