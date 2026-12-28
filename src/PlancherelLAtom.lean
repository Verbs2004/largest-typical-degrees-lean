/-
The Poissonized Plancherel/Maya atom is the BOO `L`-ensemble atom.
-/
import BooLKernel
import CanonicalPlancherelDimension

namespace LargestTypicalDegrees

open scoped BigOperators Matrix ENNReal Nat NNReal
open Finset
open Concentration
open PlancherelMaya Poissonized

/-- **Positive-parameter Plancherel/Maya atom in BOO form.** -/
theorem poissonizedPlancherelMayaPMF_apply_image_eq_booL
    (t : ℝ≥0) (n : ℕ) (μ : YoungDiagramOf n) :
    poissonizedPlancherelMayaPMF (t ^ 2) (allMaya ⟨n, μ⟩) =
      ENNReal.ofReal (Real.exp (-(t : ℝ) ^ 2) *
        principalMinor (booLSiteMatrix (t : ℝ)) (mayaDefectSites μ.1)) := by
  rw [poissonizedPlancherelMayaPMF_apply_image,
    poissonizedPlancherelPMF_apply_standardTableauCount]
  change ENNReal.ofReal (poissonWeight (t ^ 2) n *
    (((StandardYoungTableau.count μ.1 : ℕ) : ℝ) ^ 2 / (n.factorial : ℝ))) = _
  apply congrArg ENNReal.ofReal
  rw [principalMinor_booLSite, poissonWeight, μ.2]
  push_cast
  ring

end LargestTypicalDegrees
