import SpechtStandardBasis
import SpechtDegreeInterface

/-!
# Linear corner branching of the actual Specht spaces

The standard-polytabloid bases turn the standard-tableau branching equivalence
into a branching equivalence of the actual Specht submodules.  This is a linear
`CornerBranchingSystem`; no direct-sum restriction equivalence of
representations is asserted.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The empty-shape Specht module is one-dimensional over `ℂ`. -/
noncomputable def spechtEmptyLinearEquiv : spechtSubmodule ℂ (⊥ : YoungDiagram) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_spechtSubmodule_eq_standardTableauCount, standardTableauCount_bot,
      Module.finrank_self])

/-- The actual Specht space branches linearly into the product (equivalently,
finite direct sum) of its corner-deleted Specht spaces. -/
noncomputable def spechtCornerBranchingLinearEquiv (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    spechtSubmodule ℂ μ ≃ₗ[ℂ]
      ((r : {r : Fin k // cornerRow μ r}) →
        spechtSubmodule ℂ (removeCorner μ r.property)) :=
  (standardSpechtBasis μ).repr ≪≫ₗ
    tableauBranchingLinearEquiv ℂ μ hk hc ≪≫ₗ
    (Finsupp.sigmaFinsuppLEquivPiFinsupp ℂ) ≪≫ₗ
    (LinearEquiv.piCongrRight fun r => (standardSpechtBasis (removeCorner μ r.property)).repr.symm)

/-- The actual complex Specht spaces form the full linear corner-branching
system from `SpechtDegreeInterface`. -/
noncomputable def spechtCornerBranchingSystem : CornerBranchingSystem where
  space μ := spechtSubmodule ℂ μ
  addGroup μ := inferInstance
  module μ := inferInstance
  finiteDimensional μ := inferInstance
  empty := spechtEmptyLinearEquiv
  branching μ k hk hc := spechtCornerBranchingLinearEquiv μ hk hc

end

end LargestTypicalDegrees
