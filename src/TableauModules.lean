import StandardTableauCongr
import HookLengthFormula

/-!
# Free modules on standard tableaux

These are the combinatorial target spaces for a Young-semnormal or Specht
construction.  No group action is asserted here.  Bases, dimensions,
transposition, and corner branching are proved unconditionally.
-/

open scoped BigOperators

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

variable (𝕜 : Type*) [Field 𝕜]

/-- The free `𝕜`-module with basis the standard tableaux of shape `μ`. -/
abbrev tableauSpace (μ : YoungDiagram) := StandardYoungTableau μ →₀ 𝕜

/-- The canonical standard-tableau basis. -/
noncomputable def standardTableauBasis (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) 𝕜 (tableauSpace 𝕜 μ) :=
  Finsupp.basisSingleOne

@[simp] theorem standardTableauBasis_apply (μ : YoungDiagram)
    (T : StandardYoungTableau μ) :
    standardTableauBasis 𝕜 μ T = Finsupp.single T 1 :=
  congrFun Finsupp.coe_basisSingleOne T

@[simp] theorem finrank_tableauSpace (μ : YoungDiagram) :
    Module.finrank 𝕜 (tableauSpace 𝕜 μ) = StandardYoungTableau.count μ := by
  rw [Module.finrank_finsupp_self]
  rfl

/-- The free module on tableaux of all corner deletions, with row indices
bounded by `k`. -/
abbrev cornerTableauSpace (μ : YoungDiagram) (k : ℕ) :=
  StandardYoungTableau.CornerTableauSigma μ k →₀ 𝕜

/-- Corner deletion of the largest label is a linear equivalence on the free
standard-tableau modules. -/
noncomputable def tableauBranchingLinearEquiv (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    tableauSpace 𝕜 μ ≃ₗ[𝕜] cornerTableauSpace 𝕜 μ k :=
  Finsupp.domLCongr (StandardYoungTableau.tableauEquivCornerSigma μ hk hc)

@[simp] theorem finrank_cornerTableauSpace (μ : YoungDiagram) (k : ℕ) :
    Module.finrank 𝕜 (cornerTableauSpace 𝕜 μ k) =
      ∑ r : {r : Fin k // cornerRow μ r},
        StandardYoungTableau.count (removeCorner μ r.property) := by
  rw [Module.finrank_finsupp_self]
  exact Fintype.card_sigma

/-- Dimension form of the branching rule for the combinatorial target spaces. -/
theorem finrank_tableauSpace_eq_sum_removeCorner (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    Module.finrank 𝕜 (tableauSpace 𝕜 μ) =
      ∑ r : {r : Fin k // cornerRow μ r},
        Module.finrank 𝕜 (tableauSpace 𝕜 (removeCorner μ r.property)) := by
  rw [(tableauBranchingLinearEquiv 𝕜 μ hk hc).finrank_eq,
    finrank_cornerTableauSpace]
  simp only [finrank_tableauSpace]

/-- Transposition induces a canonical linear equivalence of tableau spaces. -/
noncomputable def tableauTransposeLinearEquiv (μ : YoungDiagram) :
    tableauSpace 𝕜 μ ≃ₗ[𝕜] tableauSpace 𝕜 μ.transpose :=
  Finsupp.domLCongr (standardTableauTransposeEquiv μ)

@[simp] theorem finrank_tableauSpace_transpose (μ : YoungDiagram) :
    Module.finrank 𝕜 (tableauSpace 𝕜 μ.transpose) =
      Module.finrank 𝕜 (tableauSpace 𝕜 μ) := by
  rw [(tableauTransposeLinearEquiv 𝕜 μ).finrank_eq]

/-- The tableau space indexed directly by an ordinary partition. -/
abbrev partitionTableauSpace {n : ℕ} (P : Nat.Partition n) :=
  tableauSpace 𝕜 (partitionYoungDiagramEquiv n P).1

@[simp] theorem finrank_partitionTableauSpace {n : ℕ} (P : Nat.Partition n) :
    Module.finrank 𝕜 (partitionTableauSpace 𝕜 P) = partitionStandardTableauCount P := by
  exact finrank_tableauSpace 𝕜 (partitionYoungDiagramEquiv n P).1

/-- Exact natural-number hook-length formula for an ordinary partition. -/
theorem partitionStandardTableauCount_mul_hookProduct {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    partitionStandardTableauCount P *
        hookProduct (partitionYoungDiagramEquiv n P).1 = n.factorial := by
  simpa only [partitionStandardTableauCount, partitionYoungDiagramEquiv_apply_card] using
    standardTableauCount_mul_hookProduct (partitionYoungDiagramEquiv n P).1 hk

/-- Quotient hook-length formula for an ordinary partition. -/
theorem partitionStandardTableauCount_eq_hook_quotient {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    (partitionStandardTableauCount P : ℚ) = (n.factorial : ℚ) /
      (hookProduct (partitionYoungDiagramEquiv n P).1 : ℚ) := by
  simpa only [partitionStandardTableauCount, partitionYoungDiagramEquiv_apply_card] using
    standardTableauCount_eq_hook_quotient (partitionYoungDiagramEquiv n P).1 hk

/-- Natural-division hook-length formula for an ordinary partition. -/
theorem partitionStandardTableauCount_eq_factorial_div_hookProduct {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    partitionStandardTableauCount P = n.factorial /
      hookProduct (partitionYoungDiagramEquiv n P).1 := by
  simpa only [partitionStandardTableauCount, partitionYoungDiagramEquiv_apply_card] using
    standardTableauCount_eq_factorial_div_hookProduct
      (partitionYoungDiagramEquiv n P).1 hk

end

end LargestTypicalDegrees
