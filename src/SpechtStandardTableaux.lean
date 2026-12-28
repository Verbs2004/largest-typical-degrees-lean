import SpechtNondegenerate

/-!
# Standard polytabloids and cyclic generation

Every standard tableau gives a nonzero candidate vector in the Specht module.
The whole Specht module is also the invariant span of any one polytabloid.
Linear independence of the standard candidates is a separate theorem and is not
asserted here.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The Specht module is the span of the orbit of any chosen polytabloid. -/
theorem spechtSubmodule_eq_span_orbit (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} (T : YoungTableau μ) :
    spechtSubmodule 𝕜 μ = Submodule.span 𝕜
      {x | ∃ g : Sym μ.card, x = rowTabloidRepresentation 𝕜 μ g (polytabloid 𝕜 T)} := by
  apply le_antisymm
  · rw [spechtSubmodule, Submodule.span_le]
    intro x hx
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨g, hg⟩ := exists_representation_polytabloid 𝕜 T U
    rw [← hg]
    exact Submodule.subset_span ⟨g, rfl⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨g, rfl⟩ := hx
    rw [polytabloid_equivariant]
    exact polytabloid_mem_spechtSubmodule 𝕜 (g • T)

/-- The polytabloid attached to a standard tableau. -/
def standardPolytabloid (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram}
    (T : StandardYoungTableau μ) : MonoidAlgebra 𝕜 (RowTabloid μ) :=
  polytabloid 𝕜 (YoungTableau.ofStandard T)

/-- A standard polytabloid as a vector in the Specht submodule. -/
def standardSpechtVector (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram}
    (T : StandardYoungTableau μ) : spechtSubmodule 𝕜 μ :=
  ⟨standardPolytabloid 𝕜 T, polytabloid_mem_spechtSubmodule 𝕜 (YoungTableau.ofStandard T)⟩

@[simp] theorem standardSpechtVector_coe (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    (standardSpechtVector 𝕜 T : MonoidAlgebra 𝕜 (RowTabloid μ)) =
      standardPolytabloid 𝕜 T := rfl

/-- Every standard polytabloid is nonzero. -/
theorem standardPolytabloid_ne_zero (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    {μ : YoungDiagram} (T : StandardYoungTableau μ) : standardPolytabloid 𝕜 T ≠ 0 :=
  polytabloid_ne_zero 𝕜 (YoungTableau.ofStandard T)

/-- Every standard candidate vector is nonzero in the Specht submodule. -/
theorem standardSpechtVector_ne_zero (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    {μ : YoungDiagram} (T : StandardYoungTableau μ) : standardSpechtVector 𝕜 T ≠ 0 := by
  intro h
  apply standardPolytabloid_ne_zero 𝕜 T
  exact congrArg Subtype.val h

/-- The number of standard candidate vectors is the accepted standard-tableau
count.  This is only a cardinality statement about the index type. -/
@[simp] theorem card_standardSpechtVector_indices (μ : YoungDiagram) :
    Fintype.card (StandardYoungTableau μ) = StandardYoungTableau.count μ := rfl

end

end LargestTypicalDegrees
