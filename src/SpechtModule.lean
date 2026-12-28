import YoungTableauAction

/-!
# Classical Specht subrepresentations

For a filling `T`, the polytabloid is the signed sum of its column-stabilizer
orbit in the row-tabloid permutation module.  The Specht module is the invariant
span of all polytabloids.  No linear independence or irreducibility assertion is
made here.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Conjugation identifies the stabilizer of `a` with that of `g • a`. -/
def stabilizerConjEquiv {G α : Type*} [Group G] [MulAction G α]
    (a : α) (g : G) :
    MulAction.stabilizer G a ≃ MulAction.stabilizer G (g • a) where
  toFun σ := ⟨g * σ.1 * g⁻¹, by
    change (g * σ.1 * g⁻¹) • (g • a) = g • a
    simp only [mul_smul, inv_smul_smul]
    rw [show σ.1 • a = a from σ.property]⟩
  invFun τ := ⟨g⁻¹ * τ.1 * g, by
    change (g⁻¹ * τ.1 * g) • a = a
    have hτ : τ.1 • (g • a) = g • a := τ.property
    have h := congrArg (fun x : α => g⁻¹ • x) hτ
    simpa only [mul_smul, inv_smul_smul] using h⟩
  left_inv σ := by
    apply Subtype.ext
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  right_inv τ := by
    apply Subtype.ext
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

@[simp] theorem stabilizerConjEquiv_apply_coe {G α : Type*} [Group G]
    [MulAction G α] (a : α) (g : G) (σ : MulAction.stabilizer G a) :
    ((stabilizerConjEquiv a g σ : MulAction.stabilizer G (g • a)) : G) =
      g * σ.1 * g⁻¹ := rfl

/-- The sign of a finite permutation as a scalar. -/
def signScalar (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} (σ : Sym n) : 𝕜 :=
  ((Equiv.Perm.sign σ : ℤ) : 𝕜)

@[simp] theorem signScalar_one (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} :
    signScalar 𝕜 (1 : Sym n) = 1 := by
  simp [signScalar]

@[simp] theorem signScalar_mul (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} (σ τ : Sym n) :
    signScalar 𝕜 (σ * τ) = signScalar 𝕜 σ * signScalar 𝕜 τ := by
  simp [signScalar, map_mul]

@[simp] theorem signScalar_inv (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} (σ : Sym n) :
    signScalar 𝕜 σ⁻¹ = signScalar 𝕜 σ := by
  simp [signScalar, Equiv.Perm.sign_inv]

@[simp] theorem signScalar_mul_self (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} (σ : Sym n) :
    signScalar 𝕜 σ * signScalar 𝕜 σ = 1 := by
  have h := congrArg (fun u : ℤˣ => (u : ℤ))
    (Int.units_mul_self (Equiv.Perm.sign σ))
  change (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 at h
  change (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ((Equiv.Perm.sign σ : ℤ) : 𝕜)) = 1
  rw [← Int.cast_mul, h, Int.cast_one]

@[simp] theorem signScalar_conj (𝕜 : Type*) [CommRing 𝕜] {n : ℕ} (g σ : Sym n) :
    signScalar 𝕜 (g * σ * g⁻¹) = signScalar 𝕜 σ := by
  rw [signScalar_mul, signScalar_mul, signScalar_inv]
  calc
    signScalar 𝕜 g * signScalar 𝕜 σ * signScalar 𝕜 g =
        (signScalar 𝕜 g * signScalar 𝕜 g) * signScalar 𝕜 σ := by ring
    _ = signScalar 𝕜 σ := by rw [signScalar_mul_self, one_mul]

/-- The classical polytabloid associated to an arbitrary filling. -/
def polytabloid (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram} (T : YoungTableau μ) :
    MonoidAlgebra 𝕜 (RowTabloid μ) :=
  ∑ σ : columnStabilizer T,
    MonoidAlgebra.single (σ.1 • rowTabloidOf T) (signScalar 𝕜 σ.1)

/-- The symmetric-group action permutes polytabloids exactly as it permutes
fillings.  The proof reindexes the sum by conjugation of column stabilizers. -/
theorem polytabloid_equivariant (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram}
    (g : Sym μ.card) (T : YoungTableau μ) :
    rowTabloidRepresentation 𝕜 μ g (polytabloid 𝕜 T) = polytabloid 𝕜 (g • T) := by
  unfold polytabloid columnStabilizer
  rw [columnTabloidOf_smul]
  unfold rowTabloidRepresentation sliceRepresentation
  simp only [map_sum, Representation.ofMulAction_single]
  apply Fintype.sum_equiv
    (stabilizerConjEquiv (columnTabloidOf T) g)
  intro σ
  apply congrArg₂ MonoidAlgebra.single
  · change g • (σ.1 • rowTabloidOf T) =
      (g * σ.1 * g⁻¹) • rowTabloidOf (g • T)
    rw [rowTabloidOf_smul]
    simp only [mul_smul, inv_smul_smul]
  · exact (signScalar_conj 𝕜 g σ.1).symm

/-- Every polytabloid is in the orbit of any chosen polytabloid. -/
theorem exists_representation_polytabloid (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram}
    (T U : YoungTableau μ) :
    ∃ g : Sym μ.card, rowTabloidRepresentation 𝕜 μ g (polytabloid 𝕜 T) =
      polytabloid 𝕜 U := by
  obtain ⟨g, rfl⟩ := YoungTableau.exists_smul_eq T U
  exact ⟨g, polytabloid_equivariant 𝕜 g T⟩

/-- The linear span of all polytabloids. -/
def spechtSubmodule (𝕜 : Type*) [CommRing 𝕜] (μ : YoungDiagram) :
    Submodule 𝕜 (MonoidAlgebra 𝕜 (RowTabloid μ)) :=
  Submodule.span 𝕜 (Set.range (polytabloid 𝕜 (μ := μ)))

@[simp] theorem polytabloid_mem_spechtSubmodule (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} (T : YoungTableau μ) :
    polytabloid 𝕜 T ∈ spechtSubmodule 𝕜 μ :=
  Submodule.subset_span ⟨T, rfl⟩

/-- The Specht submodule is stable under the row-tabloid representation. -/
def spechtSubrepresentation (𝕜 : Type*) [CommRing 𝕜] (μ : YoungDiagram) :
    Subrepresentation (rowTabloidRepresentation 𝕜 μ) where
  toSubmodule := spechtSubmodule 𝕜 μ
  apply_mem_toSubmodule := by
    intro g v hv
    refine Submodule.span_induction
      (p := fun x _ => rowTabloidRepresentation 𝕜 μ g x ∈ spechtSubmodule 𝕜 μ)
      ?_ ?_ ?_ ?_ hv
    · intro x hx
      obtain ⟨T, rfl⟩ := hx
      rw [polytabloid_equivariant]
      exact polytabloid_mem_spechtSubmodule 𝕜 (g • T)
    · simp
    · intro x y hx hy ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro a x hx ih
      rw [map_smul]
      exact Submodule.smul_mem _ a ih

/-- The genuine Specht representation on the span of all polytabloids. -/
noncomputable def spechtRepresentation (𝕜 : Type*) [CommRing 𝕜] (μ : YoungDiagram) :
    Representation 𝕜 (Sym μ.card) (spechtSubmodule 𝕜 μ) :=
  (spechtSubrepresentation 𝕜 μ).toRepresentation

/-- The inclusion of the Specht module is equivariant by construction. -/
theorem spechtRepresentation_apply_coe (𝕜 : Type*) [CommRing 𝕜] {μ : YoungDiagram}
    (g : Sym μ.card) (v : spechtSubmodule 𝕜 μ) :
    ((spechtRepresentation 𝕜 μ g v : MonoidAlgebra 𝕜 (RowTabloid μ))) =
      rowTabloidRepresentation 𝕜 μ g v.1 := rfl

end

end LargestTypicalDegrees
