import SpechtModule

/-!
# Nondegeneracy of classical polytabloids

A permutation fixing both the row and column tabloids of a filling fixes every
label: its row and column are determined by the two label sets.  Consequently
the coefficient of the identity row tabloid in a polytabloid is one.  In
particular every Specht submodule constructed in `SpechtModule` is nonzero over
every nontrivial commutative base ring.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

@[simp] theorem mem_sliceLabels {μ : YoungDiagram} {proj : ℕ × ℕ → ℕ}
    {T : YoungTableau μ} {r : ℕ} {y : Fin μ.card} :
    y ∈ sliceLabels μ proj T r ↔
      ∃ x : μ.cells, proj x.1 = r ∧ T.entry x = y := by
  simp [sliceLabels]

/-- A permutation in both the row and column stabilizers fixes every label. -/
theorem apply_eq_of_mem_rowStabilizer_of_mem_columnStabilizer
    {μ : YoungDiagram} {T : YoungTableau μ} {σ : Sym μ.card}
    (hr : σ ∈ rowStabilizer T) (hc : σ ∈ columnStabilizer T) (x : μ.cells) :
    σ (T.entry x) = T.entry x := by
  have hrow : σ • rowTabloidOf T = rowTabloidOf T := hr
  have hcol : σ • columnTabloidOf T = columnTabloidOf T := hc
  have hxr : T.entry x ∈ sliceLabels μ Prod.fst T x.1.1 :=
    mem_sliceLabels.mpr ⟨x, rfl, rfl⟩
  have hxc : T.entry x ∈ sliceLabels μ Prod.snd T x.1.2 :=
    mem_sliceLabels.mpr ⟨x, rfl, rfl⟩
  have hrmem : σ (T.entry x) ∈ sliceLabels μ Prod.fst T x.1.1 := by
    have hmem : σ (T.entry x) ∈ (σ • rowTabloidOf T).labels x.1.1 := by
      change σ (T.entry x) ∈ (sliceLabels μ Prod.fst T x.1.1).image σ
      exact Finset.mem_image.mpr ⟨T.entry x, hxr, rfl⟩
    rw [hrow] at hmem
    exact hmem
  have hcmem : σ (T.entry x) ∈ sliceLabels μ Prod.snd T x.1.2 := by
    have hmem : σ (T.entry x) ∈ (σ • columnTabloidOf T).labels x.1.2 := by
      change σ (T.entry x) ∈ (sliceLabels μ Prod.snd T x.1.2).image σ
      exact Finset.mem_image.mpr ⟨T.entry x, hxc, rfl⟩
    rw [hcol] at hmem
    exact hmem
  obtain ⟨y, hyrow, hyentry⟩ := mem_sliceLabels.mp hrmem
  obtain ⟨z, hzcol, hzentry⟩ := mem_sliceLabels.mp hcmem
  have hyz : y = z := T.bijective.1 (hyentry.trans hzentry.symm)
  have hyx : y = x := by
    apply Subtype.ext
    apply Prod.ext
    · exact hyrow
    · calc
        y.1.2 = z.1.2 := congrArg (fun w : μ.cells => w.1.2) hyz
        _ = x.1.2 := hzcol
  rw [hyx] at hyentry
  exact hyentry.symm

/-- The row and column stabilizers have trivial intersection. -/
theorem eq_one_of_mem_rowStabilizer_of_mem_columnStabilizer
    {μ : YoungDiagram} {T : YoungTableau μ} {σ : Sym μ.card}
    (hr : σ ∈ rowStabilizer T) (hc : σ ∈ columnStabilizer T) : σ = 1 := by
  apply Equiv.Perm.ext
  intro i
  let x : μ.cells := T.toEquiv.symm i
  have hxi : T.entry x = i := T.toEquiv.apply_symm_apply i
  have hfix := apply_eq_of_mem_rowStabilizer_of_mem_columnStabilizer hr hc x
  rw [hxi] at hfix
  exact hfix

/-- The coefficient of `{T}` in its own polytabloid is exactly one. -/
theorem polytabloid_coeff_self (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} (T : YoungTableau μ) :
    (polytabloid 𝕜 T).coeff (rowTabloidOf T) = 1 := by
  classical
  simp only [polytabloid, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  let one : columnStabilizer T := ⟨1, Subgroup.one_mem _⟩
  rw [Finset.sum_eq_single_of_mem one (Finset.mem_univ _)]
  · simp [one]
  · intro σ hσ hne
    have hact : σ.1 • rowTabloidOf T ≠ rowTabloidOf T := by
      intro hfix
      apply hne
      apply Subtype.ext
      exact eq_one_of_mem_rowStabilizer_of_mem_columnStabilizer hfix σ.property
    exact if_neg hact

/-- Every polytabloid is nonzero over a nontrivial commutative ring. -/
theorem polytabloid_ne_zero (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    {μ : YoungDiagram} (T : YoungTableau μ) : polytabloid 𝕜 T ≠ 0 := by
  intro h
  have hc : (1 : 𝕜) = 0 := by
    calc
      (1 : 𝕜) = (polytabloid 𝕜 T).coeff (rowTabloidOf T) :=
        (polytabloid_coeff_self 𝕜 T).symm
      _ = (0 : MonoidAlgebra 𝕜 (RowTabloid μ)).coeff (rowTabloidOf T) := by rw [h]
      _ = 0 := rfl
  exact one_ne_zero hc

/-- Every classical Specht submodule is nontrivial over a nontrivial ring. -/
theorem spechtSubmodule_nontrivial (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]
    (μ : YoungDiagram) : Nontrivial (spechtSubmodule 𝕜 μ) := by
  let T := YoungTableau.canonical μ
  let v : spechtSubmodule 𝕜 μ :=
    ⟨polytabloid 𝕜 T, polytabloid_mem_spechtSubmodule 𝕜 T⟩
  apply nontrivial_of_ne v 0
  intro h
  apply polytabloid_ne_zero 𝕜 T
  exact congrArg Subtype.val h

end

end LargestTypicalDegrees
