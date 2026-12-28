import SpechtStandardIndependence
import SaxlPolytabloid

/-!
# From word-space row words to ordinary row tabloids

This file constructs an explicit equivariant linear map from the accepted
word-space model to the slice-tabloid model at the same diagram rank.  Valid
row words go to their corresponding row tabloids; all other words go to zero.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The ordinary filling associated to a word-space tableau at its natural
rank. -/
def fillingOfTableau {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ) :
    YoungTableau μ where
  entry x := t.symm x
  bijective := t.symm.bijective

@[simp] theorem fillingOfTableau_entry {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (x : μ.cells) :
    (fillingOfTableau t).entry x = t.symm x := rfl

@[simp] theorem fillingOfTableau_entry_apply {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (i : Fin μ.card) :
    (fillingOfTableau t).entry (t i) = i := by simp

/-- The row-fibre indicator sets of a word. -/
def wordRowLabels {μ : YoungDiagram} (a : Fin μ.card → Fin (μ.colLen 0)) :
    ℕ → Finset (Fin μ.card) :=
  fun r => Finset.univ.filter fun j => (a j).1 = r

/-- Words in the orbit of the row word of `t`. -/
def IsRowWord {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (a : Fin μ.card → Fin (μ.colLen 0)) : Prop :=
  ∃ g : Sym μ.card, a = OAI.Saxl.rowWord t ∘ g

/-- Row labels of the inverse-translated filling are read directly from its
row word. -/
theorem rowTabloidOf_filling_smul_labels {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (g : Sym μ.card) (r : ℕ) :
    (g⁻¹ • rowTabloidOf (fillingOfTableau t)).labels r =
      wordRowLabels (OAI.Saxl.rowWord t ∘ g) r := by
  ext y
  constructor
  · intro hy
    change y ∈ (sliceLabels μ Prod.fst (fillingOfTableau t) r).image (g⁻¹ : Sym μ.card) at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hix⟩ := mem_sliceLabels.mp hx
    have hit : i = t x := by
      rw [← hix]
      simp
    subst i
    simp only [wordRowLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    simpa [OAI.Saxl.rowWord] using hi
  · intro hy
    simp only [wordRowLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at hy
    change y ∈ (sliceLabels μ Prod.fst (fillingOfTableau t) r).image (g⁻¹ : Sym μ.card)
    refine Finset.mem_image.mpr ⟨g y, ?_, by simp⟩
    exact mem_sliceLabels.mpr ⟨t (g y), hy, by simp⟩

/-- The row tabloid attached to a valid row word.  Invalid words are assigned
a dummy value; the linear map below sends those words to zero. -/
def wordRowTabloid {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (a : Fin μ.card → Fin (μ.colLen 0)) : RowTabloid μ :=
  if ha : IsRowWord t a then
    { labels := wordRowLabels a
      realized := by
        obtain ⟨g, rfl⟩ := ha
        refine ⟨g⁻¹ • fillingOfTableau t, ?_⟩
        funext r
        change wordRowLabels (OAI.Saxl.rowWord t ∘ g) r =
          (rowTabloidOf (g⁻¹ • fillingOfTableau t)).labels r
        rw [rowTabloidOf_smul]
        exact (rowTabloidOf_filling_smul_labels t g r).symm }
  else rowTabloidOf (fillingOfTableau t)

@[simp] theorem wordRowTabloid_rowWord {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (g : Sym μ.card) :
    wordRowTabloid t (OAI.Saxl.rowWord t ∘ g) =
      g⁻¹ • rowTabloidOf (fillingOfTableau t) := by
  rw [wordRowTabloid, dif_pos ⟨g, rfl⟩]
  apply SliceTabloid.ext
  funext r
  exact (rowTabloidOf_filling_smul_labels t g r).symm

/-- The equivariant linear map from words to the row-tabloid permutation
module. -/
def wordTabloidMap {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ) :
    OAI.Saxl.WordSpace μ.card (μ.colLen 0) →ₗ[ℂ] MonoidAlgebra ℂ (RowTabloid μ) :=
  Fintype.linearCombination ℂ (fun a =>
    if IsRowWord t a then MonoidAlgebra.single (wordRowTabloid t a) 1 else 0)

@[simp] theorem wordTabloidMap_single {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (a : Fin μ.card → Fin (μ.colLen 0)) :
    wordTabloidMap t (Pi.single a 1) =
      if IsRowWord t a then MonoidAlgebra.single (wordRowTabloid t a) 1 else 0 := by
  simp [wordTabloidMap]

@[simp] theorem wordTabloidMap_rowWord {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (g : Sym μ.card) :
    wordTabloidMap t (Pi.single (OAI.Saxl.rowWord t ∘ g) 1) =
      MonoidAlgebra.single (g⁻¹ • rowTabloidOf (fillingOfTableau t)) 1 := by
  rw [wordTabloidMap_single, if_pos ⟨g, rfl⟩, wordRowTabloid_rowWord]

/-- Validity of a row word is invariant under the position action. -/
theorem isRowWord_comp_inv_iff {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (a : Fin μ.card → Fin (μ.colLen 0)) (g : Sym μ.card) :
    IsRowWord t (a ∘ (g⁻¹ : Sym μ.card)) ↔ IsRowWord t a := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h * g, ?_⟩
    calc
      a = (a ∘ (g⁻¹ : Sym μ.card)) ∘ g := by ext i; simp
      _ = (OAI.Saxl.rowWord t ∘ h) ∘ g := by rw [hh]
      _ = OAI.Saxl.rowWord t ∘ (h * g) := rfl
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, rfl⟩

/-- Equivariance on a word basis vector. -/
theorem wordTabloidMap_wordRep_single {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (g : Sym μ.card)
    (a : Fin μ.card → Fin (μ.colLen 0)) :
    wordTabloidMap t (OAI.Saxl.wordRep μ.card (μ.colLen 0) g (Pi.single a 1)) =
      rowTabloidRepresentation ℂ μ g (wordTabloidMap t (Pi.single a 1)) := by
  rw [OAI.Saxl.wordRep_single]
  by_cases ha : IsRowWord t a
  · obtain ⟨h, rfl⟩ := ha
    rw [show (OAI.Saxl.rowWord t ∘ h) ∘ (g⁻¹ : Sym μ.card) =
      OAI.Saxl.rowWord t ∘ (h * g⁻¹) from rfl]
    rw [wordTabloidMap_rowWord, wordTabloidMap_rowWord]
    simp only [rowTabloidRepresentation, sliceRepresentation,
      Representation.ofMulAction_single]
    congr 1
    simp [mul_smul]
  · have hai : ¬ IsRowWord t (a ∘ (g⁻¹ : Sym μ.card)) := by
      intro hi
      exact ha ((isRowWord_comp_inv_iff t a g).mp hi)
    rw [wordTabloidMap_single, if_neg hai, wordTabloidMap_single, if_neg ha]
    simp

/-- The word-to-tabloid map is equivariant for the symmetric-group actions. -/
theorem wordTabloidMap_wordRep {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (g : Sym μ.card) (x : OAI.Saxl.WordSpace μ.card (μ.colLen 0)) :
    wordTabloidMap t (OAI.Saxl.wordRep μ.card (μ.colLen 0) g x) =
      rowTabloidRepresentation ℂ μ g (wordTabloidMap t x) := by
  have hfg : (wordTabloidMap t).comp (OAI.Saxl.wordRep μ.card (μ.colLen 0) g) =
      (rowTabloidRepresentation ℂ μ g).comp (wordTabloidMap t) := by
    apply LinearMap.pi_ext
    intro a c
    have he : Pi.single a c = c • Pi.single a (1 : ℂ) := by
      ext b
      simp [Pi.single_apply]
    rw [he]
    simp only [map_smul, LinearMap.comp_apply]
    rw [wordTabloidMap_wordRep_single]
  exact LinearMap.congr_fun hfg x

/-- Entrywise preservation of columns characterizes the column stabilizer. -/
theorem mem_columnStabilizer_of_column_entry {μ : YoungDiagram} {T : YoungTableau μ}
    {σ : Sym μ.card}
    (h : ∀ x y : μ.cells, σ (T.entry x) = T.entry y → x.1.2 = y.1.2) :
    σ ∈ columnStabilizer T := by
  change σ • columnTabloidOf T = columnTabloidOf T
  apply SliceTabloid.ext
  funext c
  ext y
  constructor
  · intro hy
    change y ∈ (sliceLabels μ Prod.snd T c).image σ at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hzc, hzx⟩ := mem_sliceLabels.mp hx
    let w : μ.cells := T.toEquiv.symm (σ x)
    have hzw : σ (T.entry z) = T.entry w := by
      rw [hzx]
      change σ x = T.entry (T.toEquiv.symm (σ x))
      exact (T.toEquiv.apply_symm_apply _).symm
    exact mem_sliceLabels.mpr ⟨w, (h z w hzw).symm.trans hzc,
      T.toEquiv.apply_symm_apply _⟩
  · intro hy
    obtain ⟨w, hwc, hwy⟩ := mem_sliceLabels.mp hy
    let z : μ.cells := T.toEquiv.symm (σ⁻¹ y)
    have hzw : σ (T.entry z) = T.entry w := by
      rw [hwy]
      change σ (T.toEquiv (T.toEquiv.symm (σ⁻¹ y))) = y
      rw [T.toEquiv.apply_symm_apply]
      simp
    change y ∈ (sliceLabels μ Prod.snd T c).image σ
    refine Finset.mem_image.mpr ⟨T.entry z, mem_sliceLabels.mpr ⟨z,
      (h z w hzw).trans hwc, rfl⟩, ?_⟩
    change σ (T.toEquiv (T.toEquiv.symm (σ⁻¹ y))) = y
    rw [T.toEquiv.apply_symm_apply]
    simp

/-- At natural rank, the word-space column group is definitionally the same
subgroup as the ordinary filling's column stabilizer. -/
theorem columnStabilizer_fillingOfTableau {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    columnStabilizer (fillingOfTableau t) = OAI.Saxl.columnGroup t := by
  ext g
  constructor
  · intro hg i
    exact (column_eq_of_entry_eq_smul_entry hg (t i) (t (g i)) (by simp)).symm
  · intro hg
    apply mem_columnStabilizer_of_column_entry
    intro x y hxy
    change g (t.symm x) = t.symm y at hxy
    have hh := hg (t.symm x)
    change (t (g (t.symm x))).1.2 = (t (t.symm x)).1.2 at hh
    rw [hxy] at hh
    simpa using hh.symm

/-- The transport map identifies the two polytabloids. -/
theorem wordTabloidMap_polytabloid {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    wordTabloidMap t (OAI.Saxl.polytabloid t) = polytabloid ℂ (fillingOfTableau t) := by
  classical
  unfold OAI.Saxl.polytabloid
  simp only [map_sum, map_smul, OAI.Saxl.wordRep_single,
    wordTabloidMap_rowWord]
  unfold polytabloid
  letI : Fintype (OAI.Saxl.columnGroup t) := Fintype.ofFinite _
  let e : OAI.Saxl.columnGroup t ≃ columnStabilizer (fillingOfTableau t) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun g => by
      change g ∈ OAI.Saxl.columnGroup t ↔ g ∈ columnStabilizer (fillingOfTableau t)
      rw [← columnStabilizer_fillingOfTableau t])
  apply Fintype.sum_equiv e
  intro g
  simp [signScalar, MonoidAlgebra.smul_single, e]

end

end LargestTypicalDegrees
