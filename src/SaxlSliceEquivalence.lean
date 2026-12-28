import SaxlStandardIndependence

/-!
# Equivalence of the word-space and slice-tabloid Specht models

The transport from `SaxlWordTabloid` restricts to an actual equivalence of
Specht representations.  Injectivity follows from word-space irreducibility;
surjectivity follows from cyclic generation.  This does not assert the
standard-tableau dimension formula.
-/

open scoped BigOperators

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The transported image of a word-space Specht vector lies in the ordinary
Specht submodule. -/
theorem wordTabloidMap_mem_spechtSubmodule {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) {x : OAI.Saxl.WordSpace μ.card (μ.colLen 0)}
    (hx : x ∈ OAI.Saxl.spechtSub t) :
    wordTabloidMap t x ∈ spechtSubmodule ℂ μ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [wordTabloidMap_wordRep, wordTabloidMap_polytabloid, polytabloid_equivariant]
      exact polytabloid_mem_spechtSubmodule ℂ _
  | zero => simp
  | add x y hx hy ihx ihy =>
      simpa only [map_add] using Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
      simpa only [map_smul] using Submodule.smul_mem _ c ih

/-- The word-to-slice map restricted to the two Specht submodules. -/
def wordToSliceSpecht {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ) :
    OAI.Saxl.Specht t →ₗ[ℂ] spechtSubmodule ℂ μ where
  toFun x := ⟨wordTabloidMap t x.1, wordTabloidMap_mem_spechtSubmodule t x.2⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (wordTabloidMap t) x.1 y.1
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul (wordTabloidMap t) c x.1

@[simp] theorem wordToSliceSpecht_coe {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (x : OAI.Saxl.Specht t) :
    (wordToSliceSpecht t x : MonoidAlgebra ℂ (RowTabloid μ)) = wordTabloidMap t x.1 := rfl

/-- The restricted transport is equivariant. -/
def wordToSliceIntertwining {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ) :
    Representation.IntertwiningMap (OAI.Saxl.spechtRep t) (spechtRepresentation ℂ μ) where
  toLinearMap := wordToSliceSpecht t
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact wordTabloidMap_wordRep t g x.1

/-- The restricted transport is nonzero on the generating polytabloid. -/
theorem wordToSliceIntertwining_ne_zero {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) : wordToSliceIntertwining t ≠ 0 := by
  intro h
  let p : OAI.Saxl.Specht t := ⟨OAI.Saxl.polytabloid t, OAI.Saxl.mem_cyclic _ _⟩
  have hh := congrArg (fun F : Representation.IntertwiningMap
    (OAI.Saxl.spechtRep t) (spechtRepresentation ℂ μ) => F p) h
  apply polytabloid_ne_zero ℂ (fillingOfTableau t)
  have hv := congrArg Subtype.val hh
  change wordTabloidMap t (OAI.Saxl.polytabloid t) = 0 at hv
  rw [wordTabloidMap_polytabloid] at hv
  exact hv

/-- The restricted transport is injective by word-space irreducibility. -/
theorem wordToSliceSpecht_injective {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) : Function.Injective (wordToSliceSpecht t) := by
  letI := OAI.Saxl.specht_irreducible t
  exact (Representation.IsIrreducible.injective_or_eq_zero (wordToSliceIntertwining t)).resolve_right
    (wordToSliceIntertwining_ne_zero t)

/-- The restricted transport is surjective by cyclic generation of the slice
Specht module. -/
theorem wordToSliceSpecht_surjective {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) : Function.Surjective (wordToSliceSpecht t) := by
  rintro ⟨z, hz⟩
  have hspan := spechtSubmodule_eq_span_orbit ℂ (fillingOfTableau t)
  have hy : z ∈ Submodule.span ℂ
      {x | ∃ g : Sym μ.card, x = rowTabloidRepresentation ℂ μ g
        (polytabloid ℂ (fillingOfTableau t))} := by
    rw [← hspan]
    exact hz
  induction hy using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      let p : OAI.Saxl.Specht t :=
        ⟨OAI.Saxl.wordRep μ.card (μ.colLen 0) g (OAI.Saxl.polytabloid t),
          (OAI.Saxl.spechtSub t).apply_mem_toSubmodule g (OAI.Saxl.mem_cyclic _ _)⟩
      refine ⟨p, ?_⟩
      apply Subtype.ext
      change wordTabloidMap t (OAI.Saxl.wordRep μ.card (μ.colLen 0) g
        (OAI.Saxl.polytabloid t)) = _
      rw [wordTabloidMap_wordRep, wordTabloidMap_polytabloid]
  | zero =>
      refine ⟨0, ?_⟩
      exact map_zero (wordToSliceSpecht t)
  | add x y hx hy ihx ihy =>
      obtain ⟨a, ha⟩ := ihx (by rw [hspan]; exact hx)
      obtain ⟨b, hb⟩ := ihy (by rw [hspan]; exact hy)
      refine ⟨a + b, ?_⟩
      rw [map_add, ha, hb]
      rfl
  | smul c x hx ih =>
      obtain ⟨a, ha⟩ := ih (by rw [hspan]; exact hx)
      refine ⟨c • a, ?_⟩
      rw [map_smul, ha]
      rfl

/-- The actual equivalence between the two general Specht representations. -/
noncomputable def wordSliceSpechtEquiv {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    Representation.Equiv (OAI.Saxl.spechtRep t) (spechtRepresentation ℂ μ) :=
  (wordToSliceIntertwining t).ofBijective
    ⟨wordToSliceSpecht_injective t, wordToSliceSpecht_surjective t⟩

/-- The two Specht models have equal finrank. -/
theorem finrank_wordSpecht_eq_sliceSpecht {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    Module.finrank ℂ (OAI.Saxl.Specht t) = Module.finrank ℂ (spechtSubmodule ℂ μ) :=
  (wordSliceSpechtEquiv t).toLinearEquiv.finrank_eq

/-- Arbitrary-rank word-space and slice Specht finranks agree. -/
theorem finrank_wordSpecht_eq_sliceSpecht_general {n : ℕ} {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau n μ) :
    Module.finrank ℂ (OAI.Saxl.Specht t) = Module.finrank ℂ (spechtSubmodule ℂ μ) := by
  have hn := card_eq_of_wordTableau t
  subst n
  exact finrank_wordSpecht_eq_sliceSpecht t

end

end LargestTypicalDegrees
