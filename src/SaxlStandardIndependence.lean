import SaxlWordTabloid
import SaxlSpechtSubmodule

/-!
# Standard-polytabloid independence in the accepted word-space model

Standard tableaux index explicit group translates of the generating word-space
polytabloid.  The equivariant transport to the slice-tabloid model identifies
these vectors with the standard polytabloids, whose independence was proved in
`SpechtStandardIndependence`.  This file makes no spanning assertion.
-/

open scoped BigOperators

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A group element translating the reference filling to a chosen standard
one. -/
def standardTranslate {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (S : StandardYoungTableau μ) : Sym μ.card :=
  (YoungTableau.exists_smul_eq (fillingOfTableau t) (YoungTableau.ofStandard S)).choose

@[simp] theorem standardTranslate_smul {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (S : StandardYoungTableau μ) :
    standardTranslate t S • fillingOfTableau t = YoungTableau.ofStandard S :=
  (YoungTableau.exists_smul_eq (fillingOfTableau t) (YoungTableau.ofStandard S)).choose_spec

/-- The standard word-space polytabloid, as an explicit group translate of the
reference polytabloid. -/
def wordStandardPolytabloid {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (S : StandardYoungTableau μ) : OAI.Saxl.WordSpace μ.card (μ.colLen 0) :=
  OAI.Saxl.wordRep μ.card (μ.colLen 0) (standardTranslate t S) (OAI.Saxl.polytabloid t)

@[simp] theorem wordTabloidMap_wordStandardPolytabloid {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (S : StandardYoungTableau μ) :
    wordTabloidMap t (wordStandardPolytabloid t S) = standardPolytabloid ℂ S := by
  rw [wordStandardPolytabloid, wordTabloidMap_wordRep, wordTabloidMap_polytabloid,
    polytabloid_equivariant, standardTranslate_smul]
  rfl

/-- The standard word-space vector in the actual Specht submodule. -/
def wordStandardSpechtVector {μ : YoungDiagram} (t : OAI.Saxl.Tableau μ.card μ)
    (S : StandardYoungTableau μ) : OAI.Saxl.Specht t :=
  ⟨wordStandardPolytabloid t S,
    (OAI.Saxl.spechtSub t).apply_mem_toSubmodule (standardTranslate t S)
      (OAI.Saxl.mem_cyclic _ _)⟩

@[simp] theorem wordStandardSpechtVector_coe {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (S : StandardYoungTableau μ) :
    (wordStandardSpechtVector t S : OAI.Saxl.WordSpace μ.card (μ.colLen 0)) =
      wordStandardPolytabloid t S := rfl

/-- The explicit standard word-space polytabloids are linearly independent. -/
theorem wordStandardPolytabloid_linearIndependent {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    LinearIndependent ℂ (wordStandardPolytabloid t) := by
  apply LinearIndependent.of_comp (wordTabloidMap t)
  have he : (wordTabloidMap t) ∘ wordStandardPolytabloid t = standardPolytabloid ℂ := by
    funext S
    exact wordTabloidMap_wordStandardPolytabloid t S
  rw [he]
  exact standardPolytabloid_linearIndependent ℂ

/-- Standard vectors are linearly independent in the accepted word-space
Specht model. -/
theorem wordStandardSpechtVector_linearIndependent {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    LinearIndependent ℂ (wordStandardSpechtVector t) := by
  apply LinearIndependent.of_comp (OAI.Saxl.spechtSub t).toSubmodule.subtype
  change LinearIndependent ℂ (wordStandardPolytabloid t)
  exact wordStandardPolytabloid_linearIndependent t

/-- The standard-tableau count bounds the finrank of the accepted word-space
Specht model. -/
theorem standardTableauCount_le_finrank_wordSpecht {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    StandardYoungTableau.count μ ≤ Module.finrank ℂ (OAI.Saxl.Specht t) := by
  have h := (wordStandardSpechtVector_linearIndependent t).fintype_card_le_finrank
  simpa only [StandardYoungTableau.count] using h

/-- Every word-space tableau has a natural cardinality equality. -/
theorem card_eq_of_wordTableau {n : ℕ} {μ : YoungDiagram} (t : OAI.Saxl.Tableau n μ) :
    μ.card = n := by
  have h := (Fintype.card_congr t).symm
  simpa only [Fintype.card_fin, Fintype.card_coe, YoungDiagram.card] using h

/-- The finrank lower bound for an arbitrary-rank word-space tableau. -/
theorem standardTableauCount_le_finrank_wordSpecht_general {n : ℕ} {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau n μ) :
    StandardYoungTableau.count μ ≤ Module.finrank ℂ (OAI.Saxl.Specht t) := by
  have hn := card_eq_of_wordTableau t
  subst n
  exact standardTableauCount_le_finrank_wordSpecht t

/-- The explicit standard word-space polytabloids form a basis of their own
span, not asserted to be the whole word-space Specht module. -/
noncomputable def wordStandardPolytabloidSpanBasis {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) : Module.Basis (StandardYoungTableau μ) ℂ
      (Submodule.span ℂ (Set.range (wordStandardPolytabloid t))) :=
  Module.Basis.span (wordStandardPolytabloid_linearIndependent t)

/-- The standard word-space span has the standard-tableau finrank. -/
theorem finrank_wordStandardPolytabloidSpan {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (wordStandardPolytabloid t))) =
      StandardYoungTableau.count μ :=
  Module.finrank_eq_card_basis (wordStandardPolytabloidSpanBasis t)

end

end LargestTypicalDegrees
