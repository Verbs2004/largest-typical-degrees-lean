import SpechtDegreeSumSquares

/-!
# The standard-polytabloid basis and Specht dimension

The standard-tableau lower bounds are squeezed by the two squared-sum
identities.  Thus standard polytabloids span the whole Specht module and form a
basis.  This is a character-theoretic alternative to Garnir straightening; no
Garnir relation or RSK theorem is assumed.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The accepted-partition Specht degree is exactly the standard-tableau
count. -/
theorem partitionStandardTableauCount_eq_finrank_acceptedSaxl {n : ℕ}
    (P : Nat.Partition n) :
    partitionStandardTableauCount P =
      Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) := by
  classical
  have hle (Q : Nat.Partition n) :
      (partitionStandardTableauCount Q) ^ 2 ≤
        (Module.finrank ℂ (OAI.Saxl.Specht (OAI.Saxl.partitionTableau Q))) ^ 2 := by
    apply Nat.pow_le_pow_left _ 2
    rw [← acceptedSaxlTableau_eq]
    exact partitionStandardTableauCount_le_finrank_acceptedSaxl Q
  have hsum : (∑ Q : Nat.Partition n, (partitionStandardTableauCount Q) ^ 2) =
      ∑ Q : Nat.Partition n,
        (Module.finrank ℂ (OAI.Saxl.Specht (OAI.Saxl.partitionTableau Q))) ^ 2 := by
    rw [sum_partitionStandardTableauCount_sq, OAI.Saxl.sum_specht_finrank_sq]
  have heq := (Finset.sum_eq_sum_iff_of_le
    (s := (Finset.univ : Finset (Nat.Partition n)))
    (fun Q hQ => hle Q)).mp hsum
  have hsq := heq P (Finset.mem_univ P)
  have hcount := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  rw [acceptedSaxlTableau_eq]
  exact hcount

/-- The ordinary slice-tabloid Specht module has the standard-tableau
dimension. -/
theorem finrank_spechtSubmodule_eq_standardTableauCount (μ : YoungDiagram) :
    Module.finrank ℂ (spechtSubmodule ℂ μ) = StandardYoungTableau.count μ := by
  classical
  let P := (partitionYoungDiagramEquiv μ.card).symm ⟨μ, rfl⟩
  have hμ : ((partitionYoungDiagramEquiv μ.card) P).1 = μ := by
    exact congrArg Subtype.val ((partitionYoungDiagramEquiv μ.card).apply_symm_apply ⟨μ, rfl⟩)
  have hP := partitionStandardTableauCount_eq_finrank_acceptedSaxl P
  calc
    Module.finrank ℂ (spechtSubmodule ℂ μ) =
        Module.finrank ℂ (spechtSubmodule ℂ ((partitionYoungDiagramEquiv μ.card P).1)) := by
      rw [hμ]
    _ = Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) :=
      (finrank_wordSpecht_eq_sliceSpecht_general (acceptedSaxlTableau P)).symm
    _ = partitionStandardTableauCount P := hP.symm
    _ = StandardYoungTableau.count μ := by
      change StandardYoungTableau.count ((partitionYoungDiagramEquiv μ.card P).1) = _
      rw [hμ]

/-- Every word-space Specht model has the standard-tableau dimension. -/
theorem finrank_wordSpecht_eq_standardTableauCount_general {n : ℕ} {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau n μ) :
    Module.finrank ℂ (OAI.Saxl.Specht t) = StandardYoungTableau.count μ :=
  (finrank_wordSpecht_eq_sliceSpecht_general t).trans
    (finrank_spechtSubmodule_eq_standardTableauCount μ)

/-- Standard vectors span the ordinary Specht submodule. -/
theorem standardSpechtVector_span (μ : YoungDiagram) :
    Submodule.span ℂ (Set.range (standardSpechtVector ℂ (μ := μ))) = ⊤ := by
  apply (standardSpechtVector_linearIndependent ℂ).span_eq_top_of_card_eq_finrank'
  exact (card_standardSpechtVector_indices μ).trans
    (finrank_spechtSubmodule_eq_standardTableauCount μ).symm

/-- The standard polytabloids form a genuine basis of the whole ordinary
Specht submodule. -/
noncomputable def standardSpechtBasis (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) ℂ (spechtSubmodule ℂ μ) :=
  basisOfLinearIndependentOfCardEqFinrank' (standardSpechtVector ℂ)
    (standardSpechtVector_linearIndependent ℂ)
    ((card_standardSpechtVector_indices μ).trans
      (finrank_spechtSubmodule_eq_standardTableauCount μ).symm)

@[simp] theorem standardSpechtBasis_apply (μ : YoungDiagram)
    (T : StandardYoungTableau μ) :
    standardSpechtBasis μ T = standardSpechtVector ℂ T := by
  simp [standardSpechtBasis]

/-- The ambient standard-polytabloid span is the entire Specht submodule. -/
theorem standardPolytabloidSpan_eq_spechtSubmodule (μ : YoungDiagram) :
    Submodule.span ℂ (Set.range (standardPolytabloid ℂ (μ := μ))) =
      spechtSubmodule ℂ μ := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨S, rfl⟩ := hx
    exact polytabloid_mem_spechtSubmodule ℂ (YoungTableau.ofStandard S)
  · rw [spechtSubmodule, Submodule.span_le]
    intro x hx
    obtain ⟨T, rfl⟩ := hx
    let v : spechtSubmodule ℂ μ :=
      ⟨polytabloid ℂ T, polytabloid_mem_spechtSubmodule ℂ T⟩
    have hv : v ∈ Submodule.span ℂ (Set.range (standardSpechtVector ℂ (μ := μ))) := by
      rw [standardSpechtVector_span]
      trivial
    change v.1 ∈ Submodule.span ℂ (Set.range (standardPolytabloid ℂ (μ := μ)))
    exact Submodule.span_induction
      (p := fun x _ => x.1 ∈ Submodule.span ℂ (Set.range (standardPolytabloid ℂ (μ := μ))))
      (fun x hx => by
        obtain ⟨S, rfl⟩ := hx
        exact Submodule.subset_span ⟨S, rfl⟩)
      (Submodule.zero_mem _)
      (fun x y hx hy ihx ihy => Submodule.add_mem _ ihx ihy)
      (fun c x hx ih => Submodule.smul_mem _ c ih) hv

/-- Every polytabloid, standard or not, belongs to the standard-polytabloid
span. -/
theorem polytabloid_mem_standardPolytabloidSpan {μ : YoungDiagram}
    (T : YoungTableau μ) :
    polytabloid ℂ T ∈ Submodule.span ℂ (Set.range (standardPolytabloid ℂ (μ := μ))) := by
  rw [standardPolytabloidSpan_eq_spechtSubmodule]
  exact polytabloid_mem_spechtSubmodule ℂ T

/-- Standard vectors span every accepted word-space Specht model. -/
theorem wordStandardSpechtVector_span {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    Submodule.span ℂ (Set.range (wordStandardSpechtVector t)) = ⊤ := by
  apply (wordStandardSpechtVector_linearIndependent t).span_eq_top_of_card_eq_finrank'
  exact (card_standardSpechtVector_indices μ).trans
    (finrank_wordSpecht_eq_standardTableauCount_general t).symm

/-- The standard word-space polytabloids form a basis of the whole accepted
word-space Specht module. -/
noncomputable def wordStandardSpechtBasis {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) :
    Module.Basis (StandardYoungTableau μ) ℂ (OAI.Saxl.Specht t) :=
  basisOfLinearIndependentOfCardEqFinrank' (wordStandardSpechtVector t)
    (wordStandardSpechtVector_linearIndependent t)
    ((card_standardSpechtVector_indices μ).trans
      (finrank_wordSpecht_eq_standardTableauCount_general t).symm)

@[simp] theorem wordStandardSpechtBasis_apply {μ : YoungDiagram}
    (t : OAI.Saxl.Tableau μ.card μ) (T : StandardYoungTableau μ) :
    wordStandardSpechtBasis t T = wordStandardSpechtVector t T := by
  simp [wordStandardSpechtBasis]

/-- Every irreducible symmetric-group degree is a standard-tableau count. -/
theorem irreducible_finrank_eq_partitionStandardTableauCount {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible] :
    ∃ P : Nat.Partition n, Module.finrank ℂ V = partitionStandardTableauCount P := by
  obtain ⟨P, hP⟩ := irreducible_finrank_eq_acceptedSaxl ρ
  exact ⟨P, hP.trans (partitionStandardTableauCount_eq_finrank_acceptedSaxl P).symm⟩

end

end LargestTypicalDegrees
