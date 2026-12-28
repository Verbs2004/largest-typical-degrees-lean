import SaxlSliceEquivalence
import SaxlAcceptedInterface

/-!
# Standard-tableau lower bounds for actual representation degrees

These are one-sided bounds.  They are not presented as the still-missing
standard-tableau dimension formula.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Accepted-partition word-space Specht finrank is bounded below by the
accepted standard-tableau count. -/
theorem partitionStandardTableauCount_le_finrank_acceptedSaxl {n : ℕ}
    (P : Nat.Partition n) :
    partitionStandardTableauCount P ≤
      Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) :=
  standardTableauCount_le_finrank_wordSpecht_general (acceptedSaxlTableau P)

/-- Every finite-dimensional complex irreducible symmetric-group
representation has some accepted partition whose tableau count is a lower
bound for its degree. -/
theorem exists_partition_count_le_irreducible_finrank {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible] :
    ∃ P : Nat.Partition n, partitionStandardTableauCount P ≤ Module.finrank ℂ V := by
  obtain ⟨P, hP⟩ := irreducible_finrank_eq_acceptedSaxl ρ
  refine ⟨P, ?_⟩
  rw [hP]
  exact partitionStandardTableauCount_le_finrank_acceptedSaxl P

end

end LargestTypicalDegrees
