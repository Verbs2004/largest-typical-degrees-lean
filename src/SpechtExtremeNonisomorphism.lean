import SpechtRankTransport

/-!
# Nonisomorphism of the extreme Specht modules

For rank at least two, a transposition acts trivially on the one-row Specht
module and by `-1` on the one-column Specht module.  Hence they are not
equivalent representations.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The trivial and scalar-sign representations are nonisomorphic in rank at
least two, using representation equivalences directly. -/
theorem not_nonempty_trivial_equiv_scalarSign {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty ((Representation.trivial ℂ (Sym n) ℂ).Equiv
      (scalarSignRepresentation ℂ n)) := by
  rintro ⟨e⟩
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    simp [x, y] at hv
  let g : Sym n := Equiv.swap x y
  have hsign : Equiv.Perm.sign g = -1 := Equiv.Perm.sign_swap hxy
  have h := Representation.IntertwiningMap.isIntertwining
    (Representation.trivial ℂ (Sym n) ℂ) (scalarSignRepresentation ℂ n)
    e.toIntertwiningMap g (1 : ℂ)
  rw [Representation.trivial_apply, scalarSignRepresentation_apply] at h
  have hne : e (1 : ℂ) ≠ 0 := by
    intro hz
    have hi := e.toLinearEquiv.injective (a₁ := (1 : ℂ)) (a₂ := 0) (by simpa using hz)
    exact one_ne_zero hi
  apply hne
  change e (1 : ℂ) = signScalar ℂ g * e (1 : ℂ) at h
  rw [show signScalar ℂ g = -1 by simp [signScalar, hsign]] at h
  have hz := congrArg (fun z : ℂ => z + e (1 : ℂ)) h
  simpa [add_assoc] using hz

/-- The one-row and one-column Specht representations are nonisomorphic in rank
at least two, after their canonical transport to the same group `Sym n`. -/
theorem not_nonempty_trivialSpechtEquiv_signSpecht {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty ((rankTransportSpecht ℂ (trivialShape n) (card_trivialShape n)).Equiv
      (rankTransportSpecht ℂ (signShape n) (card_signShape n))) := by
  rintro ⟨i⟩
  let a := (rankTrivialSpechtEquiv n).symm
  let b := rankSignSpechtEquiv n
  exact not_nonempty_trivial_equiv_scalarSign hn ⟨a.trans (i.trans b)⟩

/-- The one-row Specht degree agrees with its standard-tableau count. -/
@[simp] theorem finrank_trivialSpecht_eq_count (n : ℕ) :
    Module.finrank ℂ (spechtSubmodule ℂ (trivialShape n)) =
      partitionStandardTableauCount (Nat.Partition.indiscrete n) := by
  rw [finrank_trivialSpecht, partitionStandardTableauCount_indiscrete]

/-- The one-column Specht degree agrees with its standard-tableau count. -/
@[simp] theorem finrank_signSpecht_eq_count (n : ℕ) :
    Module.finrank ℂ (spechtSubmodule ℂ (signShape n)) =
      partitionStandardTableauCount (onesPartition n) := by
  rw [← columnPartition_eq_onesPartition, finrank_signSpecht,
    partitionStandardTableauCount_columnPartition]

end

end LargestTypicalDegrees
