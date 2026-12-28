import SaxlDegreeBounds
import StandardTableauSumSquares

/-!
# Sum of squared Specht degrees

The class function supported at the identity is expanded in the completed
Specht-character basis.  Orthogonality computes its coefficients, and
evaluation at the identity proves the regular-degree sum formula.
-/

namespace OAI
namespace Saxl

open scoped BigOperators
open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The regular class function, supported at the group identity. -/
def regularClassFunction (n : ℕ) : classFunctions n where
  val g := if g = 1 then (Nat.card (Equiv.Perm (Fin n)) : ℂ) else 0
  property := by
    intro g h hgh
    have hc : IsConj g h := isConj_of_permPartition_eq hgh
    by_cases hg : g = 1
    · subst g
      have hh : h = 1 := isConj_one_right.mp hc
      subst h
      rfl
    · have hh : h ≠ 1 := by
        intro hh
        subst h
        exact hg (isConj_one_left.mp hc)
      simp [hg, hh]

/-- Pairing a Specht character with the regular class function gives its
degree. -/
theorem charFunctional_regularClassFunction {n : ℕ} (P : Nat.Partition n) :
    charFunctional (spechtCharacter P).val (regularClassFunction n).val =
      (Module.finrank ℂ (Specht (partitionTableau P)) : ℂ) := by
  classical
  letI : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (complex_card_ne_zero _)
  rw [charFunctional]
  have hcard : (Nat.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := complex_card_ne_zero _
  calc
    (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
        ∑ g : Equiv.Perm (Fin n),
          (if g = 1 then (Nat.card (Equiv.Perm (Fin n)) : ℂ) else 0) *
            (spechtCharacter P).val g⁻¹ =
      (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
        ((Nat.card (Equiv.Perm (Fin n)) : ℂ) * (spechtCharacter P).val 1) := by
          apply congrArg
          rw [Finset.sum_eq_single 1]
          · simp
          · intro g hg hg1
            simp [hg1]
          · simp
    _ = (spechtCharacter P).val 1 := by
      rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    _ = (Module.finrank ℂ (Specht (partitionTableau P)) : ℂ) := by
      exact Representation.char_one _

/-- **Sum of squared dimensions of the Specht representations.** -/
theorem sum_specht_finrank_sq (n : ℕ) :
    (∑ P : Nat.Partition n,
      (Module.finrank ℂ (Specht (partitionTableau P))) ^ 2) = n.factorial := by
  classical
  letI : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (complex_card_ne_zero _)
  let δ := regularClassFunction n
  have hmem : δ ∈ Submodule.span ℂ (Set.range (spechtCharacter (n := n))) := by
    rw [spechtCharacter_span]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hcoeff (q : Nat.Partition n) :
      c q = (Module.finrank ℂ (Specht (partitionTableau q)) : ℂ) := by
    have hq := congrArg (fun f : classFunctions n =>
      charFunctional (spechtCharacter q).val f.val) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      smul_eq_mul] at hq
    change (∑ P : Nat.Partition n, c P *
      charFunctional (spechtCharacter q).val (spechtCharacter P).val) =
        charFunctional (spechtCharacter q).val δ.val at hq
    simp_rw [spechtCharacter_orthonormal] at hq
    have hq' : c q = charFunctional (spechtCharacter q).val δ.val := by
      simpa using hq
    rw [hq']
    exact charFunctional_regularClassFunction q
  have hone := congrArg (fun f : classFunctions n => f.val 1) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hone
  change (∑ P : Nat.Partition n, c P * (spechtCharacter P).val 1) = δ.val 1 at hone
  simp_rw [hcoeff] at hone
  have hchar (P : Nat.Partition n) : (spechtCharacter P).val 1 =
      (Module.finrank ℂ (Specht (partitionTableau P)) : ℂ) :=
    Representation.char_one _
  simp_rw [hchar, ← pow_two] at hone
  have hdelta : δ.val 1 = (n.factorial : ℂ) := by
    simp [δ, regularClassFunction, Fintype.card_perm]
  rw [hdelta] at hone
  exact_mod_cast hone

end

end Saxl
end OAI
