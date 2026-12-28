/-
Basic closure operations for the integrated strong-Rayleigh predicate.
-/
import ContractionStability

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase6

/-- Stability is preserved by renaming variables: identification of variables
is allowed, not merely injective renaming. -/
theorem strongRayleighRealPolynomial_rename {α β : Type*} (r : α → β)
    {f : MvPolynomial α ℝ} (hf : StrongRayleighRealPolynomial f) :
    StrongRayleighRealPolynomial (MvPolynomial.rename r f) := by
  intro z hz
  rw [MvPolynomial.eval₂_rename]
  exact hf (z ∘ r) (fun i => hz (r i))

/-- A nonzero real scalar multiple of a stable polynomial is stable. -/
theorem strongRayleighRealPolynomial_C_mul {α : Type*} {f : MvPolynomial α ℝ}
    (hf : StrongRayleighRealPolynomial f) {c : ℝ} (hc : c ≠ 0) :
    StrongRayleighRealPolynomial (MvPolynomial.C c * f) := by
  intro z hz
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  exact mul_ne_zero (by simpa using hc) (hf z hz)

/-- Stability is preserved by substituting a real constant for one variable
and retaining all remaining variables. -/
theorem strongRayleighRealPolynomial_eval₂_real {α β : Type*}
    {f : MvPolynomial α ℝ} (hf : StrongRayleighRealPolynomial f)
    (r : α → β) (a : α → ℝ) :
    StrongRayleighRealPolynomial
      (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X (r i) + MvPolynomial.C (a i)) f) := by
  intro z hz
  rw [← MvPolynomial.eval₂_assoc]
  apply hf
  intro i
  simpa [Complex.add_im] using hz (r i)

end LargestTypicalDegrees.Concentration.Phase6
