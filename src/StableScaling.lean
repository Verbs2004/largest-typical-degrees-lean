/-
Positive coordinate scaling for strict real-stable polynomials.
-/
import StableReverse

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

/-- Independent scaling of every polynomial variable by a real number. -/
noncomputable def scaleVariables {α : Type*} (c : α → ℝ) (f : MvPolynomial α ℝ) :
    MvPolynomial α ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.C (c i) * MvPolynomial.X i) f

@[simp] lemma eval₂_scaleVariables {α : Type*} (c : α → ℝ) (f : MvPolynomial α ℝ)
    (z : α → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (scaleVariables c f) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (c i : ℂ) * z i) f := by
  rw [scaleVariables, ← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  simp

/-- Positive real coordinate scalings preserve the open upper half-plane and
hence strict real stability. -/
theorem strongRayleighRealPolynomial_scaleVariables {α : Type*} {c : α → ℝ}
    {f : MvPolynomial α ℝ} (hf : StrongRayleighRealPolynomial f) (hc : ∀ i, 0 < c i) :
    StrongRayleighRealPolynomial (scaleVariables c f) := by
  intro z hz
  rw [eval₂_scaleVariables]
  apply hf
  intro i
  simpa [Complex.mul_im] using mul_pos (hc i) (hz i)

/-- Positive scaling of the distinguished `none` coordinate only. -/
noncomputable def scaleNone {α : Type*} (c : ℝ) (f : MvPolynomial (Option α) ℝ) :
    MvPolynomial (Option α) ℝ :=
  scaleVariables (fun i => Option.elim i c (fun _ => 1)) f

lemma scaleNone_eq_scaleVariables {α : Type*} (c : ℝ) (f : MvPolynomial (Option α) ℝ) :
    scaleNone c f = scaleVariables (fun i => Option.elim i c (fun _ => 1)) f := rfl

theorem strongRayleighRealPolynomial_scaleNone {α : Type*} {c : ℝ}
    {f : MvPolynomial (Option α) ℝ} (hf : StrongRayleighRealPolynomial f) (hc : 0 < c) :
    StrongRayleighRealPolynomial (scaleNone c f) := by
  apply strongRayleighRealPolynomial_scaleVariables hf
  intro i
  cases i <;> simp [hc]

end LargestTypicalDegrees.Concentration.Phase6
