/-
Complex one-variable slices of multivariate real polynomials, and their
compatibility with formal partial differentiation.
-/
import StableDerivative

open scoped BigOperators Polynomial
open Finset

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

variable {α : Type*}

/-- The complex coefficient map used to inspect the `none` variable. -/
noncomputable def optionSliceMap (z : Option α → ℂ) :
    MvPolynomial α ℝ →+* ℂ :=
  MvPolynomial.eval₂Hom Complex.ofRealHom (z ∘ Option.some)

/-- The ordinary complex polynomial obtained by fixing every `some` variable. -/
noncomputable def optionSlice (z : Option α → ℂ) (f : MvPolynomial (Option α) ℝ) : ℂ[X] :=
  (MvPolynomial.optionEquivLeft ℝ α f).map (optionSliceMap z)

@[simp] lemma eval_optionSlice (z : Option α → ℂ) (f : MvPolynomial (Option α) ℝ) :
    (optionSlice z f).eval (z none) = MvPolynomial.eval₂ Complex.ofRealHom z f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [optionSlice, optionSliceMap]
  | add p q hp hq =>
      rw [show optionSlice z (p + q) = optionSlice z p + optionSlice z q by
        simp [optionSlice]]
      simp [hp, hq]
  | mul_X p i hp =>
      cases i with
      | none =>
          rw [show optionSlice z (p * X none) = optionSlice z p * Polynomial.X by
            simp [optionSlice, optionSliceMap]]
          simp [hp]
      | some j =>
          rw [show optionSlice z (p * X (some j)) =
            optionSlice z p * Polynomial.C (z (some j)) by
              simp [optionSlice, optionSliceMap]]
          simp [hp]

@[simp] lemma optionSlice_pderiv_none (z : Option α → ℂ)
    (f : MvPolynomial (Option α) ℝ) :
    optionSlice z (MvPolynomial.pderiv none f) = (optionSlice z f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [optionSlice]
  | add p q hp hq =>
      rw [show optionSlice z (MvPolynomial.pderiv none (p + q)) =
        optionSlice z (MvPolynomial.pderiv none p) +
          optionSlice z (MvPolynomial.pderiv none q) by simp [optionSlice]]
      rw [hp, hq]
      simp [optionSlice, Polynomial.derivative_add]
  | mul_X p i hp =>
      cases i with
      | none =>
          calc
            optionSlice z (MvPolynomial.pderiv none (p * X none)) =
                optionSlice z p + Polynomial.X *
                  optionSlice z (MvPolynomial.pderiv none p) := by
                    simp [optionSlice, MvPolynomial.pderiv_mul, mul_comm]
            _ = (optionSlice z (p * X none)).derivative := by
                  rw [hp]
                  simp [optionSlice, optionSliceMap, Polynomial.derivative_map, mul_comm]
      | some j =>
          calc
            optionSlice z (MvPolynomial.pderiv none (p * X (some j))) =
                Polynomial.C (z (some j)) *
                  optionSlice z (MvPolynomial.pderiv none p) := by
                    simp [optionSlice, optionSliceMap, MvPolynomial.pderiv_mul]
            _ = (optionSlice z (p * X (some j))).derivative := by
                  rw [hp]
                  simp [optionSlice, optionSliceMap, Polynomial.derivative_map, mul_comm]

/-- Gauss--Lucas applied to the `none` slice.  The extra hypothesis is exactly
that the slice at the desired point is nonconstant; it excludes the degenerate
zero-polynomial convention issue without weakening the strict integrated
strong-Rayleigh predicate. -/
theorem eval₂_pderiv_none_ne_zero {f : MvPolynomial (Option α) ℝ}
    (hf : StrongRayleighRealPolynomial f) (z : Option α → ℂ)
    (hz : ∀ i, 0 < (z i).im)
    (hdeg : 0 < (optionSlice z f).degree) :
    MvPolynomial.eval₂ Complex.ofRealHom z (MvPolynomial.pderiv none f) ≠ 0 := by
  rw [← eval_optionSlice, optionSlice_pderiv_none]
  apply eval_derivative_ne_zero_of_slice (hz none) _ hdeg
  intro w hw
  let z' : Option α → ℂ := fun i => Option.elim i w (z ∘ Option.some)
  have heval : (optionSlice z f).eval w = MvPolynomial.eval₂ Complex.ofRealHom z' f := by
    rw [← eval_optionSlice z' f]
    congr 1 <;> simp [z', optionSlice, optionSliceMap, Function.comp_def]
  rw [heval]
  apply hf
  intro i
  cases i <;> simp [z', hw, hz, Function.comp_def]

end LargestTypicalDegrees.Concentration.Phase6
