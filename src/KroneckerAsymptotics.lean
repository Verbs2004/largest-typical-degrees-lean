import MaximalKroneckerAsymptotics
import TypicalKroneckerError
import KroneckerTotalVariation

/-!
# Root-ready Kronecker asymptotic reductions

This umbrella combines the maximal and typical reductions.  The theorem below
is the complete Section 6 deduction of part (2) from the three Plancherel
entropy error estimates.  It also includes the already unconditional (given a
real character table) positivity and total-variation conclusions.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical Topology
open Finset Filter MeasureTheory Asymptotics

section TypicalPackage

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Triple]
variable [∀ n, MeasurableSingletonClass (T n).Triple]

local instance instFintypeIndexKroneckerAsymptotics (n : ℕ) :
    Fintype (T n).Index := (T n).fintypeIndex

/-- **Typical-Kronecker asymptotic package.**  Under any coupling across ranks,
the three entropy error estimates imply eventual positivity and the paper's
centered logarithmic `O(n^(1/4) log(n+2)^3)` bound.  The squared-Kronecker law
simultaneously satisfies the unconditional `O(n⁻¹)` total-variation estimate. -/
theorem typical_kronecker_asymptotic_of_inputs
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ}
    (hI₁ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).1 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError)
    (hI₂ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.1 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError)
    (hI₃ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.2 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (T n).kroneckerTV) =O[atTop] (fun n => (n : ℝ)⁻¹)) := by
  exact ⟨ae_eventually_coeff_pos T X hX,
    ae_isBigO_log_coeff_paperError T X hX hI₁ hI₂ hI₃,
    isBigO_kroneckerTV_inverse_nat T⟩

end TypicalPackage

end LargestTypicalDegrees
