import ResidualWindowCount
import LargestTypicalDegreesIntegration

/-!
# Integer-window decomposition of the interval energy

The squared discrepancy of a binary/integer configuration from a real
reference profile is decomposed exactly into reference, linear, and residual
terms.  This is the finite algebraic input to both the rounding energy and the
fixed-lag crystallization estimates.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Integer count in the forward window `[a,a+h)`. -/
def integerWindowCount (eta : ℤ → ℤ) (a : ℤ) (h : ℕ) : ℤ :=
  ∑ i ∈ Ico a (a + (h : ℤ)), eta i

/-- Real reference mass in the same window. -/
noncomputable def referenceWindowMean (rho : ℤ → ℝ) (a : ℤ) (h : ℕ) : ℝ :=
  intervalSum rho a h

/-- The discrepancy of an integer-valued configuration is its integer window
count minus the real reference mean. -/
theorem intervalSum_integer_sub_reference (eta : ℤ → ℤ) (rho : ℤ → ℝ) (a : ℤ) (h : ℕ) :
    intervalSum (fun i => (eta i : ℝ) - rho i) a h =
      (integerWindowCount eta a h : ℝ) - referenceWindowMean rho a h := by
  simp only [intervalSum, integerWindowCount, referenceWindowMean,
    Finset.sum_sub_distrib, Int.cast_sum]

/-- Reference term at one lag. -/
noncomputable def referenceWindowEnergy (N : ℕ) (h : ℕ) (rho : ℤ → ℝ) : ℝ :=
  ∑ a ∈ startBox N h, roundingQ (referenceWindowMean rho a h)

/-- Linear term at one lag. -/
noncomputable def linearWindowEnergy (N : ℕ) (h : ℕ) (eta : ℤ → ℤ) (rho : ℤ → ℝ) : ℝ :=
  ∑ a ∈ startBox N h, roundingS (referenceWindowMean rho a h) *
    ((integerWindowCount eta a h : ℝ) - referenceWindowMean rho a h)

/-- Nonnegative integer residual at one lag. -/
noncomputable def residualWindowEnergy (N : ℕ) (h : ℕ) (eta : ℤ → ℤ) (rho : ℤ → ℝ) : ℝ :=
  ∑ a ∈ startBox N h, roundingResidual (integerWindowCount eta a h)
    (referenceWindowMean rho a h)

/-- Exact pointwise integer-rounding decomposition of a squared interval
sum. -/
theorem intervalSum_integer_sub_sq (eta : ℤ → ℤ) (rho : ℤ → ℝ) (a : ℤ) (h : ℕ) :
    (intervalSum (fun i => (eta i : ℝ) - rho i) a h) ^ 2 =
      roundingQ (referenceWindowMean rho a h) +
      roundingS (referenceWindowMean rho a h) *
        ((integerWindowCount eta a h : ℝ) - referenceWindowMean rho a h) +
      roundingResidual (integerWindowCount eta a h) (referenceWindowMean rho a h) := by
  rw [intervalSum_integer_sub_reference]
  exact integer_discrepancy (integerWindowCount eta a h) (referenceWindowMean rho a h)

/-- Exact reference--linear--residual decomposition of `intervalEnergy`. -/
theorem intervalEnergy_eq_reference_add_linear_add_residual (N : ℕ) (h : ℕ)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    intervalEnergy N h (fun i => (eta i : ℝ) - rho i) =
      referenceWindowEnergy N h rho + linearWindowEnergy N h eta rho +
        residualWindowEnergy N h eta rho := by
  unfold intervalEnergy referenceWindowEnergy linearWindowEnergy residualWindowEnergy
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  exact intervalSum_integer_sub_sq eta rho a h

/-- Reference energies are nonnegative. -/
theorem referenceWindowEnergy_nonneg (N : ℕ) (h : ℕ) (rho : ℤ → ℝ) :
    0 ≤ referenceWindowEnergy N h rho := by
  apply sum_nonneg
  intro a ha
  exact roundingQ_nonneg _

/-- Residual energies are nonnegative. -/
theorem residualWindowEnergy_nonneg (N : ℕ) (h : ℕ) (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    0 ≤ residualWindowEnergy N h eta rho := by
  apply sum_nonneg
  intro a ha
  exact roundingResidual_nonneg _ _

/-- Dropping the integer residual gives the exact Sturmian lower bound for one
lag. -/
theorem reference_add_linear_le_intervalEnergy (N : ℕ) (h : ℕ)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    referenceWindowEnergy N h rho + linearWindowEnergy N h eta rho ≤
      intervalEnergy N h (fun i => (eta i : ℝ) - rho i) := by
  rw [intervalEnergy_eq_reference_add_linear_add_residual]
  have hr := residualWindowEnergy_nonneg N h eta rho
  linarith

/-- Finite weighted version of the exact decomposition. -/
theorem weighted_intervalEnergy_eq_reference_add_linear_add_residual
    (N : ℕ) (lags : Finset ℕ) (c : ℕ → ℝ) (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    (∑ h ∈ lags, c h * intervalEnergy N h (fun i => (eta i : ℝ) - rho i)) =
      (∑ h ∈ lags, c h * referenceWindowEnergy N h rho) +
      (∑ h ∈ lags, c h * linearWindowEnergy N h eta rho) +
      (∑ h ∈ lags, c h * residualWindowEnergy N h eta rho) := by
  simp_rw [intervalEnergy_eq_reference_add_linear_add_residual, mul_add]
  rw [sum_add_distrib, sum_add_distrib]

/-- Nonnegative weights preserve the residual lower bound. -/
theorem weighted_reference_add_linear_le_intervalEnergy
    (N : ℕ) (lags : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ h ∈ lags, 0 ≤ c h)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    (∑ h ∈ lags, c h * referenceWindowEnergy N h rho) +
      (∑ h ∈ lags, c h * linearWindowEnergy N h eta rho) ≤
    ∑ h ∈ lags, c h * intervalEnergy N h (fun i => (eta i : ℝ) - rho i) := by
  rw [weighted_intervalEnergy_eq_reference_add_linear_add_residual]
  have hr : 0 ≤ ∑ h ∈ lags, c h * residualWindowEnergy N h eta rho := by
    apply sum_nonneg
    intro h hh
    exact mul_nonneg (hc h hh) (residualWindowEnergy_nonneg N h eta rho)
  linarith

/-- The one-lag residual energy as a sum over the start-box subtype. -/
theorem residualWindowEnergy_eq_subtype_sum (N : ℕ) (h : ℕ)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    residualWindowEnergy N h eta rho =
      ∑ a : startBox N h, roundingResidual (integerWindowCount eta a h)
        (referenceWindowMean rho a h) := by
  unfold residualWindowEnergy
  rw [Finset.univ_eq_attach]
  exact (Finset.sum_attach (startBox N h) (fun a : ℤ =>
    roundingResidual (integerWindowCount eta a h) (referenceWindowMean rho a h))).symm

/-- Bad windows on the actual finite start box are controlled by the one-lag
residual energy. -/
theorem two_mul_residualBadWindowCount_startBox_le (N : ℕ) (h : ℕ)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ) :
    2 * (residualBadWindowCount
      (fun a : startBox N h => integerWindowCount eta a h)
      (fun a => referenceWindowMean rho a h) : ℝ) ≤ residualWindowEnergy N h eta rho := by
  rw [residualWindowEnergy_eq_subtype_sum]
  exact two_mul_residualBadWindowCount_le_sum _ _

/-- Away from integral reference means, the residual controls the number of
windows failing the floor/ceiling two-value condition. -/
theorem two_mul_nonTwoValueWindowCount_startBox_le (N : ℕ) (h : ℕ)
    (eta : ℤ → ℤ) (rho : ℤ → ℝ)
    (hm : ∀ a : startBox N h, Int.fract (referenceWindowMean rho a h) ≠ 0) :
    2 * (nonTwoValueWindowCount
      (fun a : startBox N h => integerWindowCount eta a h)
      (fun a => referenceWindowMean rho a h) : ℝ) ≤ residualWindowEnergy N h eta rho := by
  rw [residualWindowEnergy_eq_subtype_sum]
  exact two_mul_nonTwoValueWindowCount_le_sum _ _ hm

end LargestTypicalDegrees
