import HookEnergyExact

/-!
# Exact reference-profile expansion of the hook energy

This is the algebraic part of the hook-energy proposition.  Analytic estimates
for the reference energy, first variation, and centered diagonal are separate
inputs and are not assumed here.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- The diagonal term obtained by centering a binary configuration around a
real reference profile. -/
noncomputable def binaryReferenceDiagonal (N : ℕ) (rho : ℤ → ℝ) : ℝ :=
  ∑ i ∈ cellBox N, rho i * (1 - rho i)

/-- The linear remainder in the binary-centering identity. -/
noncomputable def binaryReferenceLinear (N : ℕ) (rho x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ cellBox N, (1 - 2 * rho i) * x i

/-- Exact binary-centering identity, summed over a finite box. -/
theorem sum_sq_sub_eq_binaryReference (N : ℕ) (rho eta : ℤ → ℝ)
    (heta : ∀ i, eta i = 0 ∨ eta i = 1) :
    (∑ i ∈ cellBox N, (eta i - rho i) ^ 2) =
      binaryReferenceDiagonal N rho + binaryReferenceLinear N rho (fun i => eta i - rho i) := by
  unfold binaryReferenceDiagonal binaryReferenceLinear
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact binary_centered_sq (heta i)

/-- Exact first-variation and interval-energy expansion around an arbitrary
vacuum reference profile. -/
theorem profileEnergy_eq_reference_add_intervalEnergy (N : ℕ) (t : ℝ)
    (rho eta : ℤ → ℝ) (heta_binary : ∀ i, eta i = 0 ∨ eta i = 1)
    (hrho : ∀ i, i ∉ cellBox N → rho i = vacuumProfile i)
    (heta : ∀ i, i ∉ cellBox N → eta i = vacuumProfile i)
    (hcharge : ∑ i ∈ cellBox N, (eta i - rho i) = 0) :
    profileEnergy (cellBox N) t eta = profileEnergy (cellBox N) t rho -
      2 * (∑ i ∈ cellBox N,
        truncPotential t (2 * N) rho i * (eta i - rho i)) +
      totalIntervalEnergy N (fun i => eta i - rho i) -
      Real.log 2 * binaryReferenceDiagonal N rho -
      Real.log 2 * binaryReferenceLinear N rho (fun i => eta i - rho i) := by
  let x : ℤ → ℝ := fun i => eta i - rho i
  have hx : ∀ i, i ∉ supportBox N → x i = 0 := by
    intro i hi
    have hi' : i ∉ cellBox N := by rwa [cellBox_eq_supportBox]
    simp [x, hrho i hi', heta i hi']
  have hxsum : ∑ i ∈ supportBox N, x i = 0 := by
    simpa only [cellBox_eq_supportBox, x] using hcharge
  have hvar := profileEnergy_sub_eq_truncFirstVariation N t rho x hrho
  have hE := neg_logQuadratic_eq_totalIntervalEnergy hx hxsum
  have hcenter := sum_sq_sub_eq_binaryReference N rho eta heta_binary
  have hfun : (fun i => rho i + x i) = eta := by
    funext i
    simp [x]
  rw [hfun, fullLogQuadratic_cellBox_eq_logQuadratic] at hvar
  change (∑ i ∈ cellBox N, x i ^ 2) =
    binaryReferenceDiagonal N rho + binaryReferenceLinear N rho x at hcenter
  calc
    profileEnergy (cellBox N) t eta = profileEnergy (cellBox N) t rho +
        (profileEnergy (cellBox N) t eta - profileEnergy (cellBox N) t rho) := by ring
    _ = profileEnergy (cellBox N) t rho +
        (-2 * (∑ i ∈ cellBox N, truncPotential t (2 * N) rho i * x i) -
          logQuadratic N x) := by rw [hvar]
    _ = _ := by
      have hE' : -logQuadratic N x =
          -(Real.log 2) * (∑ i ∈ cellBox N, x i ^ 2) + totalIntervalEnergy N x := by
        simpa only [cellBox_eq_supportBox] using hE
      dsimp only [x] at hE' hcenter
      linear_combination hE' - Real.log 2 * hcenter

/-- The perturbation from a real reference profile to an actual Maya
configuration. -/
noncomputable def mayaPerturbation (μ : YoungDiagram) (rho : ℤ → ℝ) : ℤ → ℝ :=
  fun i => (eta μ i : ℝ) - rho i

/-- Actual Young-diagram hook energy, expanded around any reference profile
supported in the canonical cardinality box. -/
theorem tableauInformation_eq_reference_add_intervalEnergy (μ : YoungDiagram)
    (rho : ℤ → ℝ) (hrho : ∀ i, i ∉ cellBox μ.card → rho i = vacuumProfile i)
    (hcharge : ∑ i ∈ cellBox μ.card, mayaPerturbation μ rho i = 0) :
    tableauInformation μ = profileEnergy (cellBox μ.card) (Real.sqrt (μ.card : ℝ)) rho +
      factorialLinearDefect μ.card -
      2 * (∑ i ∈ cellBox μ.card,
        truncPotential (Real.sqrt (μ.card : ℝ)) (2 * μ.card) rho i *
          mayaPerturbation μ rho i) +
      totalIntervalEnergy μ.card (mayaPerturbation μ rho) -
      Real.log 2 * binaryReferenceDiagonal μ.card rho -
      Real.log 2 * binaryReferenceLinear μ.card rho (mayaPerturbation μ rho) := by
  have heta_binary : ∀ i, (eta μ i : ℝ) = 0 ∨ (eta μ i : ℝ) = 1 := by
    intro i
    rcases eta_eq_zero_or_one μ i with hi | hi <;> simp [hi]
  have heta : ∀ i, i ∉ cellBox μ.card →
      (eta μ i : ℝ) = vacuumProfile i := by
    intro i hi
    exact eta_cast_eq_vacuumProfile_of_notMem_cellBox hi
  have h := profileEnergy_eq_reference_add_intervalEnergy μ.card (Real.sqrt (μ.card : ℝ))
    rho (fun i => (eta μ i : ℝ)) heta_binary hrho heta (by
      simpa only [mayaPerturbation] using hcharge)
  rw [tableauInformation_eq_rescaledMayaEnergy_add_defect]
  change rescaledMayaEnergy μ + factorialLinearDefect μ.card = _
  rw [rescaledMayaEnergy]
  have hm : mayaPerturbation μ rho = (fun i => (eta μ i : ℝ) - rho i) := rfl
  rw [hm]
  linear_combination h

end LargestTypicalDegrees
