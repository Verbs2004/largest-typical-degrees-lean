import LargestTypicalDegreesIntegration
import BesselDevelopment
import CharacterTableDevelopment
import HookLengthDevelopment
import LocalHookCounts
import RandomizedRoundingDevelopment
import PoissonizedDevelopment
import CharacterReality
import CompleteFDRepTable
import SymmetricRealCharacterTable
import SymmetricPartitionCharacterTable
import SymmetricKroneckerAssembly
import BesselBilinear
import BesselProjectionIdempotence
import GeneralLocalHookCounts
import GeneralArcsineHookDensity
import ArcsineRoundedLaw
import ArcsineProfileLaw
import ArcsinePairMoments
import IntervalResidualEnergy
import LogCosineWeightL1
import PartitionKronecker
import TypicalKroneckerError
import KroneckerTotalVariation
import MaximalKroneckerAsymptotics
import KroneckerAsymptotics
import HookEnergyExact
import HookEnergyExpansion
import UniformFirstVariation
import ContinuumDevelopment
import CircleMoments
import MomentComparison
import ArcsineReferenceEnergy
import ReferenceEnergyFinal
import PoissonMeanDevelopment
import MaximalDegreeDevelopment
import BesselFarTail
import BesselFourier

/-!
# Source-level Phase 3 integration

This umbrella checks the accepted Phase 1 and Phase 2 developments in one
Lean environment.  It also contains cross-component bridges proved after the
individual components were accepted.  It does not by itself assert any of the
paper's three asymptotic main theorems.
-/

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The independently developed angle averages are definitionally identical. -/
theorem randomizedRounding_angleAverage_eq (F : ℝ → ℝ) :
    RandomizedRounding.angleAverage F = angleAverage F := rfl

/-- The first-variation conditional rounded potential is exactly expectation
against the accepted adjacent-integer rounding law. -/
theorem roundedLogDistance_eq_expect_roundLaw (i : ℤ) (x : ℝ) :
    roundedLogDistance i x = RandomizedRounding.expect
      (RandomizedRounding.roundLaw x)
      (fun z => Real.log |(i : ℝ) - (z : ℝ)|) := by
  rw [RandomizedRounding.expect_roundLaw]
  rfl

/-- Twice the subtype-indexed logarithmic hook sum is the standard-tableau
information plus `log n!`.  This joins the actual hook-length formula to the
Maya energy API. -/
theorem two_sum_log_hookLength_eq_tableauInformation_add_log_factorial
    (μ : YoungDiagram) :
    2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) =
      tableauInformation μ + Real.log (Nat.factorial μ.card : ℝ) := by
  have hsum :
      (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)) =
        ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) := by
    simpa only using Finset.sum_coe_sort μ.cells
      (fun rc : ℕ × ℕ => Real.log (hookLength μ rc.1 rc.2 : ℝ))
  rw [hsum, tableauInformation_eq_two_log_hookProduct]
  ring

/-- The finite Maya/profile energy is the linear vacuum term plus the actual
standard-tableau information and `log n!`. -/
theorem profileEnergy_eta_eq_linear_add_tableauInformation
    (μ : YoungDiagram) (t : ℝ) :
    profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ)) =
      t ^ 2 - 2 * Real.log t *
          (∑ i ∈ cellBox μ.card, ((i : ℝ) + 1 / 2) *
            ((eta μ i : ℝ) - vacuumProfile i)) +
        tableauInformation μ + Real.log (Nat.factorial μ.card : ℝ) := by
  rw [profileEnergy_eta_eq_linear_add_hookSum,
    two_sum_log_hookLength_eq_tableauInformation_add_log_factorial]
  ring

/-- The removable-corner probability at the shared vacuum-extended arcsine
profile, using the exact adjacent-pair formula for the canonical Sturmian law. -/
theorem sturmLaw_real_adjacentHookEvent_arcsine (x : ℝ) :
    (sturmLaw (arcsineDensity x)).real adjacentHookEvent =
      LocalHooks.removableCornerDensity (arcsineDensity x) := by
  exact sturmLaw_real_adjacentHookEvent (arcsineDensity_nonneg x)
    (arcsineDensity_le_one x)

/-- The shared-profile version of the Phase 2 removable-corner integral.  The
raw arccos profile and its vacuum extension agree throughout `[-2,2]`. -/
theorem integral_sturmLaw_real_adjacentHookEvent_arcsine :
    (∫ x in (-2 : ℝ)..2,
      (sturmLaw (arcsineDensity x)).real adjacentHookEvent) = 4 / Real.pi := by
  calc
    (∫ x in (-2 : ℝ)..2,
        (sturmLaw (arcsineDensity x)).real adjacentHookEvent) =
        ∫ x in (-2 : ℝ)..2,
          LocalHooks.removableCornerDensity (arcsineDensity x) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact sturmLaw_real_adjacentHookEvent_arcsine x
    _ = ∫ x in (-2 : ℝ)..2, LocalHooks.removableCornerDensity
          (ExactEvaluations.arcsineDensity x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (-2 : ℝ) 2 := by
        simpa [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] using hx
      dsimp only
      rw [← exact_arcsineDensity_eq_arcsineDensity_on_Icc hx']
    _ = 4 / Real.pi := LocalHooks.integral_removableCornerDensity_arcsine

section CoupledEntropy

open MeasureTheory Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Summable coupled exceptional probabilities give the explicit entropy
window eventually, almost surely. -/
theorem ae_eventually_coupled_entropyWindow_of_summable
    (f : ℕ → Ω → ℝ) (H : ℝ)
    (hbad : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |f n ω - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |f n ω - H * Real.sqrt (n : ℝ)| ≤
        Poissonized.plancherelEntropyWindow n := by
  have htop := Concentration.tsum_measure_ne_top_of_summable_real hbad
  filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
  simpa only [Set.mem_ofPred_eq, not_lt] using hω

/-- The same summable-tail input gives an almost-sure `O(E)` information error
at the paper's scale `E(n) = n^(1/4) log(n+2)^3`. -/
theorem ae_isBigO_coupled_entropyError_of_summable
    (f : ℕ → Ω → ℝ) (H : ℝ)
    (hbad : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |f n ω - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, (fun n => f n ω - H * Real.sqrt (n : ℝ)) =O[atTop]
      paperEntropyError := by
  filter_upwards [ae_eventually_coupled_entropyWindow_of_summable f H hbad] with ω hω
  apply IsBigO.of_bound 3
  filter_upwards [hω] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hn1
  have hp : 0 ≤ paperEntropyError n := by
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hlog 3)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    |f n ω - H * Real.sqrt (n : ℝ)| ≤
        Poissonized.plancherelEntropyWindow n := hn
    _ = 3 * paperEntropyError n := by
      unfold Poissonized.plancherelEntropyWindow paperEntropyError
      ring

/-- Borel--Cantelli and the exact entropy-window estimate give a normalized
limit directly on any coupled probability space.  Unlike the finite-type
interface, this version needs no rank-wise marginal construction. -/
theorem ae_tendsto_div_sqrt_of_summable_coupled_entropy_tail
    (f : ℕ → Ω → ℝ) (H : ℝ)
    (hbad : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |f n ω - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω / Real.sqrt (n : ℝ)) atTop (𝓝 H) := by
  have hev := ae_eventually_coupled_entropyWindow_of_summable f H hbad
  filter_upwards [hev] with ω hω
  have habs : Tendsto
      (fun n => |f n ω / Real.sqrt (n : ℝ) - H|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _
      Poissonized.tendsto_plancherelEntropyWindow_div_sqrt
    filter_upwards [hω, eventually_gt_atTop 0] with n hbound hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have heq : f n ω / Real.sqrt (n : ℝ) - H =
        (f n ω - H * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hbound (Real.sqrt_pos.mpr hnR).le
  have hzero := (tendsto_zero_iff_abs_tendsto_zero
    (fun n => f n ω / Real.sqrt (n : ℝ) - H)).mpr habs
  simpa using hzero.add_const H

end CoupledEntropy

section TypicalKroneckerEntropyAssembly

open MeasureTheory Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Triple]
variable [∀ n, MeasurableSingletonClass (T n).Triple]

local instance instFintypeIndexPhase3 (n : ℕ) :
    Fintype (T n).Index := (T n).fintypeIndex

/-- **Typical Kronecker asymptotic from the three coupled entropy tails.**
The only analytic inputs are summability of the exceptional probabilities for
the three information coordinates.  The normalized-ratio second-moment and
Borel--Cantelli argument is discharged by the accepted character-table
development. -/
theorem ae_tendsto_log_coeff_of_summable_coupled_entropy_tails
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ}
    (hbad₁ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).1 - H * Real.sqrt (n : ℝ)|})
    (hbad₂ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).2.1 - H * Real.sqrt (n : ℝ)|})
    (hbad₃ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).2.2 - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => (Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (-(3 * H / 2))) := by
  apply ae_tendsto_log_coeff_sub_half_log_factorial_div_sqrt T X hX
  · exact ae_tendsto_div_sqrt_of_summable_coupled_entropy_tail
      (μ := μ) (fun n ω => (T n).information (X n ω).1) H hbad₁
  · exact ae_tendsto_div_sqrt_of_summable_coupled_entropy_tail
      (μ := μ) (fun n ω => (T n).information (X n ω).2.1) H hbad₂
  · exact ae_tendsto_div_sqrt_of_summable_coupled_entropy_tail
      (μ := μ) (fun n ω => (T n).information (X n ω).2.2) H hbad₃

/-- **Full typical-Kronecker package from summable coupled entropy tails.**
This composes the coupled Borel--Cantelli/error bridge with the accepted
Section 6 capstone.  No independence across ranks is assumed. -/
theorem typical_kronecker_asymptotic_of_summable_coupled_entropy_tails
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ}
    (hbad₁ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).1 - H * Real.sqrt (n : ℝ)|})
    (hbad₂ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).2.1 - H * Real.sqrt (n : ℝ)|})
    (hbad₃ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(T n).information (X n ω).2.2 - H * Real.sqrt (n : ℝ)|}) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (T n).kroneckerTV) =O[atTop] (fun n => (n : ℝ)⁻¹)) := by
  exact typical_kronecker_asymptotic_of_inputs T X hX
    (ae_isBigO_coupled_entropyError_of_summable
      (fun n ω => (T n).information (X n ω).1) H hbad₁)
    (ae_isBigO_coupled_entropyError_of_summable
      (fun n ω => (T n).information (X n ω).2.1) H hbad₂)
    (ae_isBigO_coupled_entropyError_of_summable
      (fun n ω => (T n).information (X n ω).2.2) H hbad₃)

end TypicalKroneckerEntropyAssembly

end LargestTypicalDegrees
