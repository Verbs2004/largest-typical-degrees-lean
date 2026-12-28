import MayaEnergy
import Concentration
import ArcsineProfile
import ReferenceIntegrals
import ReferenceSums
import StrongRayleigh
import BoundedConcentration
import IntervalCrossing
import DiscreteSineEntropy
import BesselTelescoping
import KroneckerDevelopment
import SturmianCharacterization
import ExactEvaluations
import RoundingDevelopment

/-!
# Integrated Phase 1 development

This module checks that the eight accepted component developments elaborate in
one environment.  It also exposes the two paper constants through the shared
core hook coefficient.  It does not assert any of the three main asymptotic
theorems, whose remaining mathematical inputs are documented in `README.md`.
-/

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The finite boxes used by the profile and core energy developments agree. -/
theorem cellBox_eq_supportBox (N : ℕ) : cellBox N = supportBox N := rfl

/-- The finite logarithmic pair kernels used by the profile and core agree. -/
theorem logDist_eq_logPair (i j : ℤ) : logDist i j = logPair i j := rfl

/-- The integer window sums in concentration and in the core agree. -/
theorem concentration_windowSum_eq_intervalSum :
    Concentration.windowSum = intervalSum := rfl

/-- The concentration Lipschitz estimate, restated entirely with the core
interval sums and hook coefficients. -/
theorem abs_coreClippedWindowEnergy_update_sub_le (C : ℝ)
    (lags : Finset ℕ) (starts : ℕ → Finset ℤ) (x : ℤ → ℝ) (i : ℤ) (v : ℝ)
    (hC : 0 ≤ C) (hv : |v - x i| ≤ 1) :
    |(∑ h ∈ lags, ∑ a ∈ starts h, hookCoeff h *
          (Concentration.clip C (intervalSum (Function.update x i v) a h)) ^ 2) -
        (∑ h ∈ lags, ∑ a ∈ starts h, hookCoeff h *
          (Concentration.clip C (intervalSum x a h)) ^ 2)| ≤
      (2 * C + 1) * ∑ h ∈ lags, hookCoeff h * h := by
  have h := Concentration.abs_clippedWindowEnergy_update_sub_le C hookCoeff
    lags starts x i v (fun h _ => hookCoeff_nonneg_all h) hC hv
  simpa only [Concentration.clippedWindowEnergy,
    concentration_windowSum_eq_intervalSum] using h

/-- The discrete-sine and exact second-difference developments use one coefficient. -/
theorem sineEnergyCoeff_eq_hookCoeff (h : ℕ) : sineEnergyCoeff h = hookCoeff h := rfl

/-- The exact-evaluation and exact second-difference coefficients agree. -/
theorem exact_arcsineHookCoeff_eq_hookCoeff (h : ℕ) :
    ExactEvaluations.arcsineHookCoeff h = hookCoeff h := rfl

/-- The periodic rounding quadratics in the core and exact evaluations agree. -/
theorem exact_periodicRoundingQ_eq_roundingQ (x : ℝ) :
    ExactEvaluations.periodicRoundingQ x = roundingQ x := rfl

/-- The raw arcsine formula used inside the exact profile integral agrees with
its vacuum extension throughout the interval of integration. -/
theorem exact_arcsineDensity_eq_arcsineDensity_on_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-2) 2) :
    ExactEvaluations.arcsineDensity x = arcsineDensity x := by
  rcases hx with ⟨hxlo, hxhi⟩
  by_cases hlo : x ≤ -2
  · have hxeq : x = -2 := le_antisymm hlo hxlo
    subst x
    rw [arcsineDensity_neg_two]
    unfold ExactEvaluations.arcsineDensity
    rw [show (-2 : ℝ) / 2 = -1 by norm_num]
    rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.arccos_neg, Real.arccos_one]
    field_simp [Real.pi_ne_zero]
    ring
  by_cases hhi : 2 ≤ x
  · have hxeq : x = 2 := le_antisymm hxhi hhi
    subst x
    rw [arcsineDensity_two]
    norm_num [ExactEvaluations.arcsineDensity, Real.arccos_one, Real.pi_ne_zero]
  unfold ExactEvaluations.arcsineDensity arcsineDensity
  simp [hlo, hhi]

/-- The symmetric profile quadratic and the core logarithmic quadratic are
literally the same finite sum on the shared box. -/
theorem fullLogQuadratic_cellBox_eq_logQuadratic (N : ℕ) (x : ℤ → ℝ) :
    fullLogQuadratic (cellBox N) x = logQuadratic N x := rfl

/-- The integer and real-valued vacuum profiles agree after casting. -/
theorem vacuum_cast_eq_vacuumProfile (i : ℤ) :
    (vacuum i : ℝ) = vacuumProfile i := by
  unfold vacuum vacuumProfile
  split_ifs <;> norm_num

/-- The Maya/profile interaction energies agree on every finite profile. -/
theorem mayaLogEnergy_eq_two_lowerInteraction (N : ℕ) (v : ℤ → ℝ) :
    mayaLogEnergy N v = 2 * lowerInteraction (cellBox N)
      (fun i j => v i * (1 - v j) * logDist i j) := by
  unfold mayaLogEnergy lowerInteraction
  rw [← cellBox_eq_supportBox]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : j < i
  · simp only [hij, if_true]
    rw [logDist_eq_logPair]
    ring
  · simp [hij]

/-- The finite profile energy of a Maya configuration is its linear vacuum
term plus twice the exact logarithmic hook sum. -/
theorem profileEnergy_eta_eq_linear_add_hookSum (μ : YoungDiagram) (t : ℝ) :
    profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ)) =
      t ^ 2 - 2 * Real.log t *
          (∑ i ∈ cellBox μ.card, ((i : ℝ) + 1 / 2) *
            ((eta μ i : ℝ) - vacuumProfile i)) +
        2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2) := by
  rw [profileEnergy_eq_particleHole, ← mayaLogEnergy_eq_two_lowerInteraction,
    mayaLogEnergy_eta]

/-- The radius-`μ.card` profile box satisfies the vacuum hypothesis required
by the accepted first-variation theorem. -/
theorem eta_cast_eq_vacuumProfile_of_notMem_cellBox {μ : YoungDiagram} {i : ℤ}
    (hi : i ∉ cellBox μ.card) : (eta μ i : ℝ) = vacuumProfile i := by
  rw [← vacuum_cast_eq_vacuumProfile]
  exact congrArg (fun z : ℤ => (z : ℝ))
    (eta_eq_vacuum_of_notMem_siteBox_card (by rwa [cellBox_eq_supportBox] at hi))

/-- Exact first variation about an actual finite Maya configuration. -/
theorem profileEnergy_sub_eq_truncFirstVariation_maya (μ : YoungDiagram)
    (t : ℝ) (x : ℤ → ℝ) :
    profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ) + x i) -
        profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ)) =
      -2 * (∑ i ∈ cellBox μ.card,
          truncPotential t (2 * μ.card) (fun j => (eta μ j : ℝ)) i * x i) -
        logQuadratic μ.card x := by
  rw [← fullLogQuadratic_cellBox_eq_logQuadratic]
  exact profileEnergy_sub_eq_truncFirstVariation μ.card t
    (fun j => (eta μ j : ℝ)) x
    (fun j hj => eta_cast_eq_vacuumProfile_of_notMem_cellBox hj)

/-- Combined first-variation/second-difference identity.  For a finite-support,
zero-charge perturbation of any genuine Maya configuration, the logarithmic
quadratic defect is the diagonal term plus the infinite interval energy. -/
theorem profileEnergy_sub_eq_truncFirstVariation_intervalEnergy_maya
    (μ : YoungDiagram) (t : ℝ) (x : ℤ → ℝ)
    (hx : ∀ i, i ∉ supportBox μ.card → x i = 0)
    (hsum : ∑ i ∈ supportBox μ.card, x i = 0) :
    profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ) + x i) -
        profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ)) =
      -2 * (∑ i ∈ cellBox μ.card,
          truncPotential t (2 * μ.card) (fun j => (eta μ j : ℝ)) i * x i) -
        (Real.log 2) * (∑ i ∈ supportBox μ.card, x i ^ 2) +
          totalIntervalEnergy μ.card x := by
  rw [profileEnergy_sub_eq_truncFirstVariation_maya]
  have hE := neg_logQuadratic_eq_totalIntervalEnergy hx hsum
  calc
    _ = -2 * (∑ i ∈ cellBox μ.card,
          truncPotential t (2 * μ.card) (fun j => (eta μ j : ℝ)) i * x i) +
        (-logQuadratic μ.card x) := by ring
    _ = _ := by rw [hE]; ring

/-- Every term of the infinite bulk interval energy is nonnegative. -/
theorem totalIntervalEnergy_nonneg (N : ℕ) (x : ℤ → ℝ) :
    0 ≤ totalIntervalEnergy N x := by
  apply tsum_nonneg
  intro h
  unfold bulkEnergyTerm
  split_ifs with hh
  · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg N h x)
  · exact le_rfl

/-- The integrated energy-defect inequality: after the linear first variation
and diagonal term, the remaining infinite interval energy can be discarded. -/
theorem linear_firstVariation_le_profileEnergy_sub_maya
    (μ : YoungDiagram) (t : ℝ) (x : ℤ → ℝ)
    (hx : ∀ i, i ∉ supportBox μ.card → x i = 0)
    (hsum : ∑ i ∈ supportBox μ.card, x i = 0) :
    -2 * (∑ i ∈ cellBox μ.card,
          truncPotential t (2 * μ.card) (fun j => (eta μ j : ℝ)) i * x i) -
        (Real.log 2) * (∑ i ∈ supportBox μ.card, x i ^ 2) ≤
      profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ) + x i) -
        profileEnergy (cellBox μ.card) t (fun i => (eta μ i : ℝ)) := by
  rw [profileEnergy_sub_eq_truncFirstVariation_intervalEnergy_maya μ t x hx hsum]
  have hnonneg := totalIntervalEnergy_nonneg μ.card x
  linarith

/-- The Sturmian profile constant `A_h`, defined entirely through the shared
extended arcsine profile and the core rounding quadratic. -/
noncomputable def sturmianProfileA (h : ℕ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, roundingQ ((h : ℝ) * arcsineDensity x)

/-- On the integration interval, this shared definition agrees with the raw
arccos formula used by the exact-evaluation development. -/
theorem sturmianProfileA_eq_exact (h : ℕ) :
    sturmianProfileA h = ExactEvaluations.sturmianProfileIntegral h := by
  unfold sturmianProfileA ExactEvaluations.sturmianProfileIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] using hx
  dsimp only
  rw [← exact_periodicRoundingQ_eq_roundingQ,
    exact_arcsineDensity_eq_arcsineDensity_on_Icc hx']

/-- The shared profile constants are nonnegative. -/
theorem sturmianProfileA_nonneg (h : ℕ) : 0 ≤ sturmianProfileA h := by
  rw [sturmianProfileA_eq_exact, ExactEvaluations.sturmianProfileIntegral_eq_rounding]
  exact ExactEvaluations.sturmianRoundingIntegral_nonneg h

/-- The shared profile constants are at most one. -/
theorem sturmianProfileA_le_one (h : ℕ) : sturmianProfileA h ≤ 1 := by
  rw [sturmianProfileA_eq_exact, ExactEvaluations.sturmianProfileIntegral_eq_rounding]
  exact ExactEvaluations.sturmianRoundingIntegral_le_one h

/-- The shared profile constants inherit the zeta-tail evaluation. -/
theorem sturmianProfileA_eq_zeta {h : ℕ} (hh : 2 ≤ h) :
    sturmianProfileA h = 2 / 3 + 16 / Real.pi ^ 2 *
      ∑' j : ℕ, ExactEvaluations.arcsineZetaTerm h j := by
  rw [sturmianProfileA_eq_exact]
  exact ExactEvaluations.sturmianProfileIntegral_eq_zeta hh

/-- Reference energy in the paper's original notation: the Sturmian profile
integrals are weighted by the core hook coefficients. -/
noncomputable def maximalDegreeReferenceEnergy : ℝ :=
  8 / Real.pi ^ 2 * Real.log Real.pi +
    ∑' n : ℕ, hookCoeff (n + 2) * sturmianProfileA (n + 2)

/-- The maximal-degree exponential constant, using the shared definitions. -/
noncomputable def maximalDegreeConstant : ℝ := maximalDegreeReferenceEnergy / 2

/-- The profile-based reference energy is exactly the energy evaluated by the
independent rounding-integral development. -/
theorem maximalDegreeReferenceEnergy_eq_exact :
    maximalDegreeReferenceEnergy = ExactEvaluations.arcsineReferenceEnergy := by
  unfold maximalDegreeReferenceEnergy ExactEvaluations.arcsineReferenceEnergy
  congr 1
  unfold ExactEvaluations.dmaxEnergyIncrement
  apply tsum_congr
  intro n
  rw [sturmianProfileA_eq_exact, ExactEvaluations.sturmianProfileIntegral_eq_rounding]
  rfl

/-- The paper's cotangent-series formula for the reference energy, with the
sum over `h ≥ 2` represented by `h = n + 2`. -/
theorem maximalDegreeReferenceEnergy_eq_cotangentSeries :
    maximalDegreeReferenceEnergy = 8 / Real.pi ^ 2 * Real.log Real.pi +
      ∑' n : ℕ, hookCoeff (n + 2) *
        (8 * ((n + 2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 -
          4 * ((n + 2 : ℕ) : ℝ) / Real.pi *
            Real.cot (Real.pi / (2 * ((n + 2 : ℕ) : ℝ)))) := by
  unfold maximalDegreeReferenceEnergy
  congr 1
  apply tsum_congr
  intro n
  rw [sturmianProfileA_eq_exact,
    ExactEvaluations.sturmianProfileIntegral_eq (by omega : 1 ≤ n + 2)]

/-- The double-zeta evaluation transferred to the integrated constant. -/
theorem two_maximalDegreeConstant_eq_zeta :
    2 * maximalDegreeConstant = 8 / Real.pi ^ 2 * Real.log Real.pi +
      2 / 3 * Real.log 2 + 16 / Real.pi ^ 2 * ∑' j : ℕ, ExactEvaluations.dmaxOuterTerm j := by
  rw [maximalDegreeConstant, maximalDegreeReferenceEnergy_eq_exact]
  exact ExactEvaluations.two_arcsineDmax_eq_zeta

/-- The entropy constant from the discrete-sine evaluation. -/
noncomputable def plancherelEntropyConstant : ℝ := sineEntropyConstant

/-- Summability of the exact logarithmic entropy terms follows from their
identification with the already proved Abel terms. -/
theorem summable_entropyLogTerm : Summable entropyLogTerm := by
  apply summable_abelTerm.congr
  intro k
  exact abelTerm_eq_entropyLogTerm k

/-- The entropy constant in the paper's `k = 1,2,…` indexing. -/
theorem plancherelEntropyConstant_eq_paperSeries :
    plancherelEntropyConstant = 8 / Real.pi ^ 2 *
      (Real.log (2 * Real.pi) +
        ∑' k : ℕ, 2 * Real.log (k + 1) /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
  unfold plancherelEntropyConstant sineEntropyConstant
  rw [summable_entropyLogTerm.tsum_eq_zero_add]
  simp [entropyLogTerm]

/-- The exact discrete-sine entropy identity, expressed using the same hook
coefficient as the Maya and second-difference developments. -/
theorem sineB0_add_core_weighted_variance_eq_entropy :
    sineB0 + (∑' h, hookCoeff h * integratedSineVariance h) =
      plancherelEntropyConstant := by
  simpa only [sineEnergyCoeff_eq_hookCoeff, plancherelEntropyConstant] using
    sineB0_add_weighted_variance_eq_entropy

section KroneckerEntropyAssembly

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Triple]
variable [∀ n, MeasurableSingletonClass (T n).Triple]

local instance (n : ℕ) : Fintype (T n).Index := (T n).fintypeIndex

/-- **Typical-Kronecker reduction.**  For any sequence of real character tables
and any coupling of the product Plancherel laws, three rank-wise information
limits imply the centered logarithmic Kronecker limit.  This isolates the only
entropy input needed in addition to the accepted second-moment development. -/
theorem ae_tendsto_log_coeff_sub_half_log_factorial_div_sqrt
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ}
    (hI₁ : ∀ᵐ ω ∂μ, Tendsto
      (fun n => (T n).information (X n ω).1 / Real.sqrt (n : ℝ)) atTop (𝓝 H))
    (hI₂ : ∀ᵐ ω ∂μ, Tendsto
      (fun n => (T n).information (X n ω).2.1 / Real.sqrt (n : ℝ)) atTop (𝓝 H))
    (hI₃ : ∀ᵐ ω ∂μ, Tendsto
      (fun n => (T n).information (X n ω).2.2 / Real.sqrt (n : ℝ)) atTop (𝓝 H)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => (Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (-(3 * H / 2))) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hI₁, hI₂, hI₃, ae_eventually_coeff_pos T X hX,
    ae_tendsto_log_tripleRatio_zero T X hX] with ω hI1 hI2 hI3 hpos hR
  have hR0 : Tendsto
      (fun n => Real.log ((T n).tripleRatio (X n ω)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := hR.div_atTop hsqrt
  have hsum : Tendsto
      (fun n => (T n).information (X n ω).1 / Real.sqrt (n : ℝ) +
        (T n).information (X n ω).2.1 / Real.sqrt (n : ℝ) +
        (T n).information (X n ω).2.2 / Real.sqrt (n : ℝ))
      atTop (𝓝 (H + H + H)) := (hI1.add hI2).add hI3
  have hmain := (hsum.const_mul (-(1 / 2 : ℝ))).add hR0
  have hvalue : -(1 / 2 : ℝ) * (H + H + H) + 0 = -(3 * H / 2) := by ring
  rw [hvalue] at hmain
  apply hmain.congr'
  filter_upwards [hpos] with n hn
  rw [RealCharacterTable.log_coeff_eq_information (T n) (X n ω) hn]
  have hcard : Nat.card (Sym n) = n.factorial := by
    change Nat.card (Equiv.Perm (Fin n)) = n.factorial
    rw [Nat.card_perm, Nat.card_fin]
  rw [hcard]
  ring

end KroneckerEntropyAssembly

end LargestTypicalDegrees
