/-
End-to-end de-Poissonization and almost-sure entropy assembly.  A cubic
Poissonized tail estimate is the sole analytic input here: the diagonal mass
bound makes the conditional tails summable, and arbitrary-coupling
Borel--Cantelli gives the normalized entropy limit.
-/
import PoissonDiagonal
import EntropyAssembly

open scoped BigOperators Topology NNReal Nat ENNReal
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- **Almost-sure entropy from a cubic Poissonized tail bound.**  The laws
`μ n` live on one ambient space, `N` identifies their ranks, and `X n` supplies
an otherwise arbitrary coupling.  No independence across ranks is assumed. -/
theorem ae_tendsto_entropy_of_cubic_poissonized_tail
    {P : Type*} [MeasurableSpace P] (μ : ℕ → Measure P)
    [∀ n, IsProbabilityMeasure (μ n)] (N : P → ℕ)
    (hN : ∀ n, ∀ᵐ y ∂μ n, N y = n)
    (info : ℕ → P → ℝ) (H C : ℝ) (hC : 0 ≤ C)
    (bad : ℕ → Set P) (hbad : ∀ n, MeasurableSet (bad n))
    (hbad_def : ∀ n, bad n = {y | plancherelEntropyWindow n <
      |info n y - H * Real.sqrt (n : ℝ)|})
    (hbound : ∀ n : ℕ, (poissonMixture (n + 1 : ℝ≥0) μ).real (bad (n + 1)) ≤
      C / (((n + 2 : ℕ) : ℝ) ^ 3))
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → P) (hX : ∀ n, MeasurePreserving (X n) ν (μ n)) :
    ∀ᵐ ω ∂ν, Tendsto (fun n => info n (X n ω) / Real.sqrt (n : ℝ)) atTop (𝓝 H) := by
  have hsumShift := summable_conditional_of_cubic_poissonMixture_bound
    μ N hN bad hbad hC hbound
  have hsum : Summable fun n => (μ n).real (bad n) :=
    (summable_nat_add_iff 1).mp hsumShift
  have hcoupled : Summable fun n => ν.real (X n ⁻¹' bad n) := by
    apply hsum.congr
    intro n
    symm
    exact (hX n).measureReal_preimage (hbad n).nullMeasurableSet
  have htop := Concentration.tsum_measure_ne_top_of_summable_real hcoupled
  have hev : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop,
      |info n (X n ω) - H * Real.sqrt (n : ℝ)| ≤ plancherelEntropyWindow n := by
    filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
    simpa only [hbad_def, Set.mem_ofPred_eq, Set.mem_preimage, not_lt] using hω
  filter_upwards [hev] with ω hω
  have habs : Tendsto
      (fun n => |info n (X n ω) / Real.sqrt (n : ℝ) - H|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _
      tendsto_plancherelEntropyWindow_div_sqrt
    filter_upwards [hω, eventually_gt_atTop 0] with n hbound hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have heq : info n (X n ω) / Real.sqrt (n : ℝ) - H =
        (info n (X n ω) - H * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hbound (Real.sqrt_pos.mpr hnR).le
  have hzero := (tendsto_zero_iff_abs_tendsto_zero
    (fun n => info n (X n ω) / Real.sqrt (n : ℝ) - H)).mpr habs
  simpa using hzero.add_const H

end LargestTypicalDegrees.Poissonized
