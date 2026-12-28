/-
Mean transfer across a good event by Cauchy--Schwarz on its complement.
This is the analytic step used to identify the mean of a clipped functional
with that of an unbounded functional when their second moments are controlled.
-/
import Mathlib

open scoped BigOperators Topology ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees.Concentration

/-- If two square-integrable functions differ by at most `δ` on a measurable
good event, their means differ by at most `δ` plus the product of the global
`L²` norm of their difference and the square root of the bad-event mass. -/
theorem abs_integral_sub_le_of_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (good : Set Ω) (hgood : MeasurableSet good) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood_bound : ∀ ω ∈ good, |F ω - G ω| ≤ δ) :
    |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤
      δ + (∫ ω, |F ω - G ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (μ.real goodᶜ) ^ (1 / 2 : ℝ) := by
  let H : Ω → ℝ := fun ω => F ω - G ω
  have hFint : Integrable F μ := hF.integrable (by norm_num)
  have hGint : Integrable G μ := hG.integrable (by norm_num)
  have hH : MemLp H 2 μ := by
    change MemLp (F - G) 2 μ
    exact hF.sub hG
  have hHint : Integrable H μ := hH.integrable (by norm_num)
  have hgood_part : |∫ ω in good, H ω ∂μ| ≤ δ := by
    calc
      |∫ ω in good, H ω ∂μ| ≤ ∫ ω in good, |H ω| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ω in good, δ ∂μ := by
        apply integral_mono_ae hHint.norm.integrableOn (integrable_const δ)
        filter_upwards [ae_restrict_mem hgood] with ω hω
        exact hgood_bound ω hω
      _ = μ.real good * δ := by simp
      _ ≤ δ := by
        have hp : μ.real good ≤ 1 := measureReal_le_one
        nlinarith
  have hH' : MemLp H (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hH
  have hind : MemLp (goodᶜ.indicator fun _ω => (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) μ :=
    memLp_indicator_const _ hgood.compl _ (Or.inr (measure_ne_top _ _))
  have hholder := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := H) (g := goodᶜ.indicator fun _ω => (1 : ℝ))
    Real.HolderConjugate.two_two hH' hind
  have hbad_part : |∫ ω in goodᶜ, H ω ∂μ| ≤
      (∫ ω, |H ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real goodᶜ) ^ (1 / 2 : ℝ) := by
    calc
      |∫ ω in goodᶜ, H ω ∂μ| ≤ ∫ ω in goodᶜ, |H ω| ∂μ :=
        abs_integral_le_integral_abs
      _ = ∫ ω, ‖H ω‖ * ‖goodᶜ.indicator (fun _ω => (1 : ℝ)) ω‖ ∂μ := by
        rw [← integral_indicator hgood.compl]
        apply integral_congr_ae
        filter_upwards with ω
        by_cases hω : ω ∈ goodᶜ <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω, Real.norm_eq_abs]
      _ ≤ (∫ ω, ‖H ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫ ω, ‖goodᶜ.indicator (fun _ω => (1 : ℝ)) ω‖ ^ (2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) := hholder
      _ = (∫ ω, |H ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (μ.real goodᶜ) ^ (1 / 2 : ℝ) := by
        congr 2
        · apply integral_congr_ae
          filter_upwards with ω
          rw [Real.rpow_two, Real.norm_eq_abs]
        · have hfun : (fun ω => ‖goodᶜ.indicator (fun _ω => (1 : ℝ)) ω‖ ^ (2 : ℝ)) =
              goodᶜ.indicator (fun _ω => (1 : ℝ)) := by
            ext ω
            by_cases hω : ω ∈ goodᶜ <;> simp [hω]
          rw [hfun, integral_indicator hgood.compl]
          simp
  rw [← integral_sub hFint hGint]
  change |∫ ω, H ω ∂μ| ≤ _
  rw [← integral_add_compl hgood hHint]
  exact (abs_add_le _ _).trans (add_le_add hgood_part hbad_part)

/-- The same estimate with an explicit majorant for the `L²` norm. -/
theorem abs_integral_sub_le_of_memLp_two_of_norm_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (good : Set Ω) (hgood : MeasurableSet good) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hgood_bound : ∀ ω ∈ good, |F ω - G ω| ≤ δ)
    (hB : (∫ ω, |F ω - G ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ B) :
    |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤ δ + B * (μ.real goodᶜ) ^ (1 / 2 : ℝ) := by
  exact (abs_integral_sub_le_of_memLp_two F G hF hG good hgood hδ hgood_bound).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB
      (Real.rpow_nonneg (measureReal_nonneg : 0 ≤ μ.real goodᶜ) (1 / 2 : ℝ))))

end LargestTypicalDegrees.Concentration
