import GlobalHookLimit
import GlobalMaximum

/-!
# Paper near-maximizer adapter and full crystallization

The logarithmic near-maximizer condition is converted to information excess and
RSK side-length inputs.  Global hook counts are evaluated at a strictly larger
radius when necessary; the limit itself is radius-independent.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Set Function MeasureTheory ProbabilityTheory TopologicalSpace

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Convert `log(M_n / f^mu) = o(sqrt n)` into the analytic near-maximizer
inputs used by crystallization. -/
theorem nearMaximizer_analytic_inputs
    (μ : ∀ n : ℕ, YoungDiagramOf n)
    (hlog : (fun n => Real.log (maxStandardTableauDegree n : ℝ) -
      Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) =o[atTop] arcsineScale) :
    (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale ∧
    (∀ᶠ n in atTop, tableauInformation (μ n).1 ≤
      (2 * |maximalDegreeConstant| + 1) * arcsineScale n) ∧
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n := by
  let Cinfo := 2 * |maximalDegreeConstant| + 1
  have hCinfo : 0 < Cinfo := by dsimp [Cinfo]; positivity
  have hA := maximal_degree_asymptotic_global.trans_isLittleO isLittleO_paperMaxDegreeError_sqrt
  have hnear : (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale := by
    have H := (hlog.sub hA).const_mul_left 2
    have heq : ∀ n, 2 * ((Real.log (maxStandardTableauDegree n : ℝ) -
          Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) -
        (Real.log (maxStandardTableauDegree n : ℝ) -
          (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
            maximalDegreeConstant * Real.sqrt (n : ℝ))) =
        tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n := by
      intro n
      have hInfo : tableauInformation (μ n).1 = Real.log (n.factorial : ℝ) -
          2 * Real.log (StandardYoungTableau.count (μ n).1 : ℝ) := by
        change Real.log ((μ n).1.card.factorial : ℝ) -
          2 * Real.log (StandardYoungTableau.count (μ n).1 : ℝ) = _
        rw [(μ n).2]
      unfold arcsineScale
      rw [hInfo]
      ring
    exact H.congr heq (fun n => by simp [arcsineScale])
  have hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n := by
    have hb := hnear.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hb, eventually_ge_atTop 1] with n hb hn
    have ht0 : 0 ≤ arcsineScale n := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0] at hb
    have habs : |tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n| ≤
        arcsineScale n := by simpa using hb
    have hle : tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n ≤
        arcsineScale n := (le_abs_self _).trans habs
    have hd : maximalDegreeConstant ≤ |maximalDegreeConstant| := le_abs_self _
    change tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n
    dsimp [Cinfo]
    nlinarith
  obtain ⟨C0, hC0, hside⟩ := SideLength.sideLength_unconditional hCinfo
  refine ⟨hnear, hinfo, C0, hC0, ?_⟩
  filter_upwards [hinfo, eventually_ge_atTop 1] with n hi hn
  exact hside n (by omega) (μ n) hi

/-- **Full weak Sturmian crystallization and all global hook-count limits for
an actual paper near-maximizer.** -/
theorem exists_nearMaximizer_full_crystallization
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C : ℝ} [Fact (0 < C)] (hC : 2 ≤ C)
    (hlog : (fun n => Real.log (maxStandardTableauDegree n : ℝ) -
      Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) =o[atTop] arcsineScale) :
    ∃ ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration),
      (Tendsto (fun n => centralEmpiricalLaw C (eta (μ n).1)
          (centralRadius C n) (arcsineScale n) (centralRadius_pos C n)) atTop (𝓝 ν) ∧
        (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
        ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
          (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x =
            sturmBinaryLaw (arcsineDensity x)) ∧
      ∀ k : ℕ, Tendsto (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n)
        atTop (𝓝 (globalHookLimit k)) := by
  obtain ⟨hnear, hinfo, C0, hC0, hside⟩ := nearMaximizer_analytic_inputs μ hlog
  have hCinfo : 0 < 2 * |maximalDegreeConstant| + 1 := by positivity
  by_cases hC2 : C = 2
  · subst C
    obtain ⟨ν, hν, hk0⟩ := exists_nearMaximizer_centralCrystallization μ (le_refl 2)
      hCinfo hnear hinfo ⟨C0, hC0, hside⟩
    letI : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
    have hk : ∀ k : ℕ, Tendsto (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n)
        atTop (𝓝 (globalHookLimit k)) := by
      intro k
      exact tendsto_globalHookCount_of_nearMaximizer μ (C := 3) (by norm_num)
        hCinfo hnear hinfo ⟨C0, hC0, hside⟩ k
    exact ⟨ν, hν, hk⟩
  · have hCgt : 2 < C := lt_of_le_of_ne hC (Ne.symm hC2)
    obtain ⟨ν, hν, hk0⟩ := exists_nearMaximizer_centralCrystallization μ hCgt.le
      hCinfo hnear hinfo ⟨C0, hC0, hside⟩
    have hk : ∀ k : ℕ, Tendsto (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n)
        atTop (𝓝 (globalHookLimit k)) := by
      intro k
      exact tendsto_globalHookCount_of_nearMaximizer μ hCgt hCinfo hnear hinfo
        ⟨C0, hC0, hside⟩ k
    exact ⟨ν, hν, hk⟩

/-- At lag one the global hook-density integral is exactly `4 / pi`. -/
theorem globalHookLimit_one : globalHookLimit 1 = 4 / Real.pi := by
  unfold globalHookLimit
  rw [show (fun x => sturmHookDensity (arcsineDensity x) 1) =
      (fun x => LocalHooks.removableCornerDensity (arcsineDensity x)) by
    funext x
    exact sturmHookDensity_one (arcsineDensity_nonneg x) (arcsineDensity_le_one x)]
  calc
    _ = ∫ x in (-2 : ℝ)..2, LocalHooks.removableCornerDensity
        (ExactEvaluations.arcsineDensity x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (-2 : ℝ) 2 := by
        simpa [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] using hx
      change LocalHooks.removableCornerDensity (arcsineDensity x) =
        LocalHooks.removableCornerDensity (ExactEvaluations.arcsineDensity x)
      rw [exact_arcsineDensity_eq_arcsineDensity_on_Icc hx']
    _ = 4 / Real.pi := LocalHooks.integral_removableCornerDensity_arcsine

/-- Every near-maximizer has the paper's removable-corner density. -/
theorem tendsto_removableCorners_of_nearMaximizer
    (μ : ∀ n : ℕ, YoungDiagramOf n)
    (hlog : (fun n => Real.log (maxStandardTableauDegree n : ℝ) -
      Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) =o[atTop] arcsineScale) :
    Tendsto (fun n => (hookCount (μ n).1 1 : ℝ) / arcsineScale n)
      atTop (𝓝 (4 / Real.pi)) := by
  obtain ⟨hnear, hinfo, C0, hC0, hside⟩ := nearMaximizer_analytic_inputs μ hlog
  letI : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  have H := tendsto_globalHookCount_of_nearMaximizer μ (C := 3) (by norm_num)
    (by positivity : 0 < 2 * |maximalDegreeConstant| + 1) hnear hinfo
    ⟨C0, hC0, hside⟩ 1
  rw [globalHookLimit_one] at H
  exact H

end LargestTypicalDegrees
