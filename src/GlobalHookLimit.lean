import GlobalCentralCrystallization
import RemovableCornerIntegral

/-!
# Global fixed-lag hook-count limits

Exterior hooks and normalization are assembled here.  The density integral
truncates to `[-2,2]` independently of the central radius `C ≥ 2`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Set Function MeasureTheory ProbabilityTheory TopologicalSpace

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The paper's full fixed-lag hook-density integral. -/
noncomputable def globalHookLimit (k : ℕ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, sturmHookDensity (arcsineDensity x) k

/-- The central limit, after removing its normalization, is exactly the full
integral on `[-2,2]`. -/
theorem two_mul_centralHookLimit (C : ℝ) [Fact (0 < C)] (hC : 2 ≤ C) (k : ℕ) :
    2 * C * centralHookLimit C k = globalHookLimit k := by
  have hCpos : 0 < C := by linarith
  let f : ℝ → ℝ := fun x => sturmHookDensity (arcsineDensity x) k
  have hfi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b
    exact (continuous_arcsine_sturmHookDensity k).intervalIntegrable a b
  have hleft : (∫ x in (-C)..(-2 : ℝ), f x) = 0 := by
    calc
      _ = ∫ x in (-C)..(-2 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc (-C) (-2 : ℝ) := by
          simpa [Set.uIcc_of_le (by linarith : -C ≤ (-2 : ℝ))] using hx
        have hle : x ≤ -2 := hx'.2
        simp [f, sturmHookDensity, integerDist, arcsineDensity_of_le_neg_two hle]
      _ = 0 := by simp
  have hright : (∫ x in (2 : ℝ)..C, f x) = 0 := by
    calc
      _ = ∫ x in (2 : ℝ)..C, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc (2 : ℝ) C := by
          simpa [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ C)] using hx
        have hge : 2 ≤ x := hx'.1
        simp [f, sturmHookDensity, integerDist, arcsineDensity_of_two_le hge]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfi (-C) (-2)) (hfi (-2) 2)
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals
    (hfi (-2) 2) (hfi 2 C)
  have hfull : (∫ x in (-C)..C, f x) = ∫ x in (-2 : ℝ)..2, f x := by
    calc
      _ = (∫ x in (-C)..(-2 : ℝ), f x) + ∫ x in (-2 : ℝ)..C, f x :=
        (intervalIntegral.integral_add_adjacent_intervals (hfi (-C) (-2)) (hfi (-2) C)).symm
      _ = (∫ x in (-C)..(-2 : ℝ), f x) + (∫ x in (-2 : ℝ)..2, f x) +
          ∫ x in (2 : ℝ)..C, f x := by rw [← hsplit']; ring
      _ = _ := by rw [hleft, hright]; simp
  rw [centralHookLimit_eq_normalized_setIntegral]
  change 2 * C * ((2 * C : ℝ)⁻¹ * ∫ x in Set.Icc (-C) C, f x) = _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -C ≤ C)]
  change 2 * C * ((2 * C : ℝ)⁻¹ * ∫ x in (-C)..C, f x) = _
  rw [hfull]
  unfold globalHookLimit
  field_simp [ne_of_gt hCpos]
  ring

/-- **Global fixed-lag hook-count limit for a near-maximizer.** -/
theorem tendsto_globalHookCount_of_nearMaximizer
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C Cinfo : ℝ} [Fact (0 < C)]
    (hC : 2 < C) (hCinfo : 0 < Cinfo)
    (hnear : (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n)
    (k : ℕ) :
    Tendsto (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n)
      atTop (𝓝 (globalHookLimit k)) := by
  let hCpos : 0 < C := by linarith
  obtain ⟨C0, hC0, hside⟩ := hside
  obtain ⟨ν, hν, hk⟩ := exists_nearMaximizer_centralCrystallization μ hC.le hCinfo hnear hinfo
    ⟨C0, hC0, hside⟩
  let μs : ℕ → YoungDiagram := fun n => (μ (n + 1)).1
  let R : ℕ → ℕ := fun n => centralRadius C (n + 1)
  let B : ℕ → ℝ := fun n => actualGlobalHeight (μ (n + 1)).1 (globalSupportRadius C0 (n + 1))
  let d : ℕ → ℝ := fun n => 2 * (R n : ℝ)
  have hR : ∀ᶠ n in atTop, R n ≤ (μs n).card := eventually_centralRadius_le_card_shifted μ hCpos
  have hd : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [] with n
    exact mul_pos (by norm_num) (by exact_mod_cast centralRadius_pos C (n + 1))
  have hBorig := isLittleO_actualGlobalHeight_of_lowInformation μ C0 Cinfo hCinfo hinfo hside
  have hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0) :=
    (tendsto_inv_two_mul_centralRadius_mul_of_isLittleO hCpos _ hBorig).comp
      (tendsto_add_atTop_nat 1)
  have hdleft := (tendsto_add_atTop_nat 1).eventually
    (eventually_mayaCumulativeDiscrepancy_centralRadius_le μ C0 hC hCinfo hinfo hside)
  have hleft : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μs n) (-(R n : ℤ))| ≤ B n := by
    filter_upwards [hdleft] with n hn
    exact hn.1
  have hright : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μs n) (R n : ℤ)| ≤ B n := by
    filter_upwards [hdleft] with n hn
    exact hn.2
  have hBd : Tendsto (fun n => 2 * B n / d n) atTop (𝓝 0) := by
    have H : Tendsto (fun n => 2 * ((2 * (R n : ℝ))⁻¹ * B n)) atTop (𝓝 0) := by
      simpa using hB0.const_mul 2
    apply H.congr'
    filter_upwards [] with n
    dsimp [d]
    ring
  have hcentral := (tendsto_add_atTop_iff_nat 1).2 (hk k)
  have hglobal2R := tendsto_hookCount_div_of_central μs R B d k (centralHookLimit C k)
    hR hd hleft hright hBd hcentral
  have h2Rt : Tendsto (fun n => (2 * (centralRadius C n : ℝ)) / arcsineScale n)
      atTop (𝓝 (2 * C)) := by
    have H := (tendsto_centralRadius_div hCpos).const_mul 2
    simpa only [mul_div_assoc] using H
  have hglobal2Rshift : Tendsto
      (fun n => (hookCount (μ (n + 1)).1 k : ℝ) / (2 * (centralRadius C (n + 1) : ℝ)))
      atTop (𝓝 (centralHookLimit C k)) := by
    simpa only [μs, R, d] using hglobal2R
  have hglobal2R' := (Filter.tendsto_add_atTop_iff_nat
    (f := fun n => (hookCount (μ n).1 k : ℝ) / (2 * (centralRadius C n : ℝ))) 1).mp hglobal2Rshift
  have hprod := h2Rt.mul hglobal2R'
  have hEq : (fun n => ((2 * (centralRadius C n : ℝ)) / arcsineScale n) *
      ((hookCount (μ n).1 k : ℝ) / (2 * (centralRadius C n : ℝ)))) =ᶠ[atTop]
      (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht : 0 < arcsineScale n := by
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n by omega)
    have hR0 : 0 < (centralRadius C n : ℝ) := by exact_mod_cast centralRadius_pos C n
    field_simp [ne_of_gt ht, ne_of_gt hR0]
  have hlim := hprod.congr' hEq
  rw [two_mul_centralHookLimit C hC.le k] at hlim
  exact hlim

end LargestTypicalDegrees
