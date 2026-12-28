import GlobalDiscrepancyLittleO
import GlobalNearMaximizerResidual
import CentralFullWeakLimit

/-!
# Full central crystallization for near-maximizers

The fixed-lag and boundary inputs are discharged by the global energy analysis.
The proof is carried out at ranks `n+1`, which makes the scale positive at
every index; all conclusions are shifted back at the end.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Set Function MeasureTheory ProbabilityTheory TopologicalSpace

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Shifted central samples eventually fit in every fixed-lag start box. -/
theorem eventually_centralSample_subset_startBox_shifted
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C : ℝ} (hC : 0 < C) (r : ℤ) (h : ℕ) :
    ∀ᶠ n in atTop, ∀ a ∈ centralSample (centralRadius C (n + 1)),
      a + r ∈ startBox (μ (n + 1)).1.card h := by
  let K : ℝ := C + |(r : ℝ)| + (h : ℝ) + 1
  have hscale : Tendsto (fun n => arcsineScale (n + 1)) atTop atTop :=
    tendsto_arcsineScale.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hscale.eventually (eventually_ge_atTop K),
    (tendsto_add_atTop_nat 1).eventually (eventually_centralRadius_eq hC),
    eventually_ge_atTop 1] with n ht hReq hn
  have hK : C + |(r : ℝ)| + (h : ℝ) + 1 ≤ arcsineScale (n + 1) := ht
  have ht0 : 0 < arcsineScale (n + 1) := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n + 1 by omega)
  have htC : 0 ≤ arcsineScale (n + 1) - C := by
    have hr0 : 0 ≤ |(r : ℝ)| + (h : ℝ) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left
    (show |(r : ℝ)| + (h : ℝ) + 1 ≤ arcsineScale (n + 1) - C by
      have hr0 : 0 ≤ |(r : ℝ)| + (h : ℝ) := by positivity
      nlinarith) ht0.le
  have htSq : (arcsineScale (n + 1)) ^ 2 = ((n + 1 : ℕ) : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hRle : (centralRadius C (n + 1) : ℝ) ≤ C * arcsineScale (n + 1) := by
    rw [hReq]
    exact Nat.floor_le (by positivity)
  have ht1 : 1 ≤ arcsineScale (n + 1) := by
    have hA0 : 0 ≤ |(r : ℝ)| + (h : ℝ) := by positivity
    nlinarith
  have hA := mul_le_mul_of_nonneg_right ht1
    (show 0 ≤ |(r : ℝ)| + (h : ℝ) + 1 by positivity)
  have hRn : (centralRadius C (n + 1) : ℝ) + |(r : ℝ)| + (h : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    nlinarith [hA, hmul, hRle, htSq]
  intro a ha
  have ha' := Finset.mem_Ico.mp ha
  have hRnZ : (centralWindowRadius C (n + 1) : ℤ) + |r| + (h : ℤ) + 1 ≤ (μ (n + 1)).1.card := by
    have hnCard : (((n + 1 : ℕ) : ℝ)) = ((μ (n + 1)).1.card : ℝ) := by
      exact_mod_cast (μ (n + 1)).2.symm
    rw [hReq, hnCard] at hRn
    exact_mod_cast hRn
  rw [hReq] at ha'
  have hrabs : -|r| ≤ r ∧ r ≤ |r| := ⟨neg_abs_le r, le_abs_self r⟩
  change a + r ∈ startBox (μ (n + 1)).1.card h
  simp only [startBox, Finset.mem_Icc]
  by_cases hh : h = 0
  · subst h
    simp at hRnZ ⊢
    omega
  · have hh1 : 1 ≤ h := by omega
    omega

/-- The positive central radius is eventually below the diagram cardinality. -/
theorem eventually_centralRadius_le_card_shifted
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, centralRadius C (n + 1) ≤ (μ (n + 1)).1.card := by
  have hscale : Tendsto (fun n => arcsineScale (n + 1)) atTop atTop :=
    tendsto_arcsineScale.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hscale.eventually (eventually_ge_atTop (max C 1)),
    (tendsto_add_atTop_nat 1).eventually (eventually_centralRadius_eq hC),
    eventually_ge_atTop 1] with n ht hReq hn
  have ht1 : (1 : ℝ) ≤ arcsineScale (n + 1) := le_trans (le_max_right _ _) ht
  have htC : C ≤ arcsineScale (n + 1) := le_trans (le_max_left _ _) ht
  have hRle : (centralRadius C (n + 1) : ℝ) ≤ C * arcsineScale (n + 1) := by
    rw [hReq]
    exact Nat.floor_le (by positivity)
  have htSq : (arcsineScale (n + 1)) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right htC (show 0 ≤ arcsineScale (n + 1) by positivity)
  have hRn : (centralRadius C (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    nlinarith
  rw [(μ (n + 1)).2]
  exact_mod_cast hRn

/-- **Full central weak Sturmian crystallization and central hook counts for a
near-maximizer.** -/
theorem exists_nearMaximizer_centralCrystallization
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C Cinfo : ℝ} [Fact (0 < C)]
    (hC : 2 ≤ C) (hCinfo : 0 < Cinfo)
    (hnear : (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    ∃ ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration),
      (Tendsto (fun n => centralEmpiricalLaw C (eta (μ n).1)
          (centralRadius C n) (arcsineScale n) (centralRadius_pos C n)) atTop (𝓝 ν) ∧
        (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
        ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
          (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x =
            sturmBinaryLaw (arcsineDensity x)) ∧
      ∀ k : ℕ, Tendsto
        (fun n => ((centralMayaHookStarts (μ n).1 (centralRadius C n) k).card : ℝ) /
          (2 * (centralRadius C n : ℝ))) atTop (𝓝 (centralHookLimit C k)) := by
  let hCpos : 0 < C := by linarith
  obtain ⟨C0, hC0, hside⟩ := hside
  let μs : ℕ → YoungDiagram := fun n => (μ (n + 1)).1
  let R : ℕ → ℕ := fun n => centralRadius C (n + 1)
  let t : ℕ → ℝ := fun n => arcsineScale (n + 1)
  let S : ℕ → ℕ := fun n => arcsineBoundary (t n)
  let B : ℕ → ℝ := fun n => actualGlobalHeight (μ (n + 1)).1 (globalSupportRadius C0 (n + 1))
  have hnear' := hnear.comp_tendsto (tendsto_add_atTop_nat 1)
  have hinfo' := (tendsto_add_atTop_nat 1).eventually hinfo
  have hside' := (tendsto_add_atTop_nat 1).eventually hside
  have hBorig := isLittleO_actualGlobalHeight_of_lowInformation μ C0 Cinfo hCinfo hinfo hside
  have hRtop : Tendsto R atTop atTop := (tendsto_centralRadius_atTop hCpos).comp (tendsto_add_atTop_nat 1)
  have ht : ∀ n, 0 < t n := by
    intro n
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n + 1 by omega)
  have ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0) :=
    tendsto_one_div_arcsineScale.comp (tendsto_add_atTop_nat 1)
  have hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C := by
    intro n a ha
    exact abs_div_le_centralRadius hC a ha
  have hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C) :=
    (tendsto_centralRadius_div hCpos).comp (tendsto_add_atTop_nat 1)
  have hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2) :=
    tendsto_arcsineBoundary_div.comp (tendsto_add_atTop_nat 1)
  have hsub : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ᶠ n in atTop,
      ∀ a ∈ centralSample (R n), a + r ∈ startBox (μs n).card h := by
    intro r h hh
    exact eventually_centralSample_subset_startBox_shifted μ hCpos r h
  have hRcard : ∀ᶠ n in atTop, S n ≤ (μs n).card := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (eventually_globalSupportAdmissible C0)] with n hs
    have ht0' : 0 < arcsineScale (n + 1) := by
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n + 1 by omega)
    rw [(μ (n + 1)).2]
    exact (arcsineBoundary_le_radius ht0').trans (hs.arcsine_le.trans hs.card_le)
  have hd := (tendsto_add_atTop_nat 1).eventually
    (eventually_mayaCumulativeDiscrepancy_boundary_le μ C0 Cinfo hCinfo hinfo hside)
  have hleft : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μs n) (-(S n : ℤ))| ≤ B n := by
    filter_upwards [hd] with n hn
    exact hn.1
  have hright : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μs n) (S n : ℤ)| ≤ B n := by
    filter_upwards [hd] with n hn
    exact hn.2
  have hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0) :=
    (tendsto_inv_two_mul_centralRadius_mul_of_isLittleO hCpos _ hBorig).comp
      (tendsto_add_atTop_nat 1)
  have hnorm : ∀ (h : ℕ), 0 < h → Tendsto
      (fun n => ((2 * (R n : ℝ))⁻¹) * residualWindowEnergy (μs n).card h
        (eta (μs n)) (smoothedArcsine (t n))) atTop (𝓝 0) := by
    intro h hh
    by_cases h1 : h = 1
    · subst h
      exact (tendsto_inv_two_mul_centralRadius_mul_of_isLittleO hCpos _
        (isLittleO_residualWindowEnergy_one_of_lowInformation μ C0 Cinfo hCinfo
          hinfo hside)).comp (tendsto_add_atTop_nat 1)
    · have hh2 : 2 ≤ h := by omega
      exact (tendsto_inv_two_mul_centralRadius_mul_of_isLittleO hCpos _
        (isLittleO_residualWindowEnergy_of_near_of_two_le μ C0 Cinfo hCinfo
          hnear hinfo hside hh2)).comp (tendsto_add_atTop_nat 1)
  have henergy : ∀ (r : ℤ) (h : ℕ), 0 < h → Tendsto
      (fun n => ((2 * (R n : ℝ))⁻¹) * centralResidualEnergy (R n) r h
        (eta (μs n)) (smoothedArcsine (t n))) atTop (𝓝 0) := by
    intro r h hh
    exact tendsto_centralResidualFraction_of_windowEnergy R (fun n => (μs n).card)
      r h (fun n => eta (μs n)) (fun n => smoothedArcsine (t n)) (hsub r h hh) (hnorm h hh)
  obtain ⟨ν, hν, hfst, hcond⟩ := exists_centralEmpiricalWeakLimit_of_residualEnergy_discrepancy
    μs R t (fun n => centralRadius_pos C (n + 1)) hRtop ht ht0 hsupport hRt S hSt henergy B
      hRcard hleft hright hB0
  refine ⟨ν, ?_, ?_⟩
  · constructor
    · exact (tendsto_add_atTop_iff_nat 1).mp hν
    · exact ⟨hfst, hcond⟩
  · intro k
    have hk := tendsto_centralMayaHookStarts_of_windowEnergy_discrepancy μs R t
      (fun n => centralRadius_pos C (n + 1)) hRtop ht ht0 hsupport hRt S hSt hsub hnorm B
        hRcard hleft hright hB0 k
    exact (tendsto_add_atTop_iff_nat 1).mp hk

end LargestTypicalDegrees
