import GlobalCutoffErrorBound

/-!
# Near-maximizer weighted and fixed-lag residual estimates

A direct information-excess assumption gives `o(sqrt n)` weighted residual.
For fixed lag at least two this yields the standard residual-window estimate.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Uniform residual upper bound in the low-information support regime. -/
theorem eventual_lowInformation_residual_bound (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ Cinfo * arcsineScale n →
      (μ.1.rowLen 0 : ℝ) < C0 * arcsineScale n →
      (μ.1.colLen 0 : ℝ) < C0 * arcsineScale n →
      arcsineResidualEnergy (arcsineScale n) (maximalDegreeCutoff (arcsineScale n)) μ.1 ≤
        tableauInformation μ.1 - 2 * maximalDegreeConstant * arcsineScale n +
          actualGlobalErrorConstant Cinfo * paperMaxDegreeError n := by
  filter_upwards [eventually_globalSupportAdmissible C0,
    eventual_actualCutoffErrorTerms_le C0 Cinfo, eventually_ge_atTop 4] with n hs he hn
  intro μ hinfo hrow hcol
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  have hn0 : 0 < n := by omega
  have hcard : 0 < μ.1.card := by rw [μ.2]; exact hn0
  have ht : 1 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
    simpa [t, arcsineScale] using H
  have ht' : 1 ≤ arcsineScale μ.1.card := by rwa [μ.2]
  have hrowN : μ.1.rowLen 0 ≤ N := side_le_globalSupportRadius_of_lt hrow
  have hcolN : μ.1.colLen 0 ≤ N := side_le_globalSupportRadius_of_lt hcol
  have hNc : N ≤ μ.1.card := by rw [μ.2]; exact hs.card_le
  have hJN' : maximalDegreeCutoff (arcsineScale μ.1.card) ≤ N := by
    rw [μ.2]
    exact hs.cutoff_le
  have hRad' : (arcsineRoundedLaw (arcsineScale μ.1.card)).radius ≤ N := by
    rw [μ.2]
    exact hs.arcsine_le
  have hinfo' : tableauInformation μ.1 ≤ Cinfo * arcsineScale μ.1.card := by rwa [μ.2]
  have hLt' : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.1.card := by
    rw [μ.2]
    exact hs.log_le_scale
  have H := actual_residual_le_information_excess_cutoff μ.1 hCinfo hcard ht' hs.one_le hJN'
    hrowN hcolN hRad' hNc hinfo' hLt'
  rw [μ.2] at H
  exact H.trans (add_le_add_right he _)

/-- **Near-maximizer weighted residual is little-o of the scale.** -/
theorem isLittleO_arcsineResidualEnergy_of_near
    (μ : ∀ n : ℕ, YoungDiagramOf n) (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo)
    (hnear : (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    (fun n => arcsineResidualEnergy (arcsineScale n)
      (maximalDegreeCutoff (arcsineScale n)) (μ n).1) =o[atTop] arcsineScale := by
  let C := actualGlobalErrorConstant Cinfo
  have hRupper : ∀ᶠ n in atTop,
      arcsineResidualEnergy (arcsineScale n) (maximalDegreeCutoff (arcsineScale n)) (μ n).1 ≤
        (tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n) +
          C * paperMaxDegreeError n := by
    filter_upwards [eventual_lowInformation_residual_bound C0 Cinfo hCinfo, hinfo, hside]
      with n hb hi hs
    exact hb (μ n) hi hs.1 hs.2
  have hR0 : ∀ n, 0 ≤ arcsineResidualEnergy (arcsineScale n)
      (maximalDegreeCutoff (arcsineScale n)) (μ n).1 := by
    intro n
    unfold arcsineResidualEnergy
    apply Finset.sum_nonneg
    intro h _
    exact mul_nonneg (hookCoeff_nonneg_all h)
      (tsum_nonneg fun a => roundingResidual_nonneg _ _)
  have hPaper : paperMaxDegreeError =o[atTop] arcsineScale := by
    change paperMaxDegreeError =o[atTop] (fun n => √(n : ℝ))
    exact isLittleO_paperMaxDegreeError_sqrt
  have hErr : (fun n => (tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) + C * paperMaxDegreeError n) =o[atTop]
      arcsineScale := hnear.add (hPaper.const_mul_left C)
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hErr.bound hε, hRupper] with n he hr
  have hE0 : 0 ≤ (tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n) +
      C * paperMaxDegreeError n := (hR0 n).trans hr
  rw [Real.norm_eq_abs, abs_of_nonneg (hR0 n)]
  calc
    _ ≤ |(tableauInformation (μ n).1 - 2 * maximalDegreeConstant * arcsineScale n) +
        C * paperMaxDegreeError n| := by
      rw [abs_of_nonneg hE0]
      exact hr
    _ ≤ ε * ‖arcsineScale n‖ := he

/-- Zero interval sum outside the standard start box. -/
theorem intervalSum_eq_zero_of_notMem_startBox {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i ∉ supportBox N, x i = 0) {a : ℤ} {h : ℕ}
    (ha : a ∉ startBox N h) : intervalSum x a h = 0 := by
  unfold intervalSum
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hiN : i ∈ supportBox N
  · exfalso
    apply ha
    simp only [startBox, mem_Icc] at ha ⊢
    simp only [supportBox, mem_Icc] at hiN
    simp only [mem_Ico] at hi
    omega
  · exact hx i hiN

/-- The cardinality-box residual-window energy is exactly the full integer
residual sum at the actual arcsine means. -/
theorem residualWindowEnergy_card_eq_tsum
    (μ : YoungDiagram) {t : ℝ} (ht : 0 < t)
    (hbox : (arcsineRoundedLaw t).radius ≤ μ.card) (h : ℕ) :
    residualWindowEnergy μ.card h (eta μ) (smoothedArcsine t) =
      ∑' a : ℤ, roundingResidual (integerWindowCount (eta μ) a h)
        (arcsineWindowMean t h a) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  have hx : ∀ i ∉ supportBox μ.card, x i = 0 := by
    intro i hi
    have hi' : i ∉ cellBox μ.card := by simpa only [cellBox_eq_supportBox] using hi
    change (eta μ i : ℝ) - smoothedArcsine t i = 0
    rw [eta_cast_eq_vacuumProfile_of_notMem_cellBox hi',
      smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hbox hi']
    ring
  unfold residualWindowEnergy
  simp_rw [← arcsineWindowMean_eq_referenceWindowMean]
  symm
  apply tsum_eq_sum (s := startBox μ.card h)
  intro a ha
  have hX : intervalSum x a h = 0 := intervalSum_eq_zero_of_notMem_startBox hx ha
  have hd := integerWindowCount_sub_arcsineWindowMean μ t a h
  have hm : arcsineWindowMean t h a = (integerWindowCount (eta μ) a h : ℝ) := by
    have hd' : ((integerWindowCount (eta μ) a h : ℝ) - arcsineWindowMean t h a) =
        intervalSum x a h := hd
    rw [hX] at hd'
    linarith
  rw [arcsineWindowMean_eq_referenceWindowMean, hm]
  simp [roundingResidual]

/-- The hook coefficient is strictly positive at every lag at least two. -/
theorem hookCoeff_pos_of_two_le {h : ℕ} (hh : 2 ≤ h) : 0 < hookCoeff h := by
  have hR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hpos : (0 : ℝ) < (h : ℝ) ^ 2 - 1 := by nlinarith
  apply Real.log_pos
  apply (one_lt_div hpos).2
  nlinarith [sq_nonneg ((h : ℝ) - 1)]

/-- **Fixed-lag residual-window estimate for every `h ≥ 2`.** -/
theorem isLittleO_residualWindowEnergy_of_near_of_two_le
    (μ : ∀ n : ℕ, YoungDiagramOf n) (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo)
    (hnear : (fun n => tableauInformation (μ n).1 -
      2 * maximalDegreeConstant * arcsineScale n) =o[atTop] arcsineScale)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n)
    {h : ℕ} (hh : 2 ≤ h) :
    (fun n => residualWindowEnergy (μ n).1.card h (eta (μ n).1)
      (smoothedArcsine (arcsineScale n))) =o[atTop] arcsineScale := by
  have hR := isLittleO_arcsineResidualEnergy_of_near μ C0 Cinfo hCinfo hnear hinfo hside
  have hc : 0 < hookCoeff h := hookCoeff_pos_of_two_le hh
  have hJ : ∀ᶠ n in atTop, h ≤ maximalDegreeCutoff (arcsineScale n) := by
    have hsqrt : Tendsto arcsineScale atTop atTop := by
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n => arcsineScale n ^ ((1 : ℝ) / 3)) atTop atTop :=
      (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hsqrt
    have hfloor : Tendsto (fun n => maximalDegreeCutoff (arcsineScale n)) atTop atTop :=
      (tendsto_nat_floor_atTop (α := ℝ)).comp hpow
    exact hfloor.eventually (eventually_ge_atTop h)
  have hupper : ∀ᶠ n in atTop,
      (∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a h)
        (arcsineWindowMean (arcsineScale n) h a)) ≤
        (hookCoeff h)⁻¹ * arcsineResidualEnergy (arcsineScale n)
          (maximalDegreeCutoff (arcsineScale n)) (μ n).1 := by
    filter_upwards [hJ] with n hn
    have hterm : hookCoeff h *
        (∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a h)
          (arcsineWindowMean (arcsineScale n) h a)) ≤
        arcsineResidualEnergy (arcsineScale n) (maximalDegreeCutoff (arcsineScale n)) (μ n).1 := by
      unfold arcsineResidualEnergy
      refine Finset.single_le_sum (s := Finset.Icc 2 (maximalDegreeCutoff (arcsineScale n)))
        (f := fun k => hookCoeff k *
          (∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a k)
            (arcsineWindowMean (arcsineScale n) k a))) ?_ (Finset.mem_Icc.mpr ⟨hh, hn⟩)
      intro k hk
      exact mul_nonneg (hookCoeff_nonneg_all k)
        (tsum_nonneg fun a => roundingResidual_nonneg _ _)
    calc
      _ = (hookCoeff h)⁻¹ * (hookCoeff h *
          (∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a h)
            (arcsineWindowMean (arcsineScale n) h a))) := by
        field_simp [ne_of_gt hc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
  have hF : (fun n => ∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a h)
      (arcsineWindowMean (arcsineScale n) h a)) =o[atTop] arcsineScale := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [(hR.const_mul_left (hookCoeff h)⁻¹).bound hε, hupper] with n he hu
    have hF0 : 0 ≤ ∑' a : ℤ, roundingResidual (integerWindowCount (eta (μ n).1) a h)
        (arcsineWindowMean (arcsineScale n) h a) :=
      tsum_nonneg fun a => roundingResidual_nonneg _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    have hE0 : 0 ≤ (hookCoeff h)⁻¹ * arcsineResidualEnergy (arcsineScale n)
        (maximalDegreeCutoff (arcsineScale n)) (μ n).1 :=
      mul_nonneg (by positivity) (by
        unfold arcsineResidualEnergy
        apply Finset.sum_nonneg
        intro k _
        exact mul_nonneg (hookCoeff_nonneg_all k)
          (tsum_nonneg fun a => roundingResidual_nonneg _ _))
    calc
      _ ≤ |(hookCoeff h)⁻¹ * arcsineResidualEnergy (arcsineScale n)
          (maximalDegreeCutoff (arcsineScale n)) (μ n).1| := by
        rw [abs_of_nonneg hE0]
        exact hu
      _ ≤ ε * ‖arcsineScale n‖ := he
  apply hF.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [eventually_globalSupportAdmissible C0, eventually_ge_atTop 1] with n hs hn
  have hbox : (arcsineRoundedLaw (arcsineScale n)).radius ≤ (μ n).1.card := by
    rw [(μ n).2]
    exact hs.arcsine_le.trans hs.card_le
  have ht0 : 0 < arcsineScale n := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n by omega)
  exact (residualWindowEnergy_card_eq_tsum (μ n).1 ht0 hbox h).symm

end LargestTypicalDegrees
