import ArcsineProfileIntegral

/-!
# The integrated removable-corner density

For the arcsine density `p`, the adjacent Sturmian hole--particle probability is
`min (p, 1-p)`.  This file evaluates its integral over `[-2,2]` as `4 / π`.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat
open Real

namespace LargestTypicalDegrees.LocalHooks

open LargestTypicalDegrees.ExactEvaluations

/-- Local density of removable corners in a Sturmian configuration. -/
noncomputable def removableCornerDensity (p : ℝ) : ℝ := min p (1 - p)

lemma arcsineDensity_neg (x : ℝ) : arcsineDensity (-x) = 1 - arcsineDensity x := by
  unfold arcsineDensity
  rw [show -x / 2 = -(x / 2) by ring, Real.arccos_neg]
  field_simp [Real.pi_ne_zero]

lemma removableCornerDensity_arcsine_neg (x : ℝ) :
    removableCornerDensity (arcsineDensity (-x)) =
      removableCornerDensity (arcsineDensity x) := by
  rw [arcsineDensity_neg]
  unfold removableCornerDensity
  rw [show 1 - (1 - arcsineDensity x) = arcsineDensity x by ring, min_comm]

lemma arcsineDensity_le_one_sub {x : ℝ} (hx : 0 ≤ x) :
    arcsineDensity x ≤ 1 - arcsineDensity x := by
  have h : Real.arccos (x / 2) ≤ π / 2 :=
    Real.arccos_le_pi_div_two.mpr (by linarith)
  unfold arcsineDensity
  have hdiv : Real.arccos (x / 2) / π ≤ (π / 2) / π :=
    div_le_div_of_nonneg_right h Real.pi_pos.le
  have hhalf : (π / 2) / π = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hhalf] at hdiv
  linarith

/-- The elementary trigonometric integral used in the corner-density
evaluation. -/
theorem integral_u_sin_pi_zero_half :
    (∫ u in (0 : ℝ)..(1 / 2), u * sin (π * u)) = 1 / π ^ 2 := by
  let F : ℝ → ℝ := fun u => sin (π * u) / π ^ 2 - u * cos (π * u) / π
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F (u * sin (π * u)) u := by
    intro u hu
    have hsin : HasDerivAt (fun v : ℝ => sin (π * v)) (π * cos (π * u)) u := by
      convert! (Real.hasDerivAt_sin (π * u)).comp u
        ((hasDerivAt_const u π).mul (hasDerivAt_id u)) using 1
      all_goals ring
    have hcos : HasDerivAt (fun v : ℝ => cos (π * v)) (-π * sin (π * u)) u := by
      convert! (Real.hasDerivAt_cos (π * u)).comp u
        ((hasDerivAt_const u π).mul (hasDerivAt_id u)) using 1
      all_goals ring
    dsimp [F]
    convert! (hsin.div_const (π ^ 2)).sub
      (((hasDerivAt_id u).mul hcos).div_const π) using 1
    all_goals simp only [id_eq]
    all_goals field_simp [Real.pi_ne_zero]
    all_goals ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ => u * sin (π * u)).intervalIntegrable _ _)]
  have hsin : sin (π * (2⁻¹ : ℝ)) = 1 := by
    rw [show π * (2⁻¹ : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos : cos (π * (2⁻¹ : ℝ)) = 0 := by
    rw [show π * (2⁻¹ : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hsin_half : sin (π * (1 / 2 : ℝ)) = 1 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos_half : cos (π * (1 / 2 : ℝ)) = 0 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  norm_num [F, hsin, hcos, hsin_half, hcos_half]

/-- The positive half of the arcsine density has integral `2 / π`. -/
theorem integral_arcsineDensity_zero_two :
    (∫ x in (0 : ℝ)..2, arcsineDensity x) = 2 / π := by
  let f : ℝ → ℝ := fun u => 2 * cos (π * u)
  let f' : ℝ → ℝ := fun u => -2 * π * sin (π * u)
  let g : ℝ → ℝ := arcsineDensity
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt f (f' u) u := by
    intro u _
    have hcos : HasDerivAt (fun v : ℝ => cos (π * v)) (-π * sin (π * u)) u := by
      convert! (Real.hasDerivAt_cos (π * u)).comp u
        ((hasDerivAt_const u π).mul (hasDerivAt_id u)) using 1
      all_goals ring
    convert! hcos.const_mul 2 using 1
    all_goals ring
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := f) (f' := f') (g := g) (a := (0 : ℝ)) (b := 1 / 2)
    hderiv (by fun_prop) continuous_arcsineDensity
  have hf0 : f 0 = 2 := by simp [f]
  have hfhalf : f (1 / 2 : ℝ) = 0 := by
    dsimp [f]
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
    norm_num
  rw [hf0, hfhalf] at hsub
  conv_rhs at hsub => rw [intervalIntegral.integral_symm]
  have hleft : (∫ u in (0 : ℝ)..(1 / 2), (g ∘ f) u * f' u) =
      (-2 * π) * ∫ u in (0 : ℝ)..(1 / 2), u * sin (π * u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hu
    have huπ0 : 0 ≤ π * u := mul_nonneg pi_pos.le huIcc.1
    have huπ1 : π * u ≤ π := by
      calc
        π * u ≤ π * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left huIcc.2 pi_pos.le
        _ ≤ π := by nlinarith [pi_pos]
    have huf : (g ∘ f) u = u := by
      dsimp [g, f, arcsineDensity]
      rw [show 2 * cos (π * u) / 2 = cos (π * u) by ring,
        Real.arccos_cos huπ0 huπ1]
      field_simp [pi_ne_zero]
    dsimp [f']
    change (g ∘ f) u * (-2 * π * sin (π * u)) = _
    rw [huf]
    ring
  rw [hleft, integral_u_sin_pi_zero_half] at hsub
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi] at hsub ⊢
  nlinarith

/-- Reflection reduces the full corner-density integral to twice its positive
half. -/
theorem integral_removableCornerDensity_eq_two_mul :
    (∫ x in (-2 : ℝ)..2, removableCornerDensity (arcsineDensity x)) =
      2 * ∫ x in (0 : ℝ)..2, removableCornerDensity (arcsineDensity x) := by
  let F : ℝ → ℝ := fun x => removableCornerDensity (arcsineDensity x)
  have hcont : Continuous F := by
    dsimp [F, removableCornerDensity]
    exact continuous_arcsineDensity.min (continuous_const.sub continuous_arcsineDensity)
  have hneg : (∫ x in (-2 : ℝ)..0, F x) = ∫ x in (0 : ℝ)..2, F x := by
    calc
      (∫ x in (-2 : ℝ)..0, F x) = ∫ x in (0 : ℝ)..2, F (-x) := by
        have h := (intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := 2)).symm
        norm_num at h ⊢
      _ = ∫ x in (0 : ℝ)..2, F x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact removableCornerDensity_arcsine_neg x
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-2) 0)
    (hcont.intervalIntegrable (μ := volume) 0 2)
  change (∫ x in (-2 : ℝ)..2, F x) = 2 * ∫ x in (0 : ℝ)..2, F x
  rw [← hsplit, hneg]
  ring

/-- The paper's integrated removable-corner constant. -/
theorem integral_removableCornerDensity_arcsine :
    (∫ x in (-2 : ℝ)..2, removableCornerDensity (arcsineDensity x)) = 4 / π := by
  rw [integral_removableCornerDensity_eq_two_mul]
  have hpos : (∫ x in (0 : ℝ)..2, removableCornerDensity (arcsineDensity x)) =
      ∫ x in (0 : ℝ)..2, arcsineDensity x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using hx
    exact min_eq_left (arcsineDensity_le_one_sub hxIcc.1)
  rw [hpos, integral_arcsineDensity_zero_two]
  ring

end LargestTypicalDegrees.LocalHooks
