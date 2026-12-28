import ArcsineConstant

open scoped BigOperators Real Nat Complex
open Set Filter Topology MeasureTheory
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The periodic rounding quadratic is continuous, including at integers. -/
theorem continuous_periodicRoundingQ : Continuous periodicRoundingQ := by
  have h : Continuous ((fun y : ℝ => y * (1 - y)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by simp)
  change Continuous (fun x : ℝ => Int.fract x * (1 - Int.fract x))
  exact h

/-- The arcsine density `arccos(x/2)/π`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ := Real.arccos (x / 2) / π

lemma continuous_arcsineDensity : Continuous arcsineDensity := by
  unfold arcsineDensity
  fun_prop

lemma continuous_profileRoundingIntegrand (h : ℕ) :
    Continuous (fun x : ℝ => periodicRoundingQ ((h : ℝ) * arcsineDensity x)) := by
  apply continuous_periodicRoundingQ.comp
  exact continuous_const.mul continuous_arcsineDensity

/-- The original profile integral defining `A_h` in the paper. -/
noncomputable def sturmianProfileIntegral (h : ℕ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, periodicRoundingQ ((h : ℝ) * arcsineDensity x)

/-- Trigonometric substitution identifies the original profile integral with
its unit-interval rounding form. -/
theorem sturmianProfileIntegral_eq_rounding (h : ℕ) :
    sturmianProfileIntegral h = sturmianRoundingIntegral h := by
  let f : ℝ → ℝ := fun u => 2 * cos (π * u)
  let f' : ℝ → ℝ := fun u => -2 * π * sin (π * u)
  let g : ℝ → ℝ := fun x => periodicRoundingQ ((h : ℝ) * arcsineDensity x)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' u) u := by
    intro u _
    have hcos : HasDerivAt (fun v : ℝ => cos (π * v)) (-π * sin (π * u)) u := by
      convert! (Real.hasDerivAt_cos (π * u)).comp u
        ((hasDerivAt_const u π).mul (hasDerivAt_id u)) using 1
      all_goals ring
    convert! hcos.const_mul 2 using 1
    all_goals ring
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := f) (f' := f') (g := g) (a := (0 : ℝ)) (b := 1)
    hderiv (by fun_prop) (by exact continuous_profileRoundingIntegrand h)
  have hf0 : f 0 = 2 := by simp [f]
  have hf1 : f 1 = -2 := by simp [f]
  rw [hf0, hf1] at hsub
  conv_rhs at hsub => rw [intervalIntegral.integral_symm]
  have hleft : (∫ u in (0 : ℝ)..1, (g ∘ f) u * f' u) =
      (-2 * π) * ∫ u in (0 : ℝ)..1,
        periodicRoundingQ ((h : ℝ) * u) * sin (π * u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : (0 : ℝ) ≤ u := by
      have : u ∈ Set.Icc 0 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
      exact this.1
    have hu1 : u ≤ 1 := by
      have : u ∈ Set.Icc 0 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
      exact this.2
    have huπ0 : 0 ≤ π * u := mul_nonneg pi_pos.le hu0
    have huπ1 : π * u ≤ π := by
      have hh := mul_le_mul_of_nonneg_left hu1 pi_pos.le
      simpa using hh
    have huf : (g ∘ f) u = periodicRoundingQ ((h : ℝ) * u) := by
      dsimp [g, f, arcsineDensity]
      rw [show 2 * cos (π * u) / 2 = cos (π * u) by ring,
        Real.arccos_cos huπ0 huπ1]
      field_simp [pi_ne_zero]
    dsimp [f']
    change (g ∘ f) u * (-2 * π * sin (π * u)) = _
    rw [huf]
    ring
  conv_lhs at hsub => rw [hleft]
  unfold sturmianProfileIntegral sturmianRoundingIntegral
  dsimp [g] at hsub
  linarith

/-- Exact closed form of the paper's original arcsine-profile integral `A_h`. -/
theorem sturmianProfileIntegral_eq {h : ℕ} (hh : 1 ≤ h) :
    sturmianProfileIntegral h =
      8 * (h : ℝ) ^ 2 / π ^ 2 - 4 * (h : ℝ) / π * cot (π / (2 * (h : ℝ))) := by
  rw [sturmianProfileIntegral_eq_rounding, sturmianRoundingIntegral_eq hh]

end LargestTypicalDegrees.ExactEvaluations
