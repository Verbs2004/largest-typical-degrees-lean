/-
Unweighted first-derivative bound above the positive Bessel edge.

There is no stationary point in this regime.  On both halves of `[0, π]`
the phase derivative has absolute value at least `d = i - 2t`.
-/
import BesselEdge

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Half-period nonstationary estimate above the edge. -/
theorem norm_integral_besselPhase_above_edge
    (n d t : ℝ) (hn : n = 2 * t + d) (hd : 0 < d) (ht : 0 < t) :
    ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      8 / d := by
  let f : ℝ → ℝ := fun θ => 2 * t * Real.sin θ - n * θ
  let fp : ℝ → ℝ := fun θ => 2 * t * Real.cos θ - n
  let fpp : ℝ → ℝ := fun θ => -(2 * t) * Real.sin θ
  have hf (θ : ℝ) : HasDerivAt f (fp θ) θ := by
    have h := ((Real.hasDerivAt_sin θ).const_mul (2 * t)).sub
      ((hasDerivAt_id θ).const_mul n)
    convert! h using 1
    dsimp [fp]
    ring
  have hfp (θ : ℝ) : HasDerivAt fp (fpp θ) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul (2 * t)).sub_const n
    convert! h using 1
    dsimp [fpp]
    ring
  have hfppcont : Continuous fpp := by
    dsimp [fpp]
    fun_prop
  have hleft : ‖∫ θ in 0..Real.pi / 2,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / d := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (by linarith [Real.pi_pos]) hd
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)] at hθ
      have hnonpos : fp θ ≤ 0 := by
        dsimp [fp]
        rw [hn]
        nlinarith [Real.cos_le_one θ]
      rw [abs_of_nonpos hnonpos]
      dsimp [fp]
      rw [hn]
      nlinarith [Real.cos_le_one θ]
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (by linarith [hθ.2, Real.pi_pos])
      dsimp [fpp]
      nlinarith
  have hright : ‖∫ θ in Real.pi / 2..Real.pi,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / d := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (by linarith [Real.pi_pos]) hd
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
        (by linarith [hθ.2, Real.pi_pos])
      have hnonpos : fp θ ≤ 0 := by
        dsimp [fp]
        rw [hn]
        nlinarith
      rw [abs_of_nonpos hnonpos]
      dsimp [fp]
      rw [hn]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hθ.1, Real.pi_pos]) hθ.2
      dsimp [fpp]
      nlinarith
  let F : ℝ → ℂ := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)
  have hF : Continuous F := by
    dsimp [F, f]
    fun_prop
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hF.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs]
  calc
    ‖(∫ θ in 0..Real.pi / 2, F θ) + ∫ θ in Real.pi / 2..Real.pi, F θ‖ ≤
        ‖∫ θ in 0..Real.pi / 2, F θ‖ + ‖∫ θ in Real.pi / 2..Real.pi, F θ‖ :=
      norm_add_le _ _
    _ ≤ 4 / d + 4 / d := add_le_add hleft hright
    _ = 8 / d := by ring

/-- Actual Bessel bound for `i = 2t + d`, with no size restriction on `d`. -/
theorem norm_besselJZ_two_mul_le_above_edge (i : ℤ) {t d : ℝ}
    (ht : 0 < t) (hi : (i : ℝ) = 2 * t + d) (hd : 0 < d) :
    ‖besselJZ i (2 * t)‖ ≤ 8 / (Real.pi * d) := by
  have h := norm_besselJZ_two_mul_le_zero_pi i
    (norm_integral_besselPhase_above_edge (i : ℝ) d t hi hd ht)
  apply h.trans_eq
  field_simp [Real.pi_ne_zero, hd.ne']

end LargestTypicalDegrees
