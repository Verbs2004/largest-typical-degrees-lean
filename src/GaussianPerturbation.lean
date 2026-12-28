/-
Quantitative perturbation of the principal Gaussian half-power.
-/
import FresnelLeading

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma norm_cpow_neg_half (z : ℂ) (hz : z ≠ 0) :
    ‖z ^ ((-1 / 2 : ℝ) : ℂ)‖ = Real.sqrt (‖z‖⁻¹) := by
  rw [Complex.norm_cpow_of_ne_zero hz]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (norm_nonneg z),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]

/-- The regularized principal half-power used in the Gaussian integral. -/
noncomputable def gaussianHalf (a s : ℝ) : ℂ :=
  ((Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) / 2

lemma slitPlane_gaussianQuotient {a s : ℝ} (ha : 0 < a) :
    (Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  rw [Complex.div_im]
  simp [Complex.normSq_apply, ha.ne', Real.pi_ne_zero]
  intro h
  nlinarith [sq_nonneg s, sq_pos_of_pos ha]

lemma hasDerivAt_gaussianHalf {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (gaussianHalf a)
      (((1 / 2 : ℂ) *
        (((Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I)) ^ ((1 / 2 : ℂ) - 1)) *
        (-(Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I) ^ 2)) / 2) s := by
  let w : ℂ := (s : ℂ) + (a : ℂ) * Complex.I
  let z : ℂ := (Real.pi : ℂ) / w
  have hw0 : w ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    dsimp [w] at him
    simp at him
    exact ha.ne' him
  have hw : HasDerivAt (fun s : ℝ => (s : ℂ) + (a : ℂ) * Complex.I) 1 s := by
    have h := (hasDerivAt_id s).ofReal_comp.add_const ((a : ℂ) * Complex.I)
    simpa using h
  have hz : HasDerivAt (fun s : ℝ => (Real.pi : ℂ) /
      ((s : ℂ) + (a : ℂ) * Complex.I)) (-(Real.pi : ℂ) / w ^ 2) s := by
    have h := (hw.inv hw0).const_mul (Real.pi : ℂ)
    convert! h using 1 <;> ring
  have hc : HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * z ^ ((1 / 2 : ℂ) - 1)) z :=
    (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ))
      (slitPlane_gaussianQuotient ha)).hasDerivAt
  have hcomp := hc.scomp s hz
  have hdiv := hcomp.div_const 2
  convert! hdiv using 1 <;> simp [gaussianHalf, z, w, Function.comp_def] <;> ring

lemma norm_gaussianHalf_deriv {a s : ℝ} (ha : 0 < a) :
    ‖((1 / 2 : ℂ) *
      (((Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I)) ^ ((1 / 2 : ℂ) - 1)) *
      (-(Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I) ^ 2)) / 2‖ =
      Real.sqrt Real.pi / (4 * ‖(s : ℂ) + (a : ℂ) * Complex.I‖ *
        Real.sqrt ‖(s : ℂ) + (a : ℂ) * Complex.I‖) := by
  let w : ℂ := (s : ℂ) + (a : ℂ) * Complex.I
  let z : ℂ := (Real.pi : ℂ) / w
  let t : ℝ := ‖w‖
  have hw0 : w ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    dsimp [w] at him
    simp at him
    exact ha.ne' him
  have ht : 0 < t := norm_pos_iff.mpr hw0
  have hz0 : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hw0
  have hzNorm : ‖z‖ = Real.pi / t := by
    dsimp [z, t]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hexp : (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  have hcpow : ‖z ^ ((1 / 2 : ℂ) - 1)‖ = Real.sqrt (t / Real.pi) := by
    rw [hexp, norm_cpow_neg_half z hz0, hzNorm]
    congr 1
    field_simp [Real.pi_ne_zero]
  change ‖(1 / 2 : ℂ) * z ^ ((1 / 2 : ℂ) - 1) * (-(Real.pi : ℂ) / w ^ 2) / 2‖ = _
  rw [norm_div, norm_mul, norm_mul, hcpow]
  simp only [norm_neg, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  change (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (Real.pi / t ^ 2) / 2 = _
  rw [show (1 / 2 : ℝ) * Real.sqrt (t / Real.pi) * (Real.pi / t ^ 2) / 2 =
    Real.sqrt (t / Real.pi) * Real.pi / (4 * t ^ 2) by ring]
  rw [Real.sqrt_div ht.le]
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsp2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  change Real.sqrt t / Real.sqrt Real.pi * Real.pi / (4 * t ^ 2) =
    Real.sqrt Real.pi / (4 * t * Real.sqrt t)
  field_simp [ne_of_gt ht, ne_of_gt hst, ne_of_gt hsp]
  nlinarith

lemma norm_gaussianHalf_deriv_le {a s : ℝ} (ha : 0 < a) :
    ‖((1 / 2 : ℂ) *
      (((Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I)) ^ ((1 / 2 : ℂ) - 1)) *
      (-(Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I) ^ 2)) / 2‖ ≤
      Real.sqrt Real.pi / (4 * a * Real.sqrt a) := by
  rw [norm_gaussianHalf_deriv ha]
  let t : ℝ := ‖(s : ℂ) + (a : ℂ) * Complex.I‖
  have ht : a ≤ t := by
    dsimp [t]
    rw [Complex.norm_add_mul_I]
    apply le_trans (le_abs_self a)
    rw [← Real.sqrt_sq (abs_nonneg a)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg s, sq_abs a]
  have hst : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have ht0 : 0 < t := ha.trans_le ht
  have hprod : 4 * a * Real.sqrt a ≤ 4 * t * Real.sqrt t := by
    have hsqa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hst0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    nlinarith [mul_le_mul ht hst hsqa ht0.le]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (by positivity : 0 < 4 * a * Real.sqrt a) hprod

/-- The Gaussian half-power changes by at most
`√π * ε / (4*a*√a)` when the damping varies from `0` to `ε`. -/
theorem norm_gaussianHalf_sub_le {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    ‖gaussianHalf a ε - gaussianHalf a 0‖ ≤
      (Real.sqrt Real.pi / (4 * a * Real.sqrt a)) * ε := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := gaussianHalf a)
    (f' := fun s => ((1 / 2 : ℂ) *
      (((Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I)) ^ ((1 / 2 : ℂ) - 1)) *
      (-(Real.pi : ℂ) / ((s : ℂ) + (a : ℂ) * Complex.I) ^ 2)) / 2)
    (C := Real.sqrt Real.pi / (4 * a * Real.sqrt a))
    (a := (0 : ℝ)) (b := ε)
    (fun s hs => (hasDerivAt_gaussianHalf ha s).hasDerivWithinAt)
    (fun s hs => norm_gaussianHalf_deriv_le ha) ε ⟨hε, le_rfl⟩
  simpa using h

end LargestTypicalDegrees
