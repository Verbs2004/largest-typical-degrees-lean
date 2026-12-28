/-
Smooth amplitudes for the leading `J₀` and `J₁` stationary-phase formulas.
-/
import QuadraticResidual

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Positive square root in the normalized stationary amplitude. -/
noncomputable def stationaryRoot (v : ℝ) : ℝ := Real.sqrt (1 - v ^ 2 / 2)

/-- Normalized zero-order amplitude. -/
noncomputable def stationaryAmp0 (v : ℝ) : ℝ := (stationaryRoot v)⁻¹

/-- Normalized first-order amplitude. -/
noncomputable def stationaryAmp1 (v : ℝ) : ℝ := (1 - v ^ 2) * stationaryAmp0 v

/-- Removable factor in `stationaryAmp0 - 1`. -/
noncomputable def stationaryU0 (v : ℝ) : ℝ :=
  v / (2 * stationaryRoot v * (1 + stationaryRoot v))

/-- Removable factor in `stationaryAmp1 - 1`. -/
noncomputable def stationaryU1 (v : ℝ) : ℝ := stationaryU0 v - v * stationaryAmp0 v

lemma stationary_base_pos {x : ℝ} (hx : x ∈ Set.uIcc 0 1) : 0 < 1 - x ^ 2 / 2 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  linarith

lemma stationaryRoot_pos {x : ℝ} (hx : x ∈ Set.uIcc 0 1) : 0 < stationaryRoot x :=
  Real.sqrt_pos.2 (stationary_base_pos hx)

lemma stationaryRoot_sq {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    stationaryRoot x ^ 2 = 1 - x ^ 2 / 2 :=
  Real.sq_sqrt (stationary_base_pos hx).le

lemma stationaryAmp0_sub_one {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    stationaryAmp0 x - 1 = x * stationaryU0 x := by
  have hq := stationaryRoot_pos hx
  have hq2 := stationaryRoot_sq hx
  dsimp [stationaryAmp0, stationaryU0]
  field_simp [ne_of_gt hq, ne_of_gt (show 0 < 1 + stationaryRoot x by positivity)]
  nlinarith

lemma stationaryAmp1_sub_one {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    stationaryAmp1 x - 1 = x * stationaryU1 x := by
  have h := stationaryAmp0_sub_one hx
  dsimp [stationaryAmp1, stationaryU1]
  linear_combination h

lemma stationaryU0_zero : stationaryU0 0 = 0 := by
  simp [stationaryU0, stationaryRoot]

lemma stationaryU1_zero : stationaryU1 0 = 0 := by
  simp [stationaryU1, stationaryU0_zero]

lemma contDiffAt_stationaryRoot {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    ContDiffAt ℝ 2 stationaryRoot x := by
  apply ContDiffAt.sqrt (by fun_prop)
  exact ne_of_gt (stationary_base_pos hx)

lemma contDiffAt_stationaryAmp0 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    ContDiffAt ℝ 2 stationaryAmp0 x := by
  exact (contDiffAt_stationaryRoot hx).inv (ne_of_gt (stationaryRoot_pos hx))

lemma contDiffAt_stationaryU0 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    ContDiffAt ℝ 2 stationaryU0 x := by
  have hroot := contDiffAt_stationaryRoot hx
  have hden : ContDiffAt ℝ 2 (fun v => 2 * stationaryRoot v * (1 + stationaryRoot v)) x :=
    (contDiffAt_const.mul hroot).mul (contDiffAt_const.add hroot)
  exact contDiffAt_id.div hden (ne_of_gt (by
    have hq := stationaryRoot_pos hx
    positivity))

lemma contDiffAt_stationaryAmp1 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    ContDiffAt ℝ 2 stationaryAmp1 x := by
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).mul (contDiffAt_stationaryAmp0 hx)

lemma contDiffAt_stationaryU1 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    ContDiffAt ℝ 2 stationaryU1 x := by
  exact (contDiffAt_stationaryU0 hx).sub
    (contDiffAt_id.mul (contDiffAt_stationaryAmp0 hx))

lemma hasDerivAt_stationaryU0 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    HasDerivAt stationaryU0 (deriv stationaryU0 x) x :=
  (contDiffAt_stationaryU0 hx).differentiableAt (by norm_num) |>.hasDerivAt

lemma hasDerivAt_deriv_stationaryU0 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    HasDerivAt (deriv stationaryU0) (deriv (deriv stationaryU0) x) x := by
  have h := contDiffAt_stationaryU0 hx
  have hd : ContDiffAt ℝ 1 (deriv stationaryU0) x := by
    simpa only [derivWithin_univ] using h.derivWithin (m := 1) (by norm_num)
  exact hd.differentiableAt (by norm_num) |>.hasDerivAt

lemma hasDerivAt_stationaryU1 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    HasDerivAt stationaryU1 (deriv stationaryU1 x) x :=
  (contDiffAt_stationaryU1 hx).differentiableAt (by norm_num) |>.hasDerivAt

lemma hasDerivAt_deriv_stationaryU1 {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    HasDerivAt (deriv stationaryU1) (deriv (deriv stationaryU1) x) x := by
  have h := contDiffAt_stationaryU1 hx
  have hd : ContDiffAt ℝ 1 (deriv stationaryU1) x := by
    simpa only [derivWithin_univ] using h.derivWithin (m := 1) (by norm_num)
  exact hd.differentiableAt (by norm_num) |>.hasDerivAt

lemma continuousOn_deriv_stationaryU0 :
    ContinuousOn (deriv (deriv stationaryU0)) (Set.uIcc 0 1) := by
  intro x hx
  have h := contDiffAt_stationaryU0 hx
  have h1 : ContDiffAt ℝ 1 (deriv stationaryU0) x := by
    simpa only [derivWithin_univ] using h.derivWithin (m := 1) (by norm_num)
  have h0 : ContDiffAt ℝ 0 (deriv (deriv stationaryU0)) x := by
    simpa only [derivWithin_univ] using h1.derivWithin (m := 0) (by norm_num)
  exact h0.continuousAt.continuousWithinAt

lemma continuousOn_deriv_stationaryU1 :
    ContinuousOn (deriv (deriv stationaryU1)) (Set.uIcc 0 1) := by
  intro x hx
  have h := contDiffAt_stationaryU1 hx
  have h1 : ContDiffAt ℝ 1 (deriv stationaryU1) x := by
    simpa only [derivWithin_univ] using h.derivWithin (m := 1) (by norm_num)
  have h0 : ContDiffAt ℝ 0 (deriv (deriv stationaryU1)) x := by
    simpa only [derivWithin_univ] using h1.derivWithin (m := 0) (by norm_num)
  exact h0.continuousAt.continuousWithinAt

lemma stationaryAmp1_one : stationaryAmp1 1 = 0 := by
  simp [stationaryAmp1]

lemma stationary_scaling {v : ℝ} (hx : v ∈ Set.uIcc 0 1) :
    2 / Real.sqrt (2 - v ^ 2) = Real.sqrt 2 * stationaryAmp0 v := by
  have hb : 0 < 1 - v ^ 2 / 2 := stationary_base_pos hx
  have hs : 0 < 2 - v ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - v ^ 2 / 2) = Real.sqrt (2 - v ^ 2) / Real.sqrt 2 := by
    rw [show 1 - v ^ 2 / 2 = (2 - v ^ 2) / 2 by ring, Real.sqrt_div hs.le]
  rw [stationaryAmp0, stationaryRoot, hsqrt]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hss : 0 < Real.sqrt (2 - v ^ 2) := Real.sqrt_pos.2 hs
  field_simp [ne_of_gt hs2, ne_of_gt hss]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end LargestTypicalDegrees
