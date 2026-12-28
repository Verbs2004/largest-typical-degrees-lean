/-
An explicit logarithmic `L¹` bound for the finite Dirichlet kernel.
The proof uses only the trivial/oscillatory pointwise bounds, Jordan's
inequality, and the elementary integral of `1/u`.
-/
import DirichletWeight
import AbsSineFourier

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

open Real intervalIntegral

lemma continuous_cosinePartialSum (h : ℕ) : Continuous (cosinePartialSum h) := by
  unfold cosinePartialSum
  fun_prop

/-- Jordan's inequality upgrades the oscillatory Dirichlet estimate on
`0 < u ≤ π` to the simpler majorant `π/u`. -/
lemma abs_cosinePartialSum_le_pi_div (h : ℕ) {u : ℝ}
    (hu : 0 < u) (huπ : u ≤ Real.pi) :
    |cosinePartialSum h u| ≤ Real.pi / u := by
  have hs : Real.sin (u / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine (abs_cosinePartialSum_le_inv_abs_sin h u hs).trans ?_
  have hj := Real.mul_abs_le_abs_sin (x := u / 2)
    (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u / 2)]; linarith)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u / 2)] at hj
  have hJ : u / Real.pi ≤ |Real.sin (u / 2)| := by
    calc
      u / Real.pi = 2 / Real.pi * (u / 2) := by
        field_simp [Real.pi_ne_zero]
        <;> ring
      _ ≤ |Real.sin (u / 2)| := hj
  apply (div_le_div_iff₀ (abs_pos.mpr hs) hu).2
  calc
    1 * u = Real.pi * (u / Real.pi) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * |Real.sin (u / 2)| :=
      mul_le_mul_of_nonneg_left hJ Real.pi_pos.le

/-- For every `h`, the symmetric `L¹` norm of `D_h` is at most
`2 + 2π(log π + log(max h 1))`.  In particular it is `O(log (h+2))`. -/
theorem integral_abs_cosinePartialSum_le_log (h : ℕ) :
    (∫ u in (-Real.pi)..Real.pi, |cosinePartialSum h u|) ≤
      2 + 2 * Real.pi *
        (Real.log Real.pi + Real.log (max (h : ℝ) 1)) := by
  let M : ℝ := max (h : ℝ) 1
  let δ : ℝ := 1 / M
  let f : ℝ → ℝ := fun u => |cosinePartialSum h u|
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM1
  have hhM : (h : ℝ) ≤ M := le_max_left _ _
  have hδ : 0 < δ := one_div_pos.mpr hMpos
  have hδ1 : δ ≤ 1 := (div_le_one hMpos).2 hM1
  have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hδπ : δ ≤ Real.pi := hδ1.trans hπ1
  have hfcont : Continuous f := (continuous_cosinePartialSum h).abs
  have heven : ∀ u, f (-u) = f u := by
    intro u
    dsimp [f]
    congr 1
    unfold cosinePartialSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (((i + 1 : ℕ) : ℝ) * (-u)) = -((((i + 1 : ℕ) : ℝ)) * u) by ring,
      Real.cos_neg]
  have hdouble := integral_neg_pi_pi_of_even f heven
    (hfcont.intervalIntegrable _ _) (hfcont.intervalIntegrable _ _)
  have hnear : (∫ u in (0 : ℝ)..δ, f u) ≤ 1 := by
    calc
      (∫ u in (0 : ℝ)..δ, f u) ≤ ∫ _u in (0 : ℝ)..δ, M := by
        apply integral_mono_on hδ.le (hfcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro u hu
        exact (abs_cosinePartialSum_le_card h u).trans hhM
      _ = 1 := by
        simp only [integral_const, sub_zero, smul_eq_mul]
        dsimp [δ]
        field_simp [hMpos.ne']
  have hgint : IntervalIntegrable (fun u : ℝ => Real.pi / u)
      MeasureTheory.volume δ Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hδπ]
    exact continuousOn_const.div continuousOn_id
      (fun x hx => (hδ.trans_le hx.1).ne')
  have htail : (∫ u in δ..Real.pi, f u) ≤
      Real.pi * (Real.log Real.pi + Real.log M) := by
    calc
      (∫ u in δ..Real.pi, f u) ≤ ∫ u in δ..Real.pi, Real.pi / u := by
        apply integral_mono_on hδπ (hfcont.intervalIntegrable _ _) hgint
        intro u hu
        exact abs_cosinePartialSum_le_pi_div h (hδ.trans_le hu.1) hu.2
      _ = Real.pi * (∫ u in δ..Real.pi, 1 / u) := by
        rw [← integral_const_mul]
        apply integral_congr
        intro u hu
        ring
      _ = Real.pi * Real.log (Real.pi / δ) := by
        rw [integral_one_div_of_pos hδ Real.pi_pos]
      _ = Real.pi * (Real.log Real.pi + Real.log M) := by
        rw [Real.log_div Real.pi_ne_zero hδ.ne']
        have hlogδ : Real.log δ = -Real.log M := by
          dsimp [δ]
          rw [show 1 / M = M⁻¹ by exact one_div M, Real.log_inv]
        rw [hlogδ]
        ring
  change (∫ u in (-Real.pi)..Real.pi, f u) ≤ _
  rw [hdouble]
  calc
    2 * (∫ u in (0 : ℝ)..Real.pi, f u) =
        2 * ((∫ u in (0 : ℝ)..δ, f u) + ∫ u in δ..Real.pi, f u) := by
      rw [integral_add_adjacent_intervals
        (hfcont.intervalIntegrable _ _) (hfcont.intervalIntegrable _ _)]
    _ ≤ 2 * (1 + Real.pi * (Real.log Real.pi + Real.log M)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hnear htail) (by norm_num)
    _ = 2 + 2 * Real.pi * (Real.log Real.pi + Real.log M) := by ring

end LargestTypicalDegrees.PoissonMean
