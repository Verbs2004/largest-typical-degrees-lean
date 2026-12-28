import Mathlib

/-!
# Arithmetic-geometric sums with a square-root cutoff

This file contains the real-analytic estimates used in the elementary proof of
the logarithmic Hardy--Ramanujan asymptotic.  All convergence statements are
proved from the derivative of `exp` and the explicit sum of `m * r^m`.
-/

open scoped BigOperators Nat Topology
open Finset Filter Asymptotics

namespace HardyRamanujan

lemma tendsto_one_sub_exp_neg_div_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-c / x)) * x) atTop (nhds c) := by
  have hxt : Tendsto (fun x : ℝ => c / x) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_pos hc hx
  have hs := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right.comp hxt
  have hs' : Tendsto (fun x : ℝ => (Real.exp (c / x) - 1) / (c / x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, zero_add, Real.exp_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hs
  have hen : Tendsto (fun x : ℝ => Real.exp (-c / x)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun x : ℝ => -c / x) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -c) (f := atTop (α := ℝ))).div_atTop tendsto_id
    have h := (Real.continuous_exp.tendsto 0).comp hdiv
    simpa only [Function.comp_def, Real.exp_zero] using h
  have hprod := (hs'.mul hen).mul_const c
  have heq : (fun x : ℝ => (1 - Real.exp (-c / x)) * x) =ᶠ[atTop]
      (fun x => ((Real.exp (c / x) - 1) / (c / x)) * Real.exp (-c / x) * c) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hexp : Real.exp (c / x) * Real.exp (-c / x) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero
      ring
    simp only [neg_div] at hexp ⊢
    have hkey : (Real.exp (c / x) - 1) * Real.exp (-(c / x)) =
        1 - Real.exp (-(c / x)) := by
      calc
        (Real.exp (c / x) - 1) * Real.exp (-(c / x)) =
            Real.exp (c / x) * Real.exp (-(c / x)) - Real.exp (-(c / x)) := by ring
        _ = 1 - Real.exp (-(c / x)) := by rw [hexp]
    calc
      (1 - Real.exp (-(c / x))) * x =
          ((Real.exp (c / x) - 1) * Real.exp (-(c / x))) * x := by rw [hkey]
      _ = (Real.exp (c / x) - 1) / (c / x) * Real.exp (-(c / x)) * c := by
        field_simp [hc.ne', hx.ne']
  simpa only [one_mul] using hprod.congr' heq.symm

lemma tendsto_tsum_nat_mul_exp_neg_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (∑' m : ℕ, (m : ℝ) * Real.exp (-c / x) ^ m) / x ^ 2)
      atTop (nhds (1 / c ^ 2)) := by
  have hr : Tendsto (fun x : ℝ => Real.exp (-c / x)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun x : ℝ => -c / x) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -c) (f := atTop (α := ℝ))).div_atTop tendsto_id
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hdiv
  have hd := tendsto_one_sub_exp_neg_div_mul c hc
  have hlim := hr.div (hd.pow 2) (pow_ne_zero 2 hc.ne')
  have heq : (fun x : ℝ => (∑' m : ℕ, (m : ℝ) * Real.exp (-c / x) ^ m) / x ^ 2) =ᶠ[atTop]
      (fun x => Real.exp (-c / x) / ((1 - Real.exp (-c / x)) * x) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hr0 : 0 ≤ Real.exp (-c / x) := (Real.exp_pos _).le
    have hr1 : ‖Real.exp (-c / x)‖ < 1 := by
      rw [Real.norm_of_nonneg hr0, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hx
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr1]
    simp only [mul_pow, div_div]
  simpa only [one_div] using hlim.congr' heq.symm

lemma sum_range_succ_nat_mul_pow {r : ℝ} (hr : ‖r‖ < 1) (N : ℕ) :
    (∑ m ∈ range (N + 1), (m : ℝ) * r ^ m) =
      r / (1 - r) ^ 2 - r ^ (N + 1) *
        ((N + 1 : ℝ) / (1 - r) + r / (1 - r) ^ 2) := by
  have hs : Summable (fun m : ℕ => (m : ℝ) * r ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hg : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_norm_lt_one hr
  have htail : (∑' j : ℕ, ((j + (N + 1) : ℕ) : ℝ) * r ^ (j + (N + 1))) =
      r ^ (N + 1) * ((N + 1 : ℝ) / (1 - r) + r / (1 - r) ^ 2) := by
    calc
      (∑' j : ℕ, ((j + (N + 1) : ℕ) : ℝ) * r ^ (j + (N + 1))) =
          ∑' j : ℕ, r ^ (N + 1) * ((N + 1 : ℝ) * r ^ j + (j : ℝ) * r ^ j) := by
        apply tsum_congr
        intro j
        push_cast
        rw [pow_add]
        ring
      _ = r ^ (N + 1) * (∑' j : ℕ, ((N + 1 : ℝ) * r ^ j + (j : ℝ) * r ^ j)) := by
        rw [tsum_mul_left]
      _ = r ^ (N + 1) * ((N + 1 : ℝ) / (1 - r) + r / (1 - r) ^ 2) := by
        rw [(hg.mul_left (N + 1 : ℝ)).tsum_add hs, tsum_mul_left,
          tsum_geometric_of_norm_lt_one hr, tsum_coe_mul_geometric_of_norm_lt_one hr]
        simp only [div_eq_mul_inv]
  have hshift := hs.sum_add_tsum_nat_add (N + 1)
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr, htail] at hshift
  linarith

lemma tendsto_sum_range_floor_mul_exp_neg_div (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    Tendsto (fun x : ℝ =>
      (∑ m ∈ range (⌊A * x⌋₊ + 1), (m : ℝ) * Real.exp (-c / x) ^ m) / x ^ 2)
      atTop (nhds (1 / c ^ 2 - Real.exp (-c * A) * (A / c + 1 / c ^ 2))) := by
  let r : ℝ → ℝ := fun x => Real.exp (-c / x)
  let N : ℝ → ℕ := fun x => ⌊A * x⌋₊
  have hr : Tendsto r atTop (nhds 1) := by
    have hdiv : Tendsto (fun x : ℝ => -c / x) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -c) (f := atTop (α := ℝ))).div_atTop tendsto_id
    simpa only [r, Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hdiv
  have hd := tendsto_one_sub_exp_neg_div_mul c hc
  have hN : Tendsto (fun x : ℝ => (N x : ℝ) / x) atTop (nhds A) := by
    simpa only [N] using tendsto_nat_floor_mul_div_atTop hA
  have hN1 : Tendsto (fun x : ℝ => ((N x + 1 : ℕ) : ℝ) / x) atTop (nhds A) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero, one_div] using
      hN.add tendsto_inv_atTop_zero
  have hrpow : Tendsto (fun x : ℝ => r x ^ (N x + 1)) atTop (nhds (Real.exp (-c * A))) := by
    have hexponent : Tendsto (fun x : ℝ => (-c / x) * (N x + 1 : ℕ)) atTop
        (nhds (-c * A)) := by
      have h := hN1.const_mul (-c)
      convert h using 1
      · ext x
        push_cast
        ring
    have h := (Real.continuous_exp.tendsto (-c * A)).comp hexponent
    apply h.congr'
    filter_upwards with x
    simp only [Function.comp_def, r, ← Real.exp_nat_mul]
    congr 1
    ring
  have hfull : Tendsto (fun x : ℝ => r x / (1 - r x) ^ 2 / x ^ 2) atTop
      (nhds (1 / c ^ 2)) := by
    have h := hr.div (hd.pow 2) (pow_ne_zero 2 hc.ne')
    change Tendsto (fun x => r x / ((1 - r x) * x) ^ 2) atTop (nhds (1 / c ^ 2)) at h
    simpa only [mul_pow, div_div] using h
  have htail : Tendsto (fun x : ℝ => r x ^ (N x + 1) *
      ((((N x + 1 : ℕ) : ℝ) / x) / ((1 - r x) * x) + r x / ((1 - r x) * x) ^ 2))
      atTop (nhds (Real.exp (-c * A) * (A / c + 1 / c ^ 2))) := by
    exact hrpow.mul ((hN1.div hd hc.ne').add (hr.div (hd.pow 2) (pow_ne_zero 2 hc.ne')))
  have heq : (fun x : ℝ =>
      (∑ m ∈ range (N x + 1), (m : ℝ) * r x ^ m) / x ^ 2) =ᶠ[atTop]
      (fun x => r x / (1 - r x) ^ 2 / x ^ 2 - r x ^ (N x + 1) *
        ((((N x + 1 : ℕ) : ℝ) / x) / ((1 - r x) * x) + r x / ((1 - r x) * x) ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hr0 : 0 ≤ r x := (Real.exp_pos _).le
    have hrlt : r x < 1 := by
      change Real.exp (-c / x) < 1
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hx
    have hr1 : ‖r x‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    rw [sum_range_succ_nat_mul_pow hr1]
    push_cast
    have hrne : 1 - r x ≠ 0 := sub_ne_zero.mpr hrlt.ne'
    have hfactor : (((N x : ℝ) + 1) / (1 - r x) + r x / (1 - r x) ^ 2) / x ^ 2 =
        (((N x : ℝ) + 1) / x) / ((1 - r x) * x) + r x / ((1 - r x) * x) ^ 2 := by
      field_simp [hx.ne', hrne]
    rw [sub_div, mul_div_assoc, hfactor]
  exact (hfull.sub htail).congr' heq.symm

lemma tendsto_exp_neg_mul_one_add_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun A : ℝ => Real.exp (-c * A) * (1 + c * A)) atTop (nhds 0) := by
  have hscale : Tendsto (fun A : ℝ => c * A) atTop atTop := tendsto_id.const_mul_atTop hc
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  have h := h0.add h1
  convert h using 1
  · ext A
    simp only [Function.comp_def, pow_one]
    ring_nf
  · simp

lemma tendsto_cutoff_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun A : ℝ => 1 / c ^ 2 - Real.exp (-c * A) * (A / c + 1 / c ^ 2))
      atTop (nhds (1 / c ^ 2)) := by
  have h := (tendsto_exp_neg_mul_one_add_mul c hc).div_const (c ^ 2)
  have h0 : Tendsto (fun A : ℝ => Real.exp (-c * A) * (1 + c * A) / c ^ 2)
      atTop (nhds 0) := by simpa using h
  have hsub := (tendsto_const_nhds (x := 1 / c ^ 2) (f := atTop (α := ℝ))).sub h0
  convert hsub using 1
  · ext A
    field_simp [hc.ne']
    ring_nf
  · simp

lemma tendsto_sum_range_floor_mul_sqrt (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ =>
      (∑ m ∈ range (⌊A * Real.sqrt (n : ℝ)⌋₊ + 1),
        (m : ℝ) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ m) / (n : ℝ))
      atTop (nhds ((1 - Real.exp (-c * A) * (1 + c * A)) / c ^ 2)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_sum_range_floor_mul_exp_neg_div c A hc hA).comp hs
  have heq : (fun n : ℕ =>
      (∑ m ∈ range (⌊A * Real.sqrt (n : ℝ)⌋₊ + 1),
        (m : ℝ) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ m) / (n : ℝ)) =ᶠ[atTop]
      (fun n => (∑ m ∈ range (⌊A * Real.sqrt (n : ℝ)⌋₊ + 1),
        (m : ℝ) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ m) /
          (Real.sqrt (n : ℝ)) ^ 2) := by
    filter_upwards with n
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have h' := h.congr' heq.symm
  convert h' using 1
  field_simp [hc.ne']
  ring_nf

end HardyRamanujan
