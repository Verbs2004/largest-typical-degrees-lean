/-
Uniform all-order Bessel bound on the paper's augmented edge-distance scale.

The proof assembles the accepted Airy-window and small-below-edge estimates
with the new above-edge and far-below-edge regimes.
-/
import BesselAboveEdge
import BesselBelowEdgeFar
import BesselFourthRootAlgebra

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The four regime constants, collected without numerical rounding. -/
noncomputable def besselUniformBaseConst : ℝ :=
  max 1 (max ((5 + 4 * Real.sqrt Real.pi) / Real.pi)
    (max (((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi)
      (max belowEdgeFarConst (8 / Real.pi))))

/-- Uniform constant after the augmented-scale comparison. -/
noncomputable def besselUniformConst : ℝ := 4 * besselUniformBaseConst

lemma besselUniformBaseConst_pos : 0 < besselUniformBaseConst := by
  unfold besselUniformBaseConst
  have h : (0 : ℝ) < 1 := zero_lt_one
  exact h.trans_le (le_max_left _ _)

lemma besselUniformConst_pos : 0 < besselUniformConst := by
  unfold besselUniformConst
  exact mul_pos (by norm_num) besselUniformBaseConst_pos

lemma edgeConst_le_besselUniformBaseConst :
    (5 + 4 * Real.sqrt Real.pi) / Real.pi ≤ besselUniformBaseConst := by
  unfold besselUniformBaseConst
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma belowConst_le_besselUniformBaseConst :
    ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi ≤
      besselUniformBaseConst := by
  unfold besselUniformBaseConst
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma farConst_le_besselUniformBaseConst :
    belowEdgeFarConst ≤ besselUniformBaseConst := by
  unfold besselUniformBaseConst
  exact (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)

lemma aboveConst_le_besselUniformBaseConst :
    8 / Real.pi ≤ besselUniformBaseConst := by
  unfold besselUniformBaseConst
  exact ((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))

lemma two_mul_le_besselUniformConst {C : ℝ}
    (hC : C ≤ besselUniformBaseConst) :
    2 * C ≤ besselUniformConst := by
  have h0 := besselUniformBaseConst_pos.le
  unfold besselUniformConst
  nlinarith

/-- Uniform estimate for nonnegative orders.  The denominator is literally
`√√(t*d_i)`, where `d_i = t^(1/3) + |i-2t|`. -/
theorem norm_besselJZ_two_mul_le_uniform_nonneg_order (i : ℤ) {t : ℝ}
    (ht : 1 ≤ t) (hi0 : 0 ≤ (i : ℝ)) :
    ‖besselJZ i (2 * t)‖ ≤ besselUniformConst /
      Real.sqrt (Real.sqrt
        (t * (t ^ (1 / 3 : ℝ) + |(i : ℝ) - 2 * t|))) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let u : ℝ := t ^ (1 / 3 : ℝ)
  let D : ℝ := |(i : ℝ) - 2 * t|
  have hu : 0 < u := Real.rpow_pos_of_pos ht0 _
  have hD : 0 ≤ D := abs_nonneg _
  have hs : 0 < u + D := add_pos_of_pos_of_nonneg hu hD
  change ‖besselJZ i (2 * t)‖ ≤ besselUniformConst /
    Real.sqrt (Real.sqrt (t * (u + D)))
  by_cases hedge : D ≤ u
  · have hEdge := norm_besselJZ_two_mul_le_of_order_ge i ht
      (by
        have hu1 : u ≤ t := by
          dsimp [u]
          calc
            t ^ (1 / 3 : ℝ) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
            _ = t := Real.rpow_one t
        have hlo := neg_le_of_abs_le hedge
        change |(i : ℝ) - 2 * t| ≤ u at hedge
        have hlo' : -u ≤ (i : ℝ) - 2 * t := neg_le_of_abs_le hedge
        nlinarith)
    have hEdge' : ‖besselJZ i (2 * t)‖ ≤
        ((5 + 4 * Real.sqrt Real.pi) / Real.pi) / u := by
      apply hEdge.trans_eq
      dsimp [u]
      rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num,
        Real.rpow_neg ht0.le]
      ring
    have hsu : u + D ≤ 2 * u := by dsimp [D] at hedge ⊢; linarith
    have hxy : t * (u + D) ≤ 2 * (t * u) := by
      have h := mul_le_mul_of_nonneg_left hsu ht0.le
      nlinarith
    have hcomp := div_sqrt_sqrt_le_two_div_sqrt_sqrt_of_le_two
      (C := (5 + 4 * Real.sqrt Real.pi) / Real.pi)
      (x := t * u) (y := t * (u + D)) (by positivity)
      (mul_pos ht0 hu) (mul_pos ht0 hs) hxy
    rw [sqrt_sqrt_mul_cube_root_rpow ht0] at hcomp
    exact hEdge'.trans (hcomp.trans
      (div_le_div_of_nonneg_right
        (two_mul_le_besselUniformConst edgeConst_le_besselUniformBaseConst) (by positivity)))
  · have hDu : u < D := lt_of_not_ge hedge
    have hD0 : 0 < D := hu.trans hDu
    have hu3 : u ^ 3 = t := cube_root_rpow_cube ht0
    have htD3 : t ≤ D ^ 3 := by
      rw [← hu3]
      exact (pow_le_pow_left₀ hu.le hDu.le 3)
    have hsD : u + D ≤ 2 * D := by linarith
    have hxy : t * (u + D) ≤ 2 * (t * D) := by
      have h := mul_le_mul_of_nonneg_left hsD ht0.le
      nlinarith
    by_cases hib : (i : ℝ) ≤ 2 * t
    · have hi : (i : ℝ) = 2 * t - D := by
        dsimp [D]
        rw [abs_of_nonpos (sub_nonpos.mpr hib)]
        ring
      by_cases hfar : t * (Real.pi / 8) ^ 2 ≤ D
      · have h := norm_besselJZ_two_mul_le_below_edge_far i ht hi hi0 hfar
          (by rw [hi] at hi0; linarith)
        have hcomp := div_sqrt_sqrt_le_two_div_sqrt_sqrt_of_le_two
          (C := belowEdgeFarConst) (x := t * D) (y := t * (u + D))
          (by
            unfold belowEdgeFarConst
            exact div_nonneg (mul_nonneg (by norm_num) belowEdgeFarPhaseConst_pos.le)
              Real.pi_pos.le)
          (mul_pos ht0 hD0) (mul_pos ht0 hs) hxy
        exact h.trans (hcomp.trans
          (div_le_div_of_nonneg_right
            (two_mul_le_besselUniformConst farConst_le_besselUniformBaseConst) (by positivity)))
      · have hdπ : D / t ≤ (Real.pi / 8) ^ 2 := by
          apply (div_le_iff₀ ht0).2
          have h := le_of_not_ge hfar
          nlinarith
        have h := norm_besselJZ_two_mul_le_below_edge_of_dist i ht hi hD0 hdπ hDu
        have hcomp := div_sqrt_sqrt_le_two_div_sqrt_sqrt_of_le_two
          (C := ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi)
          (x := t * D) (y := t * (u + D)) (by positivity)
          (mul_pos ht0 hD0) (mul_pos ht0 hs) hxy
        exact h.trans (hcomp.trans
          (div_le_div_of_nonneg_right
            (two_mul_le_besselUniformConst belowConst_le_besselUniformBaseConst) (by positivity)))
    · have hi : (i : ℝ) = 2 * t + D := by
        dsimp [D]
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hib))]
        ring
      have h := norm_besselJZ_two_mul_le_above_edge i ht0 hi hD0
      have hqD : Real.sqrt (Real.sqrt (t * D)) ≤ D :=
        sqrt_sqrt_mul_le_self_of_cube ht0.le hD0 htD3
      have h' : ‖besselJZ i (2 * t)‖ ≤
          (8 / Real.pi) / Real.sqrt (Real.sqrt (t * D)) := by
        calc
          ‖besselJZ i (2 * t)‖ ≤ 8 / (Real.pi * D) := h
          _ = (8 / Real.pi) / D := by ring
          _ ≤ (8 / Real.pi) / Real.sqrt (Real.sqrt (t * D)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hqD
      have hcomp := div_sqrt_sqrt_le_two_div_sqrt_sqrt_of_le_two
        (C := 8 / Real.pi) (x := t * D) (y := t * (u + D))
        (by positivity) (mul_pos ht0 hD0) (mul_pos ht0 hs) hxy
      exact h'.trans (hcomp.trans
        (div_le_div_of_nonneg_right
          (two_mul_le_besselUniformConst aboveConst_le_besselUniformBaseConst) (by positivity)))

/-- Uniform estimate at either Bessel edge, for every integer order. -/
theorem norm_besselJZ_two_mul_le_uniform (i : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    ‖besselJZ i (2 * t)‖ ≤ besselUniformConst /
      Real.sqrt (Real.sqrt
        (t * (t ^ (1 / 3 : ℝ) + |(|(i : ℝ)| - 2 * t)|))) := by
  by_cases hi : 0 ≤ (i : ℝ)
  · simpa only [abs_of_nonneg hi] using
      norm_besselJZ_two_mul_le_uniform_nonneg_order i ht hi
  · rw [← norm_besselJZ_neg i (2 * t)]
    have hi' : 0 ≤ ((-i : ℤ) : ℝ) := by
      push_cast
      linarith
    have h := norm_besselJZ_two_mul_le_uniform_nonneg_order (-i) ht hi'
    push_cast at h
    simpa only [abs_of_neg (lt_of_not_ge hi), neg_neg] using h

end LargestTypicalDegrees
