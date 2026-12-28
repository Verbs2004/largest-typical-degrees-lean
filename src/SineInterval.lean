/-
Exact finite Fourier calculations for the discrete sine interval variance.
This module is independent of the probabilistic definition of a determinantal
point process: its input is the explicit sine-kernel covariance formula.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open Real intervalIntegral

/-- The elementary scaled-sine integral, in the form used by the discrete
sine calculation. -/
theorem integral_sin_mul_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (∫ p in (0 : ℝ)..1, Real.sin (c * p)) = (1 - Real.cos c) / c := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => Real.sin x) (a := (0 : ℝ)) (b := (1 : ℝ)) c
  simp only [smul_eq_mul, mul_zero, mul_one, integral_sin, Real.cos_zero] at h
  apply (eq_div_iff hc).2
  linarith

/-- Odd-frequency sine integrates to twice the reciprocal frequency on `[0,1]`. -/
theorem integral_sin_odd_frequency (j : ℕ) :
    (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p)) =
      2 / (Real.pi * (2 * (j : ℝ) + 1)) := by
  have hc : Real.pi * (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  rw [integral_sin_mul_of_ne_zero hc]
  have hcos : Real.cos (Real.pi * (2 * (j : ℝ) + 1)) = -1 := by
    rw [show Real.pi * (2 * (j : ℝ) + 1) = ((2 * j + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_nat_mul_pi]
    exact Odd.neg_one_pow ⟨j, rfl⟩
  rw [hcos]
  ring

/-- Product-to-sum identity behind the off-diagonal sine covariance integral. -/
theorem sine_covariance_trig_identity (p : ℝ) (j : ℕ) :
    2 * Real.sin (Real.pi * p * j) ^ 2 * Real.sin (Real.pi * p) =
      Real.sin (Real.pi * p) -
        (1 / 2 : ℝ) * Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p) +
        (1 / 2 : ℝ) * Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p) := by
  rw [show Real.pi * (2 * (j : ℝ) + 1) * p =
      2 * (Real.pi * p * j) + Real.pi * p by ring,
    show Real.pi * (2 * (j : ℝ) - 1) * p =
      2 * (Real.pi * p * j) - Real.pi * p by ring,
    Real.sin_add, Real.sin_sub, Real.cos_two_mul_eq_one_sub]
  ring

/-- The exact integral of one off-diagonal sine-kernel covariance factor. -/
theorem integral_sin_mul_sin_sq (j : ℕ) (hj : 0 < j) :
    (∫ p in (0 : ℝ)..1,
      Real.sin (Real.pi * p) * Real.sin (Real.pi * p * j) ^ 2) =
      4 * (j : ℝ) ^ 2 / (Real.pi * (4 * (j : ℝ) ^ 2 - 1)) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hmain := integral_sin_odd_frequency j
  have hprev := integral_sin_odd_frequency (j - 1)
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj))]
    norm_num
  rw [hcast] at hprev
  have hprev' : (∫ p in (0 : ℝ)..1,
      Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p)) =
      2 / (Real.pi * (2 * (j : ℝ) - 1)) := by
    convert hprev using 1 <;> ring
  have hbase : (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p)) = 2 / Real.pi := by
    convert integral_sin_odd_frequency 0 using 1 <;> norm_num
  have hf0 : IntervalIntegrable (fun p : ℝ => Real.sin (Real.pi * p))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun p : ℝ => Real.sin (Real.pi * p)).intervalIntegrable _ _
  have hfplus : IntervalIntegrable
      (fun p : ℝ => Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun p : ℝ =>
      Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p)).intervalIntegrable _ _
  have hfminus : IntervalIntegrable
      (fun p : ℝ => Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun p : ℝ =>
      Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p)).intervalIntegrable _ _
  have hInt : (∫ p in (0 : ℝ)..1,
      2 * Real.sin (Real.pi * p * j) ^ 2 * Real.sin (Real.pi * p)) =
      2 / Real.pi - (1 / 2 : ℝ) * (2 / (Real.pi * (2 * (j : ℝ) + 1))) +
        (1 / 2 : ℝ) * (2 / (Real.pi * (2 * (j : ℝ) - 1))) := by
    calc
      (∫ p in (0 : ℝ)..1,
          2 * Real.sin (Real.pi * p * j) ^ 2 * Real.sin (Real.pi * p)) =
          ∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) -
            (1 / 2 : ℝ) * Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p) +
            (1 / 2 : ℝ) * Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p) := by
              apply integral_congr
              intro p _
              exact sine_covariance_trig_identity p j
      _ = (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p)) -
            (1 / 2 : ℝ) * (∫ p in (0 : ℝ)..1,
              Real.sin (Real.pi * (2 * (j : ℝ) + 1) * p)) +
            (1 / 2 : ℝ) * (∫ p in (0 : ℝ)..1,
              Real.sin (Real.pi * (2 * (j : ℝ) - 1) * p)) := by
              rw [integral_add (hf0.sub (hfplus.const_mul _)) (hfminus.const_mul _),
                integral_sub hf0 (hfplus.const_mul _), integral_const_mul,
                integral_const_mul]
      _ = _ := by rw [hbase, hmain, hprev']
  have hcomm : (∫ p in (0 : ℝ)..1,
      2 * Real.sin (Real.pi * p * j) ^ 2 * Real.sin (Real.pi * p)) =
      2 * ∫ p in (0 : ℝ)..1,
        Real.sin (Real.pi * p) * Real.sin (Real.pi * p * j) ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr
    intro p _
    ring
  rw [hcomm] at hInt
  have hpi := Real.pi_ne_zero
  have hlo : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
  have hhi : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hden : 4 * (j : ℝ) ^ 2 - 1 ≠ 0 := by
    rw [show 4 * (j : ℝ) ^ 2 - 1 =
      (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1) by ring]
    exact mul_ne_zero hlo hhi
  have hden' : -1 + (j : ℝ) ^ 2 * 4 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  apply (mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [hInt]
  field_simp [hpi, hlo, hhi, hden]
  ring_nf
  field_simp [hden']
  ring

/-- The diagonal covariance contributes `4 / π^3` before multiplication by
`2 * π` in the arcsine change of variables. -/
theorem integral_diagonal_sine :
    (∫ p in (0 : ℝ)..1, p * (1 - p) * Real.sin (Real.pi * p)) =
      4 / Real.pi ^ 3 := by
  let F : ℝ → ℝ := fun p =>
    (p ^ 2 - p) * Real.cos (Real.pi * p) / Real.pi +
      (1 - 2 * p) * Real.sin (Real.pi * p) / Real.pi ^ 2 -
      2 * Real.cos (Real.pi * p) / Real.pi ^ 3
  have hderiv (p : ℝ) : HasDerivAt F (p * (1 - p) * Real.sin (Real.pi * p)) p := by
    have hlin : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi p := by
      simpa only [mul_one] using! (hasDerivAt_id p).const_mul Real.pi
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x))
        (-Real.sin (Real.pi * p) * Real.pi) p := by
      simpa only [Function.comp_apply] using!
        (Real.hasDerivAt_cos (Real.pi * p)).comp p hlin
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x))
        (Real.cos (Real.pi * p) * Real.pi) p := by
      simpa only [Function.comp_apply] using!
        (Real.hasDerivAt_sin (Real.pi * p)).comp p hlin
    have hp1 : HasDerivAt (fun x : ℝ => x ^ 2 - x) (2 * p - 1) p := by
      convert! ((hasDerivAt_id p).pow 2).sub (hasDerivAt_id p) using 1
      all_goals simp [id]
    have hp2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2 : ℝ) p := by
      convert! (hasDerivAt_const p (1 : ℝ)).sub ((hasDerivAt_id p).const_mul 2) using 1
      all_goals ring
    have h1 := (hp1.mul hcos).div_const Real.pi
    have h2 := (hp2.mul hsin).div_const (Real.pi ^ 2)
    have h3 := (hcos.const_mul 2).div_const (Real.pi ^ 3)
    dsimp [F]
    convert! h1.add h2 |>.sub h3 using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ)) (f := F)
    (fun p _ => hderiv p)
    ((by fun_prop : Continuous fun p : ℝ =>
      p * (1 - p) * Real.sin (Real.pi * p)).intervalIntegrable _ _)
  dsimp [F] at hInt
  rw [hInt]
  simp [Real.sin_pi, Real.cos_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-- The integrated diagonal covariance after the arcsine change of variables. -/
theorem integral_weighted_diagonal :
    2 * Real.pi * (∫ p in (0 : ℝ)..1,
      Real.sin (Real.pi * p) * (p * (1 - p))) = 8 / Real.pi ^ 2 := by
  have heq : (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * (p * (1 - p))) =
      ∫ p in (0 : ℝ)..1, p * (1 - p) * Real.sin (Real.pi * p) := by
    apply integral_congr
    intro p _
    ring
  rw [heq, integral_diagonal_sine]
  field_simp [Real.pi_ne_zero]
  ring

/-- Squared off-diagonal discrete sine covariance at lag `j + 1`, including
its normalizing factor. -/
noncomputable def sineOffDiagonalSq (p : ℝ) (j : ℕ) : ℝ :=
  Real.sin (Real.pi * p * (j + 1)) ^ 2 / (Real.pi ^ 2 * (j + 1 : ℝ) ^ 2)

/-- The gain in interval variance when the interval length grows from `h` to
`h + 1` in the discrete sine process of density `p`. -/
noncomputable def sineVarianceIncrement (p : ℝ) (h : ℕ) : ℝ :=
  p * (1 - p) - 2 * ∑ _j ∈ range h, sineOffDiagonalSq p _j

/-- Interval variance of the explicit stationary binary law whose diagonal
covariance is `p * (1 - p)` and whose lag-`j` covariance is the negative square
of the discrete sine kernel. -/
noncomputable def sineIntervalVariance (p : ℝ) (h : ℕ) : ℝ :=
  ∑ k ∈ range h, sineVarianceIncrement p k

theorem continuous_sineOffDiagonalSq (j : ℕ) :
    Continuous (fun p => sineOffDiagonalSq p j) := by
  unfold sineOffDiagonalSq
  fun_prop (disch := positivity)

theorem continuous_sineVarianceIncrement (h : ℕ) :
    Continuous (fun p => sineVarianceIncrement p h) := by
  unfold sineVarianceIncrement
  exact (by fun_prop : Continuous fun p : ℝ => p * (1 - p)).sub
    ((continuous_finsetSum (range h)
      (fun j _ => continuous_sineOffDiagonalSq j)).const_mul 2)

theorem continuous_sineIntervalVariance (h : ℕ) :
    Continuous (fun p => sineIntervalVariance p h) := by
  unfold sineIntervalVariance
  exact continuous_finsetSum (range h)
    (fun k _ => continuous_sineVarianceIncrement k)

@[simp] theorem sineIntervalVariance_zero (p : ℝ) : sineIntervalVariance p 0 = 0 := by
  simp [sineIntervalVariance]

theorem sineIntervalVariance_succ (p : ℝ) (h : ℕ) :
    sineIntervalVariance p (h + 1) =
      sineIntervalVariance p h + sineVarianceIncrement p h := by
  simp [sineIntervalVariance, sum_range_succ]

/-- The integrated off-diagonal covariance at lag `j + 1`, after the arcsine
change of variables. -/
theorem integral_weighted_offDiagonal (j : ℕ) :
    2 * Real.pi * (∫ p in (0 : ℝ)..1,
      Real.sin (Real.pi * p) * sineOffDiagonalSq p j) =
      8 / (Real.pi ^ 2 * (4 * (j + 1 : ℝ) ^ 2 - 1)) := by
  have hj : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  have hden : 4 * (j + 1 : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (j : ℝ)]
  have hInt := integral_sin_mul_sin_sq (j + 1) (Nat.succ_pos j)
  push_cast at hInt
  have heq : (∫ p in (0 : ℝ)..1,
      Real.sin (Real.pi * p) * sineOffDiagonalSq p j) =
      (1 / (Real.pi ^ 2 * (j + 1 : ℝ) ^ 2)) *
        ∫ p in (0 : ℝ)..1,
          Real.sin (Real.pi * p) * Real.sin (Real.pi * p * (j + 1)) ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr
    intro p _
    simp only [sineOffDiagonalSq]
    ring
  rw [heq, hInt]
  have hpi := Real.pi_ne_zero
  have hj2 : (j + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hj2, hden]
  ring_nf

/-- Summing the integrated off-diagonal contributions telescopes odd
reciprocals. -/
theorem sum_integrated_offDiagonal (h : ℕ) :
    (∑ j ∈ range h, 8 / (Real.pi ^ 2 * (4 * (j + 1 : ℝ) ^ 2 - 1))) =
      (4 / Real.pi ^ 2) * (1 - 1 / (2 * (h : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun j => 1 / (2 * (j : ℝ) + 1)
  have hterm (j : ℕ) :
      8 / (Real.pi ^ 2 * (4 * (j + 1 : ℝ) ^ 2 - 1)) =
        (4 / Real.pi ^ 2) * (f j - f (j + 1)) := by
    have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hden : 4 * (j + 1 : ℝ) ^ 2 - 1 ≠ 0 := by
      have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
      nlinarith [sq_nonneg (j : ℝ)]
    dsimp [f]
    push_cast
    field_simp [Real.pi_ne_zero, h1, h2, hden]
    ring_nf
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_range_sub']
  dsimp [f]
  norm_num

/-- Integrated covariance gain under the arcsine density change of variables. -/
noncomputable def integratedSineIncrement (h : ℕ) : ℝ :=
  2 * Real.pi * ∫ p in (0 : ℝ)..1,
    Real.sin (Real.pi * p) * sineVarianceIncrement p h

/-- Exact integrated form of the discrete sine interval-variance recurrence. -/
theorem integratedSineIncrement_eval (h : ℕ) :
    integratedSineIncrement h = 8 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) := by
  have hdiagInt : IntervalIntegrable
      (fun p : ℝ => Real.sin (Real.pi * p) * (p * (1 - p)))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun p : ℝ =>
      Real.sin (Real.pi * p) * (p * (1 - p))).intervalIntegrable _ _
  have hoffInt (j : ℕ) : IntervalIntegrable
      (fun p : ℝ => Real.sin (Real.pi * p) * sineOffDiagonalSq p j)
      MeasureTheory.volume 0 1 :=
    ((by fun_prop : Continuous fun p : ℝ => Real.sin (Real.pi * p)).mul
      (continuous_sineOffDiagonalSq j)).intervalIntegrable _ _
  have hsumInt : IntervalIntegrable
      (fun p : ℝ => 2 * ∑ j ∈ range h,
        Real.sin (Real.pi * p) * sineOffDiagonalSq p j)
      MeasureTheory.volume 0 1 :=
    ((continuous_finsetSum (range h) (fun j _ =>
      (by fun_prop : Continuous fun p : ℝ => Real.sin (Real.pi * p)).mul
        (continuous_sineOffDiagonalSq j))).const_mul 2).intervalIntegrable _ _
  have hsplit :
      (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * sineVarianceIncrement p h) =
        (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * (p * (1 - p))) -
          2 * ∑ j ∈ range h, ∫ p in (0 : ℝ)..1,
            Real.sin (Real.pi * p) * sineOffDiagonalSq p j := by
    calc
      (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * sineVarianceIncrement p h) =
          ∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * (p * (1 - p)) -
            2 * ∑ j ∈ range h,
              Real.sin (Real.pi * p) * sineOffDiagonalSq p j := by
        apply integral_congr
        intro p _
        have hsp : Real.sin (Real.pi * p) * (∑ j ∈ range h, sineOffDiagonalSq p j) =
            ∑ j ∈ range h, Real.sin (Real.pi * p) * sineOffDiagonalSq p j := by
          rw [Finset.mul_sum]
        simp only [sineVarianceIncrement]
        linear_combination -2 * hsp
      _ = (∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * (p * (1 - p))) -
            2 * (∫ p in (0 : ℝ)..1, ∑ j ∈ range h,
              Real.sin (Real.pi * p) * sineOffDiagonalSq p j) := by
        rw [integral_sub hdiagInt hsumInt, integral_const_mul]
      _ = _ := by rw [integral_finsetSum (fun j _ => hoffInt j)]
  have hsum :
      2 * Real.pi * (∑ j ∈ range h, ∫ p in (0 : ℝ)..1,
        Real.sin (Real.pi * p) * sineOffDiagonalSq p j) =
        ∑ j ∈ range h, 8 / (Real.pi ^ 2 * (4 * (j + 1 : ℝ) ^ 2 - 1)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    exact integral_weighted_offDiagonal j
  rw [integratedSineIncrement, hsplit]
  calc
    2 * Real.pi * ((∫ p in (0 : ℝ)..1, Real.sin (Real.pi * p) * (p * (1 - p))) -
        2 * ∑ j ∈ range h, ∫ p in (0 : ℝ)..1,
          Real.sin (Real.pi * p) * sineOffDiagonalSq p j) =
        (2 * Real.pi * ∫ p in (0 : ℝ)..1,
          Real.sin (Real.pi * p) * (p * (1 - p))) -
          2 * (2 * Real.pi * ∑ j ∈ range h, ∫ p in (0 : ℝ)..1,
            Real.sin (Real.pi * p) * sineOffDiagonalSq p j) := by ring
    _ = 8 / Real.pi ^ 2 - 2 * ∑ j ∈ range h,
          8 / (Real.pi ^ 2 * (4 * (j + 1 : ℝ) ^ 2 - 1)) := by
        rw [integral_weighted_diagonal, hsum]
    _ = 8 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) := by
        rw [sum_integrated_offDiagonal]
        have hh : 2 * (h : ℝ) + 1 ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hh]
        ring

/-- Integrated discrete sine interval variance under `x = 2 cos (π p)`;
the factor `2 * π * sin (π p)` is the absolute Jacobian. -/
noncomputable def integratedSineVariance (h : ℕ) : ℝ :=
  2 * Real.pi * ∫ p in (0 : ℝ)..1,
    Real.sin (Real.pi * p) * sineIntervalVariance p h

/-- Integration commutes with the finite covariance-increment sum. -/
theorem integratedSineVariance_eq_sum (h : ℕ) :
    integratedSineVariance h = ∑ k ∈ range h, integratedSineIncrement k := by
  have hInt (k : ℕ) : IntervalIntegrable
      (fun p : ℝ => Real.sin (Real.pi * p) * sineVarianceIncrement p k)
      MeasureTheory.volume 0 1 :=
    ((by fun_prop : Continuous fun p : ℝ => Real.sin (Real.pi * p)).mul
      (continuous_sineVarianceIncrement k)).intervalIntegrable _ _
  unfold integratedSineVariance sineIntervalVariance integratedSineIncrement
  calc
    2 * Real.pi * (∫ p in (0 : ℝ)..1,
        Real.sin (Real.pi * p) * ∑ k ∈ range h, sineVarianceIncrement p k) =
        2 * Real.pi * (∫ p in (0 : ℝ)..1, ∑ k ∈ range h,
          Real.sin (Real.pi * p) * sineVarianceIncrement p k) := by
      congr 1
      apply integral_congr
      intro p _
      change Real.sin (Real.pi * p) * (∑ k ∈ range h, sineVarianceIncrement p k) = _
      rw [Finset.mul_sum]
    _ = 2 * Real.pi * ∑ k ∈ range h, ∫ p in (0 : ℝ)..1,
          Real.sin (Real.pi * p) * sineVarianceIncrement p k := by
      rw [integral_finsetSum (fun k _ => hInt k)]
    _ = _ := by rw [Finset.mul_sum]

@[simp] theorem integratedSineVariance_zero : integratedSineVariance 0 = 0 := by
  rw [integratedSineVariance_eq_sum]
  simp

/-- **Discrete sine interval variance**, integrated over the arcsine bulk.
This is the exact formula for `S_h` in Lemma 5.1 of the paper. -/
theorem integratedSineVariance_eval (h : ℕ) :
    integratedSineVariance h =
      (8 / Real.pi ^ 2) * ∑ k ∈ range h, 1 / (2 * (k : ℝ) + 1) := by
  rw [integratedSineVariance_eq_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integratedSineIncrement_eval]
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hk]

theorem integratedSineVariance_succ (h : ℕ) :
    integratedSineVariance (h + 1) = integratedSineVariance h +
      8 / (Real.pi ^ 2 * (2 * (h : ℝ) + 1)) := by
  rw [integratedSineVariance_eq_sum, integratedSineVariance_eq_sum, sum_range_succ,
    integratedSineIncrement_eval]

/-- The same evaluation with summation indexed from `1` through `h`, exactly
as printed in the paper. -/
theorem integratedSineVariance_eval_Ico (h : ℕ) :
    integratedSineVariance h =
      (8 / Real.pi ^ 2) * ∑ k ∈ Finset.Ico 1 (h + 1), 1 / (2 * (k : ℝ) - 1) := by
  rw [integratedSineVariance_eval]
  congr 1
  induction h with
  | zero => simp
  | succ h ih =>
      rw [sum_range_succ, ih]
      have hIco : Finset.Ico 1 (h + 2) = insert (h + 1) (Finset.Ico 1 (h + 1)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco]
      have hnot : h + 1 ∉ Finset.Ico 1 (h + 1) := by simp
      rw [Finset.sum_insert hnot]
      push_cast
      ring

end LargestTypicalDegrees
