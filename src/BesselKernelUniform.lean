/-
Pointwise uniform majorant for the squared BOO Bessel kernel.

This is the kernel-level consequence of the all-order unweighted and weighted
crossing estimates.  Its two terms are exactly those used in the interval
crossing proof.
-/
import BesselKernelPrime
import BesselUniformDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma bessel_sqrt_mul_pair {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (t * x) * Real.sqrt (t * y) = t * Real.sqrt (x * y) := by
  rw [Real.sqrt_mul ht.le, Real.sqrt_mul ht.le, Real.sqrt_mul hx.le]
  calc
    Real.sqrt t * Real.sqrt x * (Real.sqrt t * Real.sqrt y) =
        (Real.sqrt t) ^ 2 * (Real.sqrt x * Real.sqrt y) := by ring
    _ = t * (Real.sqrt x * Real.sqrt y) := by rw [Real.sq_sqrt ht.le]

lemma bessel_cross_sq_factor {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    t ^ 2 * (Real.sqrt (x / t) / t) / Real.sqrt (t * y) = Real.sqrt (x / y) := by
  rw [Real.sqrt_div hx.le, Real.sqrt_mul ht.le, Real.sqrt_div' x hy.le]
  have hst := (Real.sqrt_pos.mpr ht).ne'
  have hsy := (Real.sqrt_pos.mpr hy).ne'
  field_simp [ht.ne', hst, hsy]
  exact (Real.sq_sqrt ht.le).symm

/-- Diagonal coefficient in the squared-kernel majorant. -/
noncomputable def besselKernelDiagonalConst : ℝ :=
  3 * besselUniformConst ^ 4 / 4

/-- Weighted crossing coefficient in the squared-kernel majorant. -/
noncomputable def besselKernelCrossConst : ℝ :=
  3 * besselDerivativeUniformConst ^ 2 * besselUniformConst ^ 2

/-- **Pointwise squared BOO-kernel bound.**  Here `d_i` is
`besselEdgeScale i t`; no bulk or distance restriction is imposed. -/
theorem besselProjection_sq_le_uniform {i j : ℤ} (hij : i ≠ j) {t : ℝ}
    (ht : 27 ≤ t) :
    besselProjection i j t ^ 2 ≤
      besselKernelDiagonalConst /
          (t * Real.sqrt (besselEdgeScale i t * besselEdgeScale j t)) +
        besselKernelCrossConst *
          (Real.sqrt (besselEdgeScale i t / besselEdgeScale j t) +
            Real.sqrt (besselEdgeScale j t / besselEdgeScale i t)) /
          ((i : ℝ) - (j : ℝ)) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hr : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  let di := besselEdgeScale i t
  let dj := besselEdgeScale j t
  have hdi : 0 < di := besselEdgeScale_pos i ht0
  have hdj : 0 < dj := besselEdgeScale_pos j ht0
  let C := besselUniformConst
  let K := besselDerivativeUniformConst
  have hC : 0 < C := besselUniformConst_pos
  have hK : 0 < K := besselDerivativeUniformConst_pos
  have hJi := norm_besselJZ_two_mul_le_uniform i (by linarith : 1 ≤ t)
  have hJj := norm_besselJZ_two_mul_le_uniform j (by linarith : 1 ≤ t)
  change ‖besselJZ i (2 * t)‖ ≤ C / Real.sqrt (Real.sqrt (t * di)) at hJi
  change ‖besselJZ j (2 * t)‖ ≤ C / Real.sqrt (Real.sqrt (t * dj)) at hJj
  have hJiSq : ‖besselJZ i (2 * t)‖ ^ 2 ≤ C ^ 2 / Real.sqrt (t * di) := by
    calc
      ‖besselJZ i (2 * t)‖ ^ 2 ≤ (C / Real.sqrt (Real.sqrt (t * di))) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hJi
      _ = C ^ 2 / Real.sqrt (t * di) := by
        rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg (t * di))]
  have hJjSq : ‖besselJZ j (2 * t)‖ ^ 2 ≤ C ^ 2 / Real.sqrt (t * dj) := by
    calc
      ‖besselJZ j (2 * t)‖ ^ 2 ≤ (C / Real.sqrt (Real.sqrt (t * dj))) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hJj
      _ = C ^ 2 / Real.sqrt (t * dj) := by
        rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg (t * dj))]
  have hPi := norm_besselPrimeZ_two_mul_le_uniform_rpow i ht
  have hPj := norm_besselPrimeZ_two_mul_le_uniform_rpow j ht
  change ‖besselPrimeZ i (2 * t)‖ ≤
    K * (t ^ (-3 / 4 : ℝ) * di ^ (1 / 4 : ℝ)) at hPi
  change ‖besselPrimeZ j (2 * t)‖ ≤
    K * (t ^ (-3 / 4 : ℝ) * dj ^ (1 / 4 : ℝ)) at hPj
  rw [← besselDerivativeScale_eq_rpow ht0 hdi] at hPi
  rw [← besselDerivativeScale_eq_rpow ht0 hdj] at hPj
  have hPiSq : ‖besselPrimeZ i (2 * t)‖ ^ 2 ≤
      K ^ 2 * (Real.sqrt (di / t) / t) := by
    calc
      ‖besselPrimeZ i (2 * t)‖ ^ 2 ≤
          (K * (Real.sqrt (Real.sqrt (di / t)) / Real.sqrt t)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hPi
      _ = K ^ 2 * (Real.sqrt (di / t) / t) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg (di / t)),
          Real.sq_sqrt ht0.le]
  have hPjSq : ‖besselPrimeZ j (2 * t)‖ ^ 2 ≤
      K ^ 2 * (Real.sqrt (dj / t) / t) := by
    calc
      ‖besselPrimeZ j (2 * t)‖ ^ 2 ≤
          (K * (Real.sqrt (Real.sqrt (dj / t)) / Real.sqrt t)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hPj
      _ = K ^ 2 * (Real.sqrt (dj / t) / t) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg (dj / t)),
          Real.sq_sqrt ht0.le]
  let A : ℝ := (1 / 2 : ℝ) * ‖besselJZ i (2 * t)‖ * ‖besselJZ j (2 * t)‖
  let B : ℝ := (t / ‖(i : ℝ) - (j : ℝ)‖) *
    (‖besselPrimeZ i (2 * t)‖ * ‖besselJZ j (2 * t)‖)
  let E : ℝ := (t / ‖(i : ℝ) - (j : ℝ)‖) *
    (‖besselJZ i (2 * t)‖ * ‖besselPrimeZ j (2 * t)‖)
  have hnorm : ‖besselProjection i j t‖ ≤ A + B + E := by
    rw [besselProjection_eq_prime hij ht0.ne']
    calc
      ‖-(1 / 2 : ℝ) * besselJZ i (2 * t) * besselJZ j (2 * t) +
          t * (besselPrimeZ i (2 * t) * besselJZ j (2 * t) -
            besselJZ i (2 * t) * besselPrimeZ j (2 * t)) / ((i : ℝ) - (j : ℝ))‖ ≤
          ‖-(1 / 2 : ℝ) * besselJZ i (2 * t) * besselJZ j (2 * t)‖ +
          ‖t * (besselPrimeZ i (2 * t) * besselJZ j (2 * t) -
            besselJZ i (2 * t) * besselPrimeZ j (2 * t)) / ((i : ℝ) - (j : ℝ))‖ :=
        norm_add_le _ _
      _ ≤ A + B + E := by
        have hA : ‖-(1 / 2 : ℝ) * besselJZ i (2 * t) * besselJZ j (2 * t)‖ = A := by
          simp [A, norm_mul, Real.norm_eq_abs]
        have hB : ‖t * (besselPrimeZ i (2 * t) * besselJZ j (2 * t) -
            besselJZ i (2 * t) * besselPrimeZ j (2 * t)) / ((i : ℝ) - (j : ℝ))‖ ≤
            B + E := by
          rw [norm_div, norm_mul, Real.norm_of_nonneg ht0.le]
          have htri := norm_sub_le
            (besselPrimeZ i (2 * t) * besselJZ j (2 * t))
            (besselJZ i (2 * t) * besselPrimeZ j (2 * t))
          rw [norm_mul, norm_mul] at htri
          dsimp [B, E]
          have hr0 : 0 < ‖(i : ℝ) - (j : ℝ)‖ := norm_pos_iff.mpr hr
          calc
            t * ‖besselPrimeZ i (2 * t) * besselJZ j (2 * t) -
                besselJZ i (2 * t) * besselPrimeZ j (2 * t)‖ / ‖(i : ℝ) - (j : ℝ)‖ ≤
                (t * (‖besselPrimeZ i (2 * t)‖ * ‖besselJZ j (2 * t)‖ +
                  ‖besselJZ i (2 * t)‖ * ‖besselPrimeZ j (2 * t)‖)) /
                  ‖(i : ℝ) - (j : ℝ)‖ := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left htri ht0.le) hr0.le
            _ = t / ‖(i : ℝ) - (j : ℝ)‖ *
                (‖besselPrimeZ i (2 * t)‖ * ‖besselJZ j (2 * t)‖) +
                t / ‖(i : ℝ) - (j : ℝ)‖ *
                (‖besselJZ i (2 * t)‖ * ‖besselPrimeZ j (2 * t)‖) := by
              field_simp [norm_ne_zero_iff.mpr hr]
              <;> ring
        rw [hA]
        simpa only [add_assoc] using add_le_add (le_refl A) hB
  have hsq : besselProjection i j t ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + E ^ 2) := by
    have hnonneg : 0 ≤ A + B + E := by dsimp [A, B, E]; positivity
    have h := (sq_le_sq₀ (norm_nonneg _) hnonneg).2 hnorm
    rw [Real.norm_eq_abs, sq_abs] at h
    apply h.trans
    nlinarith [sq_nonneg (A - B), sq_nonneg (A - E), sq_nonneg (B - E)]
  have hA : A ^ 2 ≤ (C ^ 4 / 4) / (t * Real.sqrt (di * dj)) := by
    have hmul := mul_le_mul hJiSq hJjSq (sq_nonneg _) (by positivity)
    calc
      A ^ 2 = (1 / 4 : ℝ) * (‖besselJZ i (2 * t)‖ ^ 2 * ‖besselJZ j (2 * t)‖ ^ 2) := by
        dsimp [A]
        ring
      _ ≤ (1 / 4 : ℝ) * ((C ^ 2 / Real.sqrt (t * di)) * (C ^ 2 / Real.sqrt (t * dj))) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (C ^ 4 / 4) / (Real.sqrt (t * di) * Real.sqrt (t * dj)) := by ring
      _ = (C ^ 4 / 4) / (t * Real.sqrt (di * dj)) := by
        rw [bessel_sqrt_mul_pair ht0 hdi hdj]
  have hB : B ^ 2 ≤ (K ^ 2 * C ^ 2) * Real.sqrt (di / dj) /
      ((i : ℝ) - (j : ℝ)) ^ 2 := by
    have hmul := mul_le_mul hPiSq hJjSq (sq_nonneg _) (by positivity)
    calc
      B ^ 2 = (t ^ 2 / ((i : ℝ) - (j : ℝ)) ^ 2) *
          (‖besselPrimeZ i (2 * t)‖ ^ 2 * ‖besselJZ j (2 * t)‖ ^ 2) := by
        have hrnorm : ‖(i : ℝ) - (j : ℝ)‖ ^ 2 = ((i : ℝ) - (j : ℝ)) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
        dsimp only [B]
        rw [mul_pow, div_pow, hrnorm]
        ring
      _ ≤ (t ^ 2 / ((i : ℝ) - (j : ℝ)) ^ 2) *
          ((K ^ 2 * (Real.sqrt (di / t) / t)) * (C ^ 2 / Real.sqrt (t * dj))) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (K ^ 2 * C ^ 2) / ((i : ℝ) - (j : ℝ)) ^ 2 *
          (t ^ 2 * (Real.sqrt (di / t) / t) / Real.sqrt (t * dj)) := by ring
      _ = (K ^ 2 * C ^ 2) * Real.sqrt (di / dj) / ((i : ℝ) - (j : ℝ)) ^ 2 := by
        rw [bessel_cross_sq_factor ht0 hdi hdj]
        ring
  have hE : E ^ 2 ≤ (K ^ 2 * C ^ 2) * Real.sqrt (dj / di) /
      ((i : ℝ) - (j : ℝ)) ^ 2 := by
    have hmul := mul_le_mul hJiSq hPjSq (sq_nonneg _) (by positivity)
    calc
      E ^ 2 = (t ^ 2 / ((i : ℝ) - (j : ℝ)) ^ 2) *
          (‖besselJZ i (2 * t)‖ ^ 2 * ‖besselPrimeZ j (2 * t)‖ ^ 2) := by
        have hrnorm : ‖(i : ℝ) - (j : ℝ)‖ ^ 2 = ((i : ℝ) - (j : ℝ)) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
        dsimp only [E]
        rw [mul_pow, div_pow, hrnorm]
        ring
      _ ≤ (t ^ 2 / ((i : ℝ) - (j : ℝ)) ^ 2) *
          ((C ^ 2 / Real.sqrt (t * di)) * (K ^ 2 * (Real.sqrt (dj / t) / t))) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (K ^ 2 * C ^ 2) / ((i : ℝ) - (j : ℝ)) ^ 2 *
          (t ^ 2 * (Real.sqrt (dj / t) / t) / Real.sqrt (t * di)) := by ring
      _ = (K ^ 2 * C ^ 2) * Real.sqrt (dj / di) / ((i : ℝ) - (j : ℝ)) ^ 2 := by
        rw [bessel_cross_sq_factor ht0 hdj hdi]
        ring
  apply hsq.trans
  have hsum := add_le_add (add_le_add hA hB) hE
  have h3 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3)
  apply h3.trans_eq
  dsimp [besselKernelDiagonalConst, besselKernelCrossConst, C, K]
  ring

end LargestTypicalDegrees
