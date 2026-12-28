/-
Arbitrary polynomial moments of the squared-Bessel law.

The far-order factorial tail gives absolute summability of every fixed
polynomial moment.  This is used later to justify Fourier/Fubini interchanges
for the independent difference of two squared-Bessel random variables.
-/
import BesselSquareLaw
import BesselFarTail

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Every fixed natural-power moment of `J_n(x)^2` is summable. -/
theorem summable_natCast_pow_mul_besselJ_sq (m : ℕ) (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ m * besselJ n x ^ 2) := by
  let N : ℕ := Nat.ceil (2 * ‖x‖) + 1
  let c : ℝ := 2 * besselFarTailConst
  have hc : 0 < c := by positivity [besselFarTailConst_pos]
  have htail : Summable (fun n : ℕ => ((n + N : ℕ) : ℝ) ^ m *
      besselJ (n + N) x ^ 2) := by
    apply Summable.of_norm_bounded
      (g := fun n : ℕ => ((n + N : ℕ) : ℝ) ^ m *
        Real.exp (-c * ((n + N : ℕ) : ℝ)))
    · have hg := (summable_nat_add_iff N).2
        (Real.summable_pow_mul_exp_neg_nat_mul m hc)
      simpa only [Nat.cast_add] using hg
    · intro n
      have hfar : 4 * (‖x‖ / 2) ≤ ((n + N : ℕ) : ℝ) := by
        have hN : 2 * ‖x‖ ≤ (Nat.ceil (2 * ‖x‖) : ℝ) := Nat.le_ceil _
        have hN' : 2 * ‖x‖ ≤ (N : ℝ) := by
          exact hN.trans (by exact_mod_cast Nat.le_add_right (Nat.ceil (2 * ‖x‖)) 1)
        have hnN : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left N n
        calc
          4 * (‖x‖ / 2) = 2 * ‖x‖ := by ring
          _ ≤ ((n + N : ℕ) : ℝ) := hN'.trans hnN
      have hJ := norm_besselJ_le_far (n + N) x (by dsimp [N]; omega) hfar
      have hnonneg : 0 ≤ ‖besselJ (n + N) x‖ := norm_nonneg _
      have hJsq : ‖besselJ (n + N) x‖ ^ 2 ≤
          Real.exp (-besselFarTailConst * ((n + N : ℕ) : ℝ)) ^ 2 :=
        (sq_le_sq₀ hnonneg (Real.exp_pos _).le).2 hJ
      have hpow : Real.exp (-besselFarTailConst * ((n + N : ℕ) : ℝ)) ^ 2 =
          Real.exp (-c * ((n + N : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [c]
        ring
      simp only [Real.norm_eq_abs, sq_abs] at hJsq
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hpow]
      exact mul_le_mul_of_nonneg_left hJsq (by positivity)
  exact (summable_nat_add_iff N).1 htail

/-- Every fixed integer-power moment of `J_z(x)^2` is summable. -/
theorem summable_intCast_pow_mul_besselJZ_sq (m : ℕ) (x : ℝ) :
    Summable (fun z : ℤ => (z : ℝ) ^ m * besselJZ z x ^ 2) := by
  apply summable_int_iff_summable_nat_and_neg.2
  constructor
  · exact summable_natCast_pow_mul_besselJ_sq m x
  · apply Summable.of_norm_bounded
      (g := fun n : ℕ => (n : ℝ) ^ m * besselJ n x ^ 2)
      (summable_natCast_pow_mul_besselJ_sq m x)
    · intro n
      rw [besselJZ_neg_natCast]
      simp only [norm_mul, norm_pow, Int.cast_neg, Int.cast_natCast, norm_neg,
        Real.norm_natCast, norm_one, one_pow, one_mul, Real.norm_eq_abs, sq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
      exact le_rfl

/-- The cube moment used in the logarithmic Fourier interchange. -/
theorem summable_intCast_cube_mul_besselJZ_sq (x : ℝ) :
    Summable (fun z : ℤ => (z : ℝ) ^ 3 * besselJZ z x ^ 2) :=
  summable_intCast_pow_mul_besselJZ_sq 3 x

end LargestTypicalDegrees
