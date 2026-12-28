/-
Exact cosine coefficients of `|sin (u/2)|` on `[-π, π]`.
These are the scalar Fourier inputs in the Poissonized mean calculation.
-/
import SineInterval

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

open Real intervalIntegral

/-- The antiderivative of a nonzero-frequency sine on an arbitrary interval
starting at zero. -/
lemma integral_sin_linear_of_ne_zero (b c : ℝ) (hc : c ≠ 0) :
    (∫ u in (0 : ℝ)..b, Real.sin (c * u)) = (1 - Real.cos (c * b)) / c := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => Real.sin x) (a := (0 : ℝ)) (b := b) c
  simp only [smul_eq_mul, mul_zero, integral_sin, Real.cos_zero] at h
  apply (eq_div_iff hc).2
  linarith

/-- Product-to-sum formula with half-integer frequencies. -/
lemma sin_half_mul_cos_nat (u : ℝ) (h : ℕ) :
    Real.sin (u / 2) * Real.cos ((h : ℝ) * u) =
      (1 / 2 : ℝ) *
        (Real.sin (((h : ℝ) + 1 / 2) * u) -
          Real.sin (((h : ℝ) - 1 / 2) * u)) := by
  rw [show ((h : ℝ) + 1 / 2) * u = u / 2 + (h : ℝ) * u by ring,
    show ((h : ℝ) - 1 / 2) * u = (h : ℝ) * u - u / 2 by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- The integral on `[0,π]`, before doubling by evenness. -/
lemma integral_sin_half_mul_cos_nat (h : ℕ) :
    (∫ u in (0 : ℝ)..Real.pi,
      Real.sin (u / 2) * Real.cos ((h : ℝ) * u)) =
        -2 / (4 * (h : ℝ) ^ 2 - 1) := by
  have hp : ((h : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hm : ((h : ℝ) - 1 / 2) ≠ 0 := by
    by_cases hh : h = 0
    · subst h
      norm_num
    · have hh1 : (1 : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)
      linarith
  have hcosplus : Real.cos (((h : ℝ) + 1 / 2) * Real.pi) = 0 := by
    rw [show ((h : ℝ) + 1 / 2) * Real.pi =
      (h : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hcosminus : Real.cos (((h : ℝ) - 1 / 2) * Real.pi) = 0 := by
    rw [show ((h : ℝ) - 1 / 2) * Real.pi =
      (h : ℝ) * Real.pi - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]
  have hfp : IntervalIntegrable
      (fun u : ℝ => Real.sin (((h : ℝ) + 1 / 2) * u))
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun u : ℝ =>
      Real.sin (((h : ℝ) + 1 / 2) * u)).intervalIntegrable _ _
  have hfm : IntervalIntegrable
      (fun u : ℝ => Real.sin (((h : ℝ) - 1 / 2) * u))
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun u : ℝ =>
      Real.sin (((h : ℝ) - 1 / 2) * u)).intervalIntegrable _ _
  calc
    (∫ u in (0 : ℝ)..Real.pi,
      Real.sin (u / 2) * Real.cos ((h : ℝ) * u)) =
        (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..Real.pi,
          Real.sin (((h : ℝ) + 1 / 2) * u)) -
            ∫ u in (0 : ℝ)..Real.pi,
              Real.sin (((h : ℝ) - 1 / 2) * u)) := by
      rw [← integral_sub hfp hfm, ← integral_const_mul]
      apply integral_congr
      intro u hu
      exact sin_half_mul_cos_nat u h
    _ = (1 / 2 : ℝ) *
        ((1 - Real.cos (((h : ℝ) + 1 / 2) * Real.pi)) /
            ((h : ℝ) + 1 / 2) -
          (1 - Real.cos (((h : ℝ) - 1 / 2) * Real.pi)) /
            ((h : ℝ) - 1 / 2)) := by
      rw [integral_sin_linear_of_ne_zero _ _ hp,
        integral_sin_linear_of_ne_zero _ _ hm]
    _ = -2 / (4 * (h : ℝ) ^ 2 - 1) := by
      rw [hcosplus, hcosminus]
      have hd : 4 * (h : ℝ) ^ 2 - 1 ≠ 0 := by
        by_cases hh : h = 0
        · subst h
          norm_num
        · have hh1 : (1 : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)
          nlinarith [sq_nonneg ((h : ℝ) - 1)]
      have h2m : -1 + 2 * (h : ℝ) ≠ 0 := by
        intro hz
        apply hm
        linarith
      have hd' : -1 + 4 * (h : ℝ) ^ 2 ≠ 0 := by
        intro hz
        apply hd
        linarith
      have h2m' : -1 + (h : ℝ) * 2 ≠ 0 := by
        intro hz
        apply h2m
        linarith
      have hd'' : -1 + (h : ℝ) ^ 2 * 4 ≠ 0 := by
        intro hz
        apply hd'
        linarith
      have h2m0 : 2 * (h : ℝ) - 1 ≠ 0 := by
        intro hz
        apply hm
        linarith
      have hd0 : (h : ℝ) ^ 2 * 4 - 1 ≠ 0 := by
        intro hz
        apply hd
        linarith
      field_simp [hp, hm]
      field_simp [h2m0, hd0]
      ring

/-- An even continuous function has the usual doubled integral on a symmetric
interval.  The explicit integrability hypotheses make the lemma applicable
without any measure-theoretic side goals. -/
lemma integral_neg_pi_pi_of_even (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u)
    (hfleft : IntervalIntegrable f MeasureTheory.volume (-Real.pi) 0)
    (hfright : IntervalIntegrable f MeasureTheory.volume 0 Real.pi) :
    (∫ u in (-Real.pi)..Real.pi, f u) = 2 * ∫ u in (0 : ℝ)..Real.pi, f u := by
  have hleft : (∫ u in (-Real.pi)..0, f u) = ∫ u in (0 : ℝ)..Real.pi, f u := by
    calc
      (∫ u in (-Real.pi)..0, f u) = ∫ u in (-Real.pi)..0, f (-u) := by
        apply integral_congr
        intro u hu
        exact (heven u).symm
      _ = ∫ u in (0 : ℝ)..Real.pi, f u := by
        simpa using (intervalIntegral.integral_comp_neg
          (a := -Real.pi) (b := (0 : ℝ)) f)
  calc
    (∫ u in (-Real.pi)..Real.pi, f u) =
        (∫ u in (-Real.pi)..0, f u) + ∫ u in (0 : ℝ)..Real.pi, f u :=
      (integral_add_adjacent_intervals hfleft hfright).symm
    _ = 2 * ∫ u in (0 : ℝ)..Real.pi, f u := by rw [hleft]; ring

/-- Unnormalised cosine coefficient of `|sin(u/2)|` on `[-π,π]`. -/
lemma integral_abs_sin_half_mul_cos_nat (h : ℕ) :
    (∫ u in (-Real.pi)..Real.pi,
      |Real.sin (u / 2)| * Real.cos ((h : ℝ) * u)) =
        -4 / (4 * (h : ℝ) ^ 2 - 1) := by
  let f : ℝ → ℝ := fun u => |Real.sin (u / 2)| * Real.cos ((h : ℝ) * u)
  have heven : ∀ u, f (-u) = f u := by
    intro u
    dsimp [f]
    rw [show -u / 2 = -(u / 2) by ring, Real.sin_neg, abs_neg,
      show (h : ℝ) * (-u) = -((h : ℝ) * u) by ring, Real.cos_neg]
  have hfcont : Continuous f := by fun_prop
  have hdouble := integral_neg_pi_pi_of_even f heven
    (hfcont.intervalIntegrable _ _) (hfcont.intervalIntegrable _ _)
  change (∫ u in (-Real.pi)..Real.pi, f u) = _
  rw [hdouble]
  have habs : (∫ u in (0 : ℝ)..Real.pi, f u) =
      -2 / (4 * (h : ℝ) ^ 2 - 1) := by
    rw [← integral_sin_half_mul_cos_nat h]
    apply integral_congr
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    have hu0 : 0 ≤ u := hu.1
    have huπ : u ≤ Real.pi := hu.2
    dsimp [f]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith))]
  rw [habs]
  ring

/-- The normalized cosine coefficient used in Step 2 of the Poissonized mean
proof. -/
noncomputable def absSineFourierCoeff (h : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
    |Real.sin (u / 2)| * Real.cos ((h : ℝ) * u)

/-- Exact evaluation: the coefficient is `-2 / (π * (4h² - 1))`. -/
theorem absSineFourierCoeff_eval (h : ℕ) :
    absSineFourierCoeff h = -2 / (Real.pi * (4 * (h : ℝ) ^ 2 - 1)) := by
  rw [absSineFourierCoeff, integral_abs_sin_half_mul_cos_nat]
  have hpi := Real.pi_ne_zero
  have hd : 4 * (h : ℝ) ^ 2 - 1 ≠ 0 := by
    by_cases hh : h = 0
    · subst h
      norm_num
    · have hh1 : (1 : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)
      nlinarith [sq_nonneg ((h : ℝ) - 1)]
  field_simp [hpi, hd]
  <;> ring

end LargestTypicalDegrees.PoissonMean
