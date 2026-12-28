/-
Explicit Bernstein-form corollaries of the strong-Rayleigh total-count MGF
majorant. The constant `8` is deliberately non-optimal and is proved from
Taylor bounds already in Mathlib.
-/
import TotalCountPushforward

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

/-- A quadratic upper Taylor bound with a convenient explicit constant. -/
lemma exp_sub_one_sub_le_three_quarters_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 - u ≤ (3 / 4 : ℝ) * u ^ 2 := by
  have h := Real.exp_bound' hu0 hu1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

/-- The reflected quadratic exponential bound, valid up to `u = 1`. -/
lemma exp_neg_sub_one_add_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) - 1 + u ≤ u ^ 2 := by
  have hnonneg : 0 ≤ Real.exp (-u) - 1 + u := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have h := Real.abs_exp_sub_one_sub_id_le (x := -u) (by
    rw [abs_neg, abs_of_nonneg hu0]
    exact hu1)
  rw [show Real.exp (-u) - 1 - (-u) = Real.exp (-u) - 1 + u by ring,
    abs_of_nonneg hnonneg] at h
  simpa using h

section Exponents

variable {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)

local notation "d" => μ + ε
local notation "u" => ε / (4 * d)

include hμ hε in
lemma bernstein_parameter_mem_unitInterval : 0 ≤ u ∧ u ≤ 1 := by
  have hd : 0 < d := by linarith
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    nlinarith

include hμ hε in
lemma bernstein_upper_exponent_le :
    μ * (Real.exp u - 1 - u) - u * ε ≤ -ε ^ 2 / (8 * d) := by
  have hd : 0 < d := by linarith
  obtain ⟨hu0, hu1⟩ := bernstein_parameter_mem_unitInterval hμ hε
  have hratio : μ / d ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  have huε : 0 ≤ u * ε := mul_nonneg hu0 hε
  have hrel : μ * u ^ 2 = (μ / d) * ((u * ε) / 4) := by
    field_simp [hd.ne']
  have hμu : μ * u ^ 2 ≤ (u * ε) / 4 := by
    rw [hrel]
    have hfactor : 0 ≤ (u * ε) / 4 := by positivity
    simpa using mul_le_mul_of_nonneg_right hratio hfactor
  have hExp := mul_le_mul_of_nonneg_left
    (exp_sub_one_sub_le_three_quarters_sq hu0 hu1) hμ.le
  have hid : u * ε = ε ^ 2 / (4 * d) := by
    field_simp [hd.ne']
  have hid' : ε ^ 2 / (8 * d) = (u * ε) / 2 := by
    rw [hid]
    field_simp [hd.ne']
    ring
  rw [neg_div, hid']
  nlinarith

include hμ hε in
lemma bernstein_lower_exponent_le :
    μ * (Real.exp (-u) - 1 + u) - u * ε ≤ -ε ^ 2 / (8 * d) := by
  have hd : 0 < d := by linarith
  obtain ⟨hu0, hu1⟩ := bernstein_parameter_mem_unitInterval hμ hε
  have hratio : μ / d ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  have huε : 0 ≤ u * ε := mul_nonneg hu0 hε
  have hrel : μ * u ^ 2 = (μ / d) * ((u * ε) / 4) := by
    field_simp [hd.ne']
  have hμu : μ * u ^ 2 ≤ (u * ε) / 4 := by
    rw [hrel]
    have hfactor : 0 ≤ (u * ε) / 4 := by positivity
    simpa using mul_le_mul_of_nonneg_right hratio hfactor
  have hExp := mul_le_mul_of_nonneg_left (exp_neg_sub_one_add_le_sq hu0 hu1) hμ.le
  have hid : u * ε = ε ^ 2 / (4 * d) := by
    field_simp [hd.ne']
  have hid' : ε ^ 2 / (8 * d) = (u * ε) / 2 := by
    rw [hid]
    field_simp [hd.ne']
    ring
  rw [neg_div, hid']
  nlinarith

end Exponents

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Explicit upper Bernstein bound for a strong-Rayleigh total count with
positive mean. -/
theorem measureReal_totalCountPMF_ge_le_bernstein {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {n | ε ≤ (n : ℝ) - totalCountMean p} ≤
      Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  let u := ε / (4 * (totalCountMean p + ε))
  have hu : 0 ≤ u := (bernstein_parameter_mem_unitInterval hμ hε).1
  have h := measureReal_totalCountPMF_ge_le_exp hSR hu ε
  exact h.trans (Real.exp_le_exp.mpr (bernstein_upper_exponent_le hμ hε))

/-- Explicit lower Bernstein bound for a strong-Rayleigh total count with
positive mean. -/
theorem measureReal_totalCountPMF_le_bernstein {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {n | (n : ℝ) - totalCountMean p ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  let u := ε / (4 * (totalCountMean p + ε))
  have hu : 0 ≤ u := (bernstein_parameter_mem_unitInterval hμ hε).1
  have h := measureReal_totalCountPMF_le_exp hSR hu ε
  exact h.trans (Real.exp_le_exp.mpr (bernstein_lower_exponent_le hμ hε))

/-- Explicit two-sided Bernstein bound for a strong-Rayleigh total count. -/
theorem measureReal_abs_totalCountPMF_le_two_mul_bernstein {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {n | ε ≤ |(n : ℝ) - totalCountMean p|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  let u := ε / (4 * (totalCountMean p + ε))
  have hu : 0 ≤ u := (bernstein_parameter_mem_unitInterval hμ hε).1
  have h := measureReal_abs_totalCountPMF_le_exp hSR hu hε
  calc
    (totalCountPMF p).toMeasure.real {n | ε ≤ |(n : ℝ) - totalCountMean p|} ≤
        Real.exp (totalCountMean p * (Real.exp u - 1 - u) - u * ε) +
          Real.exp (totalCountMean p * (Real.exp (-u) - 1 + u) - u * ε) := h
    _ ≤ Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) +
          Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) :=
      add_le_add (Real.exp_le_exp.mpr (bernstein_upper_exponent_le hμ hε))
        (Real.exp_le_exp.mpr (bernstein_lower_exponent_le hμ hε))
    _ = 2 * Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by ring

end LargestTypicalDegrees.Concentration.Phase6
