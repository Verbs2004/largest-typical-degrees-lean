import Mathlib

/-!
# A finite total-variation estimate for a squared density

The main inequality is the algebraic estimate used to compare the squared
Kronecker law with a product Plancherel law.  It is stated for an arbitrary
finite probability space, independently of character theory.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

variable {Ω : Type*} [Fintype Ω]

/-- First absolute centered moment with weights `p`. -/
noncomputable def absCenteredMoment (p : Ω → ℝ) (R : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * |R ω - 1|

/-- Second centered moment with weights `p`. -/
noncomputable def centeredSqMoment (p : Ω → ℝ) (R : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (R ω - 1) ^ 2

/-- Total variation between the law with density `α R²` and the law `p`. -/
noncomputable def squaredDensityTV (p : Ω → ℝ) (R : Ω → ℝ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω, p ω * |α * R ω ^ 2 - 1|

/-- Cauchy--Schwarz for the first and second centered moments. -/
theorem absCenteredMoment_le_sqrt_centeredSqMoment
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1) (R : Ω → ℝ) :
    absCenteredMoment p R ≤ Real.sqrt (centeredSqMoment p R) := by
  have hnonneg : 0 ≤ centeredSqMoment p R := by
    unfold centeredSqMoment
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hmoment : 0 ≤ absCenteredMoment p R := by
    unfold absCenteredMoment
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (abs_nonneg _)
  apply (Real.le_sqrt hmoment hnonneg).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (p ω))
    (fun ω => Real.sqrt (p ω) * |R ω - 1|)
  have hleft : (∑ ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * |R ω - 1|)) =
      absCenteredMoment p R := by
    unfold absCenteredMoment
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_assoc, ← Real.sqrt_mul (hp ω), Real.sqrt_mul_self (hp ω)]
  have hfirst : (∑ ω, Real.sqrt (p ω) ^ 2) = 1 := by
    rw [← hpsum]
    apply Finset.sum_congr rfl
    intro ω _
    exact Real.sq_sqrt (hp ω)
  have hsecond : (∑ ω, (Real.sqrt (p ω) * |R ω - 1|) ^ 2) =
      centeredSqMoment p R := by
    unfold centeredSqMoment
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hp ω), sq_abs]
  rw [hleft, hfirst, hsecond] at hcs
  simpa using hcs

/-- The squared-density total-variation estimate. -/
theorem squaredDensityTV_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (R : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    squaredDensityTV p R α ≤
      (α / 2) * (centeredSqMoment p R + 2 * absCenteredMoment p R) +
        (1 / 2 : ℝ) * |α - 1| := by
  have hpoint (ω : Ω) :
      |α * R ω ^ 2 - 1| ≤
        α * (R ω - 1) ^ 2 + 2 * α * |R ω - 1| + |α - 1| := by
    calc
      |α * R ω ^ 2 - 1| =
          |α * (R ω - 1) ^ 2 + 2 * α * (R ω - 1) + (α - 1)| := by
        congr 1
        ring
      _ ≤ |α * (R ω - 1) ^ 2 + 2 * α * (R ω - 1)| + |α - 1| :=
        abs_add_le _ _
      _ ≤ (|α * (R ω - 1) ^ 2| + |2 * α * (R ω - 1)|) + |α - 1| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = α * (R ω - 1) ^ 2 + 2 * α * |R ω - 1| + |α - 1| := by
        rw [abs_of_nonneg (mul_nonneg hα (sq_nonneg _)), abs_mul, abs_mul,
          abs_of_nonneg hα]
        norm_num
  have hsum : (∑ ω, p ω * |α * R ω ^ 2 - 1|) ≤
      ∑ ω, p ω * (α * (R ω - 1) ^ 2 + 2 * α * |R ω - 1| + |α - 1|) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (hpoint ω) (hp ω)
  apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
  unfold absCenteredMoment centeredSqMoment
  rw [show (∑ ω, p ω * (α * (R ω - 1) ^ 2 + 2 * α * |R ω - 1| + |α - 1|)) =
      α * (∑ ω, p ω * (R ω - 1) ^ 2) +
        2 * α * (∑ ω, p ω * |R ω - 1|) + |α - 1| * ∑ ω, p ω by
    have hA : (∑ ω, p ω * (α * (R ω - 1) ^ 2)) =
        α * ∑ ω, p ω * (R ω - 1) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    have hB : (∑ ω, p ω * (2 * α * |R ω - 1|)) =
        2 * α * ∑ ω, p ω * |R ω - 1| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    have hC : (∑ ω, p ω * |α - 1|) = |α - 1| * ∑ ω, p ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hA, hB, hC]]
  rw [hpsum]
  exact le_of_eq (by ring)

/-- The combined estimate, with the first absolute moment replaced by the
square root of the second moment. -/
theorem squaredDensityTV_le_sqrt {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (R : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    squaredDensityTV p R α ≤
      (α / 2) * (centeredSqMoment p R +
        2 * Real.sqrt (centeredSqMoment p R)) +
        (1 / 2 : ℝ) * |α - 1| := by
  have h := squaredDensityTV_le hp hpsum R hα
  have hm := absCenteredMoment_le_sqrt_centeredSqMoment hp hpsum R
  nlinarith

end LargestTypicalDegrees
