import Kronecker
import FiniteTotalVariation

/-!
# Kronecker consequences of the exact moment identities

This module specializes the generic finite total-variation estimate to three
independent Plancherel choices from a real character table.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance : Fintype T.Index := T.fintypeIndex

/-- A triple of irreducible-character indices. -/
abbrev Triple := T.Index × T.Index × T.Index

/-- Product Plancherel probability on character triples. -/
noncomputable def tripleWeight (x : T.Triple) : ℝ :=
  T.plancherelWeight x.1 * T.plancherelWeight x.2.1 * T.plancherelWeight x.2.2

/-- The normalized Kronecker ratio on character triples. -/
noncomputable def tripleRatio (x : T.Triple) : ℝ :=
  T.ratio x.1 x.2.1 x.2.2

/-- Plancherel information of an irreducible character. -/
noncomputable def information (a : T.Index) : ℝ :=
  2 * Real.log (Real.sqrt (Nat.card G) / (T.degree a : ℝ))

/-- The logarithmic identity linking the Kronecker coefficient, Plancherel
information, and normalized ratio. -/
theorem log_coeff_eq_information (x : T.Triple)
    (hg : 0 < T.coeff x.1 x.2.1 x.2.2) :
    Real.log (T.coeff x.1 x.2.1 x.2.2 : ℝ) =
      (1 / 2 : ℝ) * Real.log (Nat.card G) -
        (1 / 2 : ℝ) * (T.information x.1 + T.information x.2.1 + T.information x.2.2) +
        Real.log (T.tripleRatio x) := by
  have hN := groupCard_pos (G := G)
  have hgR : (0 : ℝ) < (T.coeff x.1 x.2.1 x.2.2 : ℝ) := by exact_mod_cast hg
  have hnum : (Nat.card G : ℝ) * (T.coeff x.1 x.2.1 x.2.2 : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hN) (ne_of_gt hgR)
  have hden : (T.degree x.1 : ℝ) * (T.degree x.2.1 : ℝ) * (T.degree x.2.2 : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (T.degree_ne_zero _) (T.degree_ne_zero _)) (T.degree_ne_zero _)
  have hlogsqrt (a : T.Index) :
      Real.log (Real.sqrt (Nat.card G) / (T.degree a : ℝ)) =
        Real.log (Nat.card G) / 2 - Real.log (T.degree a : ℝ) := by
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr hN) (T.degree_ne_zero a),
      Real.log_sqrt hN.le]
  have hlogR : Real.log (T.tripleRatio x) =
      Real.log (Nat.card G) + Real.log (T.coeff x.1 x.2.1 x.2.2 : ℝ) -
        (Real.log (T.degree x.1 : ℝ) + Real.log (T.degree x.2.1 : ℝ) +
          Real.log (T.degree x.2.2 : ℝ)) := by
    unfold tripleRatio ratio
    rw [Real.log_div hnum hden, Real.log_mul (ne_of_gt hN) (ne_of_gt hgR),
      Real.log_mul (mul_ne_zero (T.degree_ne_zero _) (T.degree_ne_zero _))
        (T.degree_ne_zero _), Real.log_mul (T.degree_ne_zero _) (T.degree_ne_zero _)]
  unfold information
  rw [hlogR, hlogsqrt, hlogsqrt, hlogsqrt]
  ring

/-- Normalization of the squared-Kronecker density. -/
noncomputable def kroneckerAlpha : ℝ := T.secondMoment⁻¹

/-- Total variation between the normalized squared-Kronecker law and product
Plancherel measure. -/
noncomputable def kroneckerTV : ℝ :=
  squaredDensityTV T.tripleWeight T.tripleRatio T.kroneckerAlpha

@[simp] theorem tripleWeight_nonneg (x : T.Triple) : 0 ≤ T.tripleWeight x := by
  exact mul_nonneg (mul_nonneg (T.plancherelWeight_nonneg _)
    (T.plancherelWeight_nonneg _)) (T.plancherelWeight_nonneg _)

theorem sum_tripleWeight : ∑ x, T.tripleWeight x = 1 := by
  simpa only [tripleWeight, Fintype.sum_prod_type] using T.sum_plancherelWeight3

theorem sum_tripleWeight_ratio_sq :
    (∑ x, T.tripleWeight x * T.tripleRatio x ^ 2) = T.secondMoment := by
  rw [show (∑ x, T.tripleWeight x * T.tripleRatio x ^ 2) =
    T.ratioSqExpectation by
      simp only [tripleWeight, tripleRatio, ratioSqExpectation, Fintype.sum_prod_type]]
  exact T.ratioSqExpectation_eq_secondMoment

/-- The squared-Kronecker density really is normalized. -/
theorem sum_kronecker_density :
    (∑ x, T.kroneckerAlpha * T.tripleWeight x * T.tripleRatio x ^ 2) = 1 := by
  rw [show (∑ x, T.kroneckerAlpha * T.tripleWeight x * T.tripleRatio x ^ 2) =
    T.kroneckerAlpha * ∑ x, T.tripleWeight x * T.tripleRatio x ^ 2 by
      simp only [Finset.mul_sum, mul_assoc]]
  rw [T.sum_tripleWeight_ratio_sq]
  exact inv_mul_cancel₀ (ne_of_gt T.secondMoment_pos)

theorem centeredSqMoment_triple :
    centeredSqMoment T.tripleWeight T.tripleRatio = T.ratioCenteredSqExpectation := by
  simp only [centeredSqMoment, tripleWeight, tripleRatio, ratioCenteredSqExpectation,
    Fintype.sum_prod_type]

theorem absCenteredMoment_triple :
    absCenteredMoment T.tripleWeight T.tripleRatio = T.absRatioDeviation := by
  simp only [absCenteredMoment, tripleWeight, tripleRatio, absRatioDeviation,
    Fintype.sum_prod_type]

theorem centeredSqMoment_eq_secondMoment_sub_one :
    centeredSqMoment T.tripleWeight T.tripleRatio = T.secondMoment - 1 := by
  rw [T.centeredSqMoment_triple, T.ratioCenteredSqExpectation_eq_secondMoment_sub_one]

/-- The exact algebraic estimate from the paper's total-variation argument. -/
theorem kroneckerTV_le : T.kroneckerTV ≤
    (T.kroneckerAlpha / 2) * (T.secondMoment - 1 + 2 * T.absRatioDeviation) +
      (1 / 2 : ℝ) * |T.kroneckerAlpha - 1| := by
  have hα : 0 ≤ T.kroneckerAlpha := by
    exact inv_nonneg.mpr T.secondMoment_pos.le
  have h := squaredDensityTV_le T.tripleWeight_nonneg T.sum_tripleWeight
    T.tripleRatio hα
  rw [T.centeredSqMoment_eq_secondMoment_sub_one, T.absCenteredMoment_triple] at h
  exact h

/-- The same estimate after Cauchy--Schwarz on the first absolute moment. -/
theorem kroneckerTV_le_sqrt : T.kroneckerTV ≤
    (T.kroneckerAlpha / 2) * (T.secondMoment - 1 +
        2 * Real.sqrt (T.secondMoment - 1)) +
      (1 / 2 : ℝ) * |T.kroneckerAlpha - 1| := by
  have hα : 0 ≤ T.kroneckerAlpha := inv_nonneg.mpr T.secondMoment_pos.le
  have h := squaredDensityTV_le_sqrt T.tripleWeight_nonneg T.sum_tripleWeight
    T.tripleRatio hα
  rw [T.centeredSqMoment_eq_secondMoment_sub_one] at h
  exact h

end RealCharacterTable

end LargestTypicalDegrees
