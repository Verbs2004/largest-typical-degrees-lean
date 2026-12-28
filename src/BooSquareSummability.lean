/-
Square-summability bounds for the BOO resolvent and its skew `L` kernel.
-/
import MatrixSkewResolvent

noncomputable section

open scoped BigOperators Matrix Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The nonnegative order attached to a Maya site: `a` for `a ≥ 0` and
`b` for `Int.negSucc b`. -/
def booSiteLevel (i : ℤ) : ℕ := if 0 ≤ i then i.natAbs else i.natAbs - 1

/-- The elementary exponential weight on integer sites. -/
noncomputable def intFactorialWeight (q : ℝ) (i : ℤ) : ℝ :=
  q ^ booSiteLevel i / (Nat.factorial (booSiteLevel i) : ℝ)

lemma intFactorialWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (i : ℤ) :
    0 ≤ intFactorialWeight q i := by
  unfold intFactorialWeight
  positivity

lemma summable_intFactorialWeight (q : ℝ) : Summable (intFactorialWeight q) := by
  apply (Equiv.intEquivNatSumNat.symm.summable_iff).1
  apply Summable.sum _
  · apply (Real.summable_pow_div_factorial q).congr
    intro n
    rfl
  · apply (Real.summable_pow_div_factorial q).congr
    intro n
    rfl

lemma summable_intFactorialWeight_product {q C : ℝ} (hq : 0 ≤ q) :
    Summable (fun p : ℤ × ℤ => C * intFactorialWeight q p.1 * intFactorialWeight q p.2) := by
  have h := summable_intFactorialWeight q
  have hnorm : Summable (fun i => ‖intFactorialWeight q i‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (intFactorialWeight_nonneg hq _)] using h
  simpa only [mul_assoc] using (summable_mul_of_summable_norm hnorm hnorm).mul_left C

/-- Square of BOO's diagonal sign. -/
lemma booEpsilon_sq (i : ℤ) : booEpsilon i ^ 2 = 1 := by
  by_cases hi : 0 ≤ i
  · simp [booEpsilon, hi]
  · simp only [booEpsilon, hi, if_false]
    rw [← pow_mul, show (i + 1).natAbs * 2 = 2 * (i + 1).natAbs by omega, pow_mul]
    norm_num

/-- Off diagonal, BOO's signed correlation entry has the same square as the
ordinary Bessel projection entry. -/
lemma booCorrelationSite_sq_eq_projection_of_ne {i j : ℤ} (hij : i ≠ j) (t : ℝ) :
    booCorrelationSite t i j ^ 2 = besselProjection i j t ^ 2 := by
  simp only [booCorrelationSite, hij, if_false]
  have hi : (if 0 ≤ i then (1 : ℝ) else -1) ^ 2 = 1 := by
    by_cases h : 0 ≤ i <;> simp [h]
  have hei := booEpsilon_sq i
  have hej := booEpsilon_sq j
  calc
    ((if 0 ≤ i then (1 : ℝ) else -1) * booEpsilon i * booEpsilon j *
        besselProjection i j t) ^ 2 =
      (if 0 ≤ i then (1 : ℝ) else -1) ^ 2 * booEpsilon i ^ 2 * booEpsilon j ^ 2 *
        besselProjection i j t ^ 2 := by ring
    _ = besselProjection i j t ^ 2 := by rw [hi, hei, hej]; ring

/-- The entrywise `1 - K` row is square summable. -/
lemma summable_one_sub_booCorrelation_sq (i : ℤ) (t : ℝ) :
    Summable (fun j : ℤ => ((if i = j then 1 else 0) - booCorrelationSite t i j) ^ 2) := by
  have h := (summable_besselProjection_sq i t).update i
    (((if i = i then (1 : ℝ) else 0) - booCorrelationSite t i i) ^ 2)
  apply h.congr
  intro j
  by_cases hij : i = j
  · subst j
    simp
  · rw [Function.update_of_ne (Ne.symm hij), if_neg hij,
      zero_sub, neg_sq, booCorrelationSite_sq_eq_projection_of_ne hij]

/-- The mixed positive-row/negative-column estimate. -/
lemma booLSite_ofNat_negSucc_sq_le_product (t : ℝ) (a b : ℕ) :
    booLSite t (a : ℤ) (Int.negSucc b) ^ 2 ≤
      max 1 (t ^ 2) * intFactorialWeight (t ^ 2) (a : ℤ) *
        intFactorialWeight (t ^ 2) (Int.negSucc b) := by
  let q : ℝ := t ^ 2
  let C : ℝ := max 1 q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqC : q ≤ C := le_max_right _ _
  change booLSite t (a : ℤ) (Int.negSucc b) ^ 2 ≤
    C * intFactorialWeight q (a : ℤ) * intFactorialWeight q (Int.negSucc b)
  have hformula : booLSite t (a : ℤ) (Int.negSucc b) =
      t ^ (a + b + 1) / (((b : ℝ) + a + 1) * (Nat.factorial b : ℝ) *
        (Nat.factorial a : ℝ)) := by
    rw [booLSite_skew, booLSite_negSucc_ofNat]
    ring
  rw [hformula]
  have hD : (1 : ℝ) ≤ (b : ℝ) + a + 1 := by
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hfa : (1 : ℝ) ≤ Nat.factorial a := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hfb : (1 : ℝ) ≤ Nat.factorial b := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hF : (1 : ℝ) ≤ (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) := by
    nlinarith
  have hDsq : (1 : ℝ) ≤ ((b : ℝ) + a + 1) ^ 2 := by nlinarith
  have hFsq : (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) ≤
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2 := by nlinarith
  have hden : (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) ≤
      ((b : ℝ) + a + 1) ^ 2 *
        ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2 := by
    calc
      _ ≤ ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2 := hFsq
      _ = 1 * ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2 := by ring
      _ ≤ ((b : ℝ) + a + 1) ^ 2 *
          ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hDsq (sq_nonneg _)
  calc
    (t ^ (a + b + 1) / (((b : ℝ) + a + 1) * (Nat.factorial b : ℝ) *
        (Nat.factorial a : ℝ))) ^ 2 =
        q ^ (a + b + 1) / (((b : ℝ) + a + 1) ^ 2 *
          ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) ^ 2) := by
      simp only [div_pow, mul_pow, q, pow_mul]
      ring
    _ ≤ q ^ (a + b + 1) /
        ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) :=
      div_le_div₀ (pow_nonneg hq _) le_rfl (by positivity) hden
    _ = q * (intFactorialWeight q (a : ℤ) * intFactorialWeight q (Int.negSucc b)) := by
      simp [intFactorialWeight, booSiteLevel, Int.negSucc_lt_zero]
      rw [pow_add, pow_add]
      field_simp
    _ ≤ C * (intFactorialWeight q (a : ℤ) * intFactorialWeight q (Int.negSucc b)) :=
      mul_le_mul_of_nonneg_right hqC
        (mul_nonneg (intFactorialWeight_nonneg hq _) (intFactorialWeight_nonneg hq _))
    _ = C * intFactorialWeight q (a : ℤ) * intFactorialWeight q (Int.negSucc b) := by ring

/-- A product majorant for every BOO `L` entry squared. -/
lemma booLSite_sq_le_product (t : ℝ) (i j : ℤ) :
    booLSite t i j ^ 2 ≤ max 1 (t ^ 2) * intFactorialWeight (t ^ 2) i *
      intFactorialWeight (t ^ 2) j := by
  have hnonneg : 0 ≤ max 1 (t ^ 2) * intFactorialWeight (t ^ 2) i *
      intFactorialWeight (t ^ 2) j := by
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (intFactorialWeight_nonneg (sq_nonneg t) i))
      (intFactorialWeight_nonneg (sq_nonneg t) j)
  cases i with
  | ofNat a =>
      cases j with
      | ofNat b =>
          change booLSite t (a : ℤ) (b : ℤ) ^ 2 ≤ _
          rw [booLSite_eq_zero_of_nonneg_ofNat (Int.natCast_nonneg a) b]
          simpa using hnonneg
      | negSucc b =>
          exact booLSite_ofNat_negSucc_sq_le_product t a b
  | negSucc a =>
      cases j with
      | ofNat b =>
          change booLSite t (Int.negSucc a) (b : ℤ) ^ 2 ≤ _
          rw [booLSite_skew, neg_sq]
          simp only [Int.ofNat_eq_natCast]
          calc
            _ ≤ max 1 (t ^ 2) * intFactorialWeight (t ^ 2) (b : ℤ) *
                intFactorialWeight (t ^ 2) (Int.negSucc a) :=
              booLSite_ofNat_negSucc_sq_le_product t b a
            _ = _ := by ring
      | negSucc b =>
          change booLSite t (Int.negSucc a) (Int.negSucc b) ^ 2 ≤ _
          rw [booLSite_negSucc_negSucc]
          simpa using hnonneg

/-- BOO's full bilateral `L` kernel has a square-summable array. -/
lemma summable_booLSite_sq (t : ℝ) : Summable (fun p : ℤ × ℤ => booLSite t p.1 p.2 ^ 2) := by
  apply Summable.of_norm_bounded
    (summable_intFactorialWeight_product (C := max 1 (t ^ 2)) (sq_nonneg t))
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact booLSite_sq_le_product t p.1 p.2

end LargestTypicalDegrees
