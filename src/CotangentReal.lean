import Mathlib

open scoped BigOperators Real Nat Complex
open Finset Filter Topology
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- Real form of the cotangent Mittag--Leffler series. -/
theorem cot_series_rep_real {x : ℝ} (hx : (x : ℂ) ∈ Complex.integerComplement) :
    π * cot (π * x) - 1 / x =
      ∑' n : ℕ, (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))) := by
  have hc := cot_series_rep' hx
  norm_cast at hc
  simpa [Nat.cast_add, Nat.cast_one] using hc

/-- Real Dirichlet-series evaluation of zeta at an integer greater than one. -/
theorem real_riemannZeta_eq_tsum {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k := by
  have hr0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr hk
  have hrs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ k) 1).2 hr0
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have hc := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (k : ℂ)) (by simpa using hk)
  simp only [Complex.cpow_natCast] at hc
  have heq : (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ k) =
      (fun n : ℕ => ((1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ)) := by
    funext n
    push_cast
    rfl
  rw [heq] at hc
  have hr := congrArg Complex.re hc
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr hrs)] at hr
  simpa only [Complex.ofReal_re] using hr

/-- Even integer zeta values are nonnegative in their Dirichlet range. -/
theorem real_riemannZeta_nonneg {k : ℕ} (hk : 1 < k) : 0 ≤ (riemannZeta (k : ℂ)).re := by
  rw [real_riemannZeta_eq_tsum hk]
  exact tsum_nonneg (fun n => by positivity)

/-- A real number with nonzero value and absolute value below one is not an
integer, hence lies in the domain of the cotangent Mittag--Leffler series. -/
lemma real_mem_integerComplement_of_abs_lt_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨z, hz⟩
  have hxz : (z : ℝ) = x := by exact_mod_cast hz
  have hz0 : z ≠ 0 := by
    intro hz0
    subst z
    simp at hxz
    exact hx0 hxz.symm
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  have h1R : (1 : ℝ) ≤ |x| := by
    rw [← hxz, ← Int.cast_abs]
    exact_mod_cast h1
  linarith

/-- Shifted geometric series, indexed from the first power. -/
theorem tsum_geometric_succ {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' j : ℕ, r ^ (j + 1)) = r / (1 - r) := by
  calc
    _ = ∑' j : ℕ, r * r ^ j := by
      congr 1
      funext j
      rw [pow_succ']
    _ = r * ∑' j : ℕ, r ^ j := tsum_mul_left
    _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hr]
    _ = _ := by rfl

/-- After multiplication by `x`, each cotangent summand is a geometric
series in `x²/m²`. -/
theorem x_mul_one_div_sub_add_one_div_eq_neg_two_tsum {x m : ℝ} (hx : |x| < m) :
    x * (1 / (x - m) + 1 / (x + m)) =
      -2 * ∑' j : ℕ, (x ^ 2 / m ^ 2) ^ (j + 1) := by
  have hm0 : 0 < m := (abs_nonneg x).trans_lt hx
  have hxlt : x < m := (le_abs_self x).trans_lt hx
  have hnx : -m < x := by
    have h := neg_abs_le x
    linarith
  have hsq : x ^ 2 < m ^ 2 := by
    have hp : 0 < (m - |x|) * (m + |x|) :=
      mul_pos (sub_pos.mpr hx) (by positivity)
    have ha := sq_abs x
    nlinarith
  have hr0 : 0 ≤ x ^ 2 / m ^ 2 := by positivity
  have hr : x ^ 2 / m ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hm0)).mpr hsq
  have hnorm : ‖x ^ 2 / m ^ 2‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  rw [tsum_geometric_succ hnorm]
  have hxm : x - m ≠ 0 := ne_of_lt (sub_neg.mpr hxlt)
  have hxp : x + m ≠ 0 := ne_of_gt (by linarith)
  have hr1 : 1 - x ^ 2 / m ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hmsq : -x ^ 2 + m ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  field_simp [hxm, hxp, hr1, hmsq, ne_of_gt hm0]
  linear_combination -2 * x ^ 2 * (mul_inv_cancel₀ hmsq)

lemma norm_sq_div_sq_lt_one {x m : ℝ} (hx : |x| < m) :
    ‖x ^ 2 / m ^ 2‖ < 1 := by
  have hm0 : 0 < m := (abs_nonneg x).trans_lt hx
  have hsq : x ^ 2 < m ^ 2 := by
    have hp : 0 < (m - |x|) * (m + |x|) :=
      mul_pos (sub_pos.mpr hx) (by positivity)
    have ha := sq_abs x
    nlinarith
  have hr0 : 0 ≤ x ^ 2 / m ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hr0]
  exact (div_lt_one (sq_pos_of_pos hm0)).mpr hsq

/-- The nonnegative double-series term in the cotangent/zeta expansion. -/
noncomputable def cotDoubleTerm (x : ℝ) (n j : ℕ) : ℝ :=
  (x ^ 2 / ((n : ℝ) + 1) ^ 2) ^ (j + 1)

lemma tsum_cotDoubleTerm_row {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' j : ℕ, cotDoubleTerm x n j) =
      (x ^ 2 / ((n : ℝ) + 1) ^ 2) / (1 - x ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  apply tsum_geometric_succ
  apply norm_sq_div_sq_lt_one
  exact hx.trans_le (by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)

lemma summable_cotDoubleTerm_row {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    Summable (cotDoubleTerm x n) := by
  have hr : ‖x ^ 2 / ((n : ℝ) + 1) ^ 2‖ < 1 :=
    norm_sq_div_sq_lt_one (hx.trans_le (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith))
  have hg := (summable_geometric_of_norm_lt_one hr).mul_left
    (x ^ 2 / ((n : ℝ) + 1) ^ 2)
  change Summable (fun j : ℕ => (x ^ 2 / ((n : ℝ) + 1) ^ 2) ^ (j + 1))
  exact hg.congr (fun j => (pow_succ' _ j).symm)

lemma summable_cotDoubleTerm_uncurry {x : ℝ} (hx : |x| < 1) :
    Summable (Function.uncurry (cotDoubleTerm x)) := by
  have hx2 : x ^ 2 < 1 := by
    have hp : 0 < (1 - |x|) * (1 + |x|) :=
      mul_pos (sub_pos.mpr hx) (by positivity)
    have ha := sq_abs x
    nlinarith
  apply (summable_prod_of_nonneg (fun p => by
    simp only [Function.uncurry, cotDoubleTerm]
    positivity)).2
  refine ⟨fun n => summable_cotDoubleTerm_row hx n, ?_⟩
  have hbase0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hbase0
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have hC : Summable (fun n : ℕ =>
      (x ^ 2 / (1 - x ^ 2)) * (1 / ((n : ℝ) + 1) ^ 2)) := hbase.mul_left _
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hC
  · change 0 ≤ ∑' j : ℕ, cotDoubleTerm x n j
    rw [tsum_cotDoubleTerm_row hx]
    have hr0 : 0 ≤ x ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
    have hr1 : x ^ 2 / ((n : ℝ) + 1) ^ 2 < 1 := by
      have hh := norm_sq_div_sq_lt_one (x := x) (m := (n : ℝ) + 1)
        (hx.trans_le (by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith))
      rwa [Real.norm_eq_abs, abs_of_nonneg hr0] at hh
    positivity
  · change (∑' j : ℕ, cotDoubleTerm x n j) ≤ _
    rw [tsum_cotDoubleTerm_row hx]
    let m : ℝ := (n : ℝ) + 1
    let r : ℝ := x ^ 2 / m ^ 2
    have hm1 : 1 ≤ m := by
      dsimp [m]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hm0 : 0 < m := zero_lt_one.trans_le hm1
    have hm2 : 1 ≤ m ^ 2 := by nlinarith [sq_nonneg (m - 1)]
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hrle : r ≤ x ^ 2 := by
      dsimp [r]
      apply (div_le_iff₀ (sq_pos_of_pos hm0)).2
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hm2)]
    have hden : 1 - x ^ 2 ≤ 1 - r := by linarith
    calc
      r / (1 - r) ≤ r / (1 - x ^ 2) :=
        div_le_div_of_nonneg_left hr0 (sub_pos.mpr hx2) hden
      _ = (x ^ 2 / (1 - x ^ 2)) * (1 / m ^ 2) := by
        dsimp [r]
        field_simp [ne_of_gt hm0, ne_of_gt (sub_pos.mpr hx2)]

lemma tsum_cotDoubleTerm_column (x : ℝ) (j : ℕ) :
    (∑' n : ℕ, cotDoubleTerm x n j) =
      (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1)) := by
  rw [real_riemannZeta_eq_tsum (k := 2 * (j + 1)) (by omega), tsum_mul_right.symm]
  apply tsum_congr
  intro n
  simp only [cotDoubleTerm, div_pow, ← pow_mul]
  ring

lemma summable_cot_zeta_columns {x : ℝ} (hx : |x| < 1) :
    Summable (fun j : ℕ => (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1))) := by
  have hswap := (summable_cotDoubleTerm_uncurry hx).prod_symm
  have hs := hswap.prod
  have hs' : Summable (fun j : ℕ => ∑' n : ℕ, cotDoubleTerm x n j) := by
    simpa [Function.uncurry, Function.comp_def] using hs
  apply hs'.congr
  intro j
  exact tsum_cotDoubleTerm_column x j

/-- The normalized cotangent expansion in terms of even zeta values. -/
theorem normalized_cot_expansion {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    π * x * cot (π * x) - 1 =
      -2 * ∑' j : ℕ, (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1)) := by
  have hxint := real_mem_integerComplement_of_abs_lt_one hx0 hx
  have hcot := cot_series_rep_real hxint
  have hdouble := summable_cotDoubleTerm_uncurry hx
  have hcomm := hdouble.tsum_comm
  calc
    π * x * cot (π * x) - 1 = x * (π * cot (π * x) - 1 / x) := by
      field_simp [hx0]
    _ = x * ∑' n : ℕ,
        (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))) := by rw [hcot]
    _ = ∑' n : ℕ, x *
        (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))) := tsum_mul_left.symm
    _ = ∑' n : ℕ, -2 * ∑' j : ℕ, cotDoubleTerm x n j := by
      apply tsum_congr
      intro n
      simpa only [cotDoubleTerm] using
        x_mul_one_div_sub_add_one_div_eq_neg_two_tsum
          (x := x) (m := (n : ℝ) + 1) (hx.trans_le (by
            have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith))
    _ = -2 * ∑' n : ℕ, ∑' j : ℕ, cotDoubleTerm x n j := tsum_mul_left
    _ = -2 * ∑' j : ℕ, ∑' n : ℕ, cotDoubleTerm x n j := by rw [hcomm]
    _ = -2 * ∑' j : ℕ, (riemannZeta (2 * (j + 1) : ℕ)).re * x ^ (2 * (j + 1)) := by
      congr 1
      apply tsum_congr
      intro j
      exact tsum_cotDoubleTerm_column x j

end LargestTypicalDegrees.ExactEvaluations
