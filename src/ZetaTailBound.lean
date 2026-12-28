import HookCoefficientSeries

open scoped BigOperators Real Nat Complex
open Set Filter Topology MeasureTheory
open Real

namespace LargestTypicalDegrees.ExactEvaluations

lemma rpow_neg_natCast_eq_one_div_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ (-(k : ℝ)) = 1 / x ^ k := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]
  simp [one_div]

lemma summable_one_div_nat_add_two_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ k) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr hk
  have hs := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ k) 2).2 h0
  simpa [Nat.cast_add, Nat.cast_one] using hs

/-- The integral-test bound for the zeta tail at a positive even/integer exponent. -/
theorem real_riemannZeta_sub_one_le {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re - 1 ≤
      (2 : ℝ) ^ (-(k : ℝ)) * (1 + 2 / ((k : ℝ) - 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 < k := by omega
  have hs := summable_one_div_nat_add_two_pow hk1
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(k : ℝ))) (Ici (2 : ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (neg_nonpos.mpr (Nat.cast_nonneg k))).mono
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := hx
    exact lt_of_lt_of_le zero_lt_two hx2
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(k : ℝ))) (Ioi (2 : ℝ)) := by
    apply integrableOn_Ioi_rpow_of_lt _ zero_lt_two
    linarith
  have hnonneg : ∀ t ∈ Ioi (2 : ℝ), 0 ≤ t ^ (-(k : ℝ)) := by
    intro t ht
    exact Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _
  have hInt := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-(k : ℝ)))
    2 hanti hint hnonneg
  have hInt' : (∑' n : ℕ, 1 / (((n : ℝ) + 1) + 2) ^ k) ≤
      ∫ t : ℝ in Ioi (2 : ℝ), t ^ (-(k : ℝ)) := by
    convert hInt using 1
    · apply tsum_congr
      intro n
      rw [rpow_neg_natCast_eq_one_div_pow _ (by positivity)]
      norm_num [Nat.cast_add, Nat.cast_one]
      ring
    · norm_num
  have hEval : (∫ t : ℝ in Ioi (2 : ℝ), t ^ (-(k : ℝ))) =
      (2 : ℝ) ^ (-(k : ℝ)) * (2 / ((k : ℝ) - 1)) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(k : ℝ) < -1) zero_lt_two]
    have hpow : (2 : ℝ) ^ (-(k : ℝ) + 1) = (2 : ℝ) ^ (-(k : ℝ)) * 2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hpow]
    have hden : (k : ℝ) - 1 ≠ 0 := by linarith
    have hden' : 1 - (k : ℝ) ≠ 0 := by linarith
    field_simp [hden, hden']
    linear_combination mul_inv_cancel₀ hden'
  rw [hEval] at hInt'
  rw [real_riemannZeta_sub_one_eq_tsum hk1, hs.tsum_eq_zero_add]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
  have hfirst : (1 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [rpow_neg_natCast_eq_one_div_pow _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfirst]
  calc
    (2 : ℝ) ^ (-(k : ℝ)) + ∑' n : ℕ, 1 / (((n : ℝ) + 1) + 2) ^ k ≤
        (2 : ℝ) ^ (-(k : ℝ)) + (2 : ℝ) ^ (-(k : ℝ)) * (2 / ((k : ℝ) - 1)) :=
      add_le_add (le_refl _) hInt'
    _ = _ := by ring

end LargestTypicalDegrees.ExactEvaluations
