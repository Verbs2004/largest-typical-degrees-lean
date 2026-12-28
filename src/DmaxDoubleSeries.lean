import ZetaArcsine
import HookCoefficientSeries

open scoped BigOperators Real Nat Complex
open Finset Filter Topology
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The nonnegative term `c_h * zetaTerm(h,j)` in the weighted `A_h` sum. -/
noncomputable def dmaxWeightedTerm (n j : ℕ) : ℝ :=
  arcsineHookCoeff (n + 2) * arcsineZetaTerm (n + 2) j

lemma dmaxWeightedTerm_nonneg (n j : ℕ) : 0 ≤ dmaxWeightedTerm n j :=
  mul_nonneg (arcsineHookCoeff_nonneg _) (arcsineZetaTerm_nonneg _ _)

lemma summable_dmaxWeightedTerm_row (n : ℕ) : Summable (dmaxWeightedTerm n) :=
  (summable_arcsineZetaTerm (Nat.le_add_left 2 n)).mul_left _

lemma tsum_dmaxWeightedTerm_row (n : ℕ) :
    (∑' j : ℕ, dmaxWeightedTerm n j) =
      arcsineHookCoeff (n + 2) * ∑' j : ℕ, arcsineZetaTerm (n + 2) j :=
  tsum_mul_left

lemma summable_dmaxWeightedTerm_rowSums :
    Summable (fun n : ℕ => ∑' j : ℕ, dmaxWeightedTerm n j) := by
  have hC : Summable (fun n : ℕ => (π ^ 2 / 16) * arcsineHookCoeff (n + 2)) :=
    hasSum_arcsineHookCoeff_from_two.summable.mul_left _
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hC
  · rw [tsum_dmaxWeightedTerm_row]
    exact mul_nonneg (arcsineHookCoeff_nonneg _)
      (tsum_nonneg (fun j => arcsineZetaTerm_nonneg _ _))
  · rw [tsum_dmaxWeightedTerm_row]
    conv_rhs => rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (arcsineHookCoeff_nonneg _)
    rw [tsum_arcsineZetaTerm (Nat.le_add_left 2 n)]
    have hA := sturmianRoundingIntegral_le_one (n + 2)
    have hC : 0 ≤ π ^ 2 / 16 := by positivity
    calc
      (sturmianRoundingIntegral (n + 2) - 2 / 3) * (π ^ 2 / 16) ≤
          1 * (π ^ 2 / 16) := mul_le_mul_of_nonneg_right (by linarith) hC
      _ = π ^ 2 / 16 := one_mul _

lemma summable_dmaxWeightedTerm_uncurry :
    Summable (Function.uncurry dmaxWeightedTerm) := by
  apply (summable_prod_of_nonneg (fun p => by
    simp only [Function.uncurry]
    exact dmaxWeightedTerm_nonneg p.1 p.2)).2
  exact ⟨summable_dmaxWeightedTerm_row, summable_dmaxWeightedTerm_rowSums⟩

/-- The coefficient of `1/h^(2(i+1))` in the expanded hook coefficient. -/
noncomputable def dmaxInnerDoubleTerm (i n k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) * (n + 2 : ℝ) ^ (2 * (k + i + 2)))

lemma dmaxInnerDoubleTerm_nonneg (i n k : ℕ) : 0 ≤ dmaxInnerDoubleTerm i n k := by
  unfold dmaxInnerDoubleTerm
  positivity

lemma summable_dmaxInnerDoubleTerm_row (i n : ℕ) :
    Summable (dmaxInnerDoubleTerm i n) := by
  apply Summable.of_nonneg_of_le (dmaxInnerDoubleTerm_nonneg i n) _
    (hasSum_arcsineHookSeriesTerm (Nat.le_add_left 2 n)).summable
  intro k
  have hh1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hp : (n + 2 : ℝ) ^ (2 * (k + 1)) ≤ (n + 2 : ℝ) ^ (2 * (k + i + 2)) :=
    pow_le_pow_right₀ hh1 (by omega)
  have hd : ((k : ℝ) + 1) * (n + 2 : ℝ) ^ (2 * (k + 1)) ≤
      ((k : ℝ) + 1) * (n + 2 : ℝ) ^ (2 * (k + i + 2)) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  unfold dmaxInnerDoubleTerm arcsineHookSeriesTerm
  push_cast
  exact one_div_le_one_div_of_le (by positivity) hd

lemma tsum_dmaxInnerDoubleTerm_row (i n : ℕ) :
    (∑' k : ℕ, dmaxInnerDoubleTerm i n k) =
      arcsineHookCoeff (n + 2) / (n + 2 : ℝ) ^ (2 * (i + 1)) := by
  rw [← (hasSum_arcsineHookSeriesTerm (Nat.le_add_left 2 n)).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro k
  unfold dmaxInnerDoubleTerm arcsineHookSeriesTerm
  push_cast
  rw [div_div, mul_assoc, ← pow_add,
    show 2 * (k + i + 2) = 2 * (k + 1) + 2 * (i + 1) by omega]

lemma summable_dmaxInnerDoubleTerm_rowSums (i : ℕ) :
    Summable (fun n : ℕ => ∑' k : ℕ, dmaxInnerDoubleTerm i n k) := by
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    hasSum_arcsineHookCoeff_from_two.summable
  · rw [tsum_dmaxInnerDoubleTerm_row]
    exact div_nonneg (arcsineHookCoeff_nonneg _) (by positivity)
  · rw [tsum_dmaxInnerDoubleTerm_row]
    have hh1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    calc
      arcsineHookCoeff (n + 2) / (n + 2 : ℝ) ^ (2 * (i + 1)) ≤
          arcsineHookCoeff (n + 2) / 1 :=
        div_le_div_of_nonneg_left (arcsineHookCoeff_nonneg _) zero_lt_one
          (one_le_pow₀ hh1)
      _ = arcsineHookCoeff (n + 2) := div_one _

lemma summable_dmaxInnerDoubleTerm_uncurry (i : ℕ) :
    Summable (Function.uncurry (dmaxInnerDoubleTerm i)) := by
  apply (summable_prod_of_nonneg (fun p => by
    simp only [Function.uncurry]
    exact dmaxInnerDoubleTerm_nonneg i p.1 p.2)).2
  exact ⟨summable_dmaxInnerDoubleTerm_row i, summable_dmaxInnerDoubleTerm_rowSums i⟩

/-- The inner zeta series in the rapidly converging formula for `2*dmax`. -/
noncomputable def dmaxInnerZetaTerm (i k : ℕ) : ℝ :=
  ((riemannZeta (2 * (k + i + 2) : ℕ)).re - 1) / ((k : ℝ) + 1)

lemma dmaxInnerZetaTerm_nonneg (i k : ℕ) : 0 ≤ dmaxInnerZetaTerm i k := by
  unfold dmaxInnerZetaTerm
  exact div_nonneg (real_riemannZeta_sub_one_nonneg (by omega)) (by positivity)

lemma tsum_dmaxInnerDoubleTerm_column (i k : ℕ) :
    (∑' n : ℕ, dmaxInnerDoubleTerm i n k) = dmaxInnerZetaTerm i k := by
  calc
    _ = ∑' n : ℕ, (1 / ((k : ℝ) + 1)) * (1 / (n + 2 : ℝ) ^ (2 * (k + i + 2))) := by
      apply tsum_congr
      intro n
      unfold dmaxInnerDoubleTerm
      simp only [one_div, mul_inv]
    _ = (1 / ((k : ℝ) + 1)) * ∑' n : ℕ, 1 / (n + 2 : ℝ) ^ (2 * (k + i + 2)) :=
      tsum_mul_left
    _ = (1 / ((k : ℝ) + 1)) * ((riemannZeta (2 * (k + i + 2) : ℕ)).re - 1) := by
      rw [real_riemannZeta_sub_one_eq_tsum (by omega)]
    _ = dmaxInnerZetaTerm i k := by
      unfold dmaxInnerZetaTerm
      ring

/-- The weighted reciprocal-power sum, before evaluating the hook series. -/
noncomputable def dmaxInnerSum (i : ℕ) : ℝ :=
  ∑' n : ℕ, arcsineHookCoeff (n + 2) / (n + 2 : ℝ) ^ (2 * (i + 1))

/-- Evaluate the weighted reciprocal-power sum as the paper's inner zeta series. -/
theorem tsum_dmaxInnerSum (i : ℕ) : dmaxInnerSum i = ∑' k : ℕ, dmaxInnerZetaTerm i k := by
  have hcomm := (summable_dmaxInnerDoubleTerm_uncurry i).tsum_comm
  calc
    dmaxInnerSum i = ∑' n : ℕ, ∑' k : ℕ, dmaxInnerDoubleTerm i n k := by
      unfold dmaxInnerSum
      apply tsum_congr
      intro n
      exact (tsum_dmaxInnerDoubleTerm_row i n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, dmaxInnerDoubleTerm i n k := hcomm.symm
    _ = ∑' k : ℕ, dmaxInnerZetaTerm i k := by
      apply tsum_congr
      intro k
      exact tsum_dmaxInnerDoubleTerm_column i k

/-- The outer zeta series in the evaluation of `2*dmax`. -/
noncomputable def dmaxOuterTerm (i : ℕ) : ℝ :=
  (riemannZeta (2 * (i + 2) : ℕ)).re / 4 ^ (i + 2) * ∑' k : ℕ, dmaxInnerZetaTerm i k

lemma summable_dmaxInnerZetaTerm (i : ℕ) : Summable (dmaxInnerZetaTerm i) := by
  have hs := (summable_dmaxInnerDoubleTerm_uncurry i).prod_symm.prod
  apply hs.congr
  intro k
  exact tsum_dmaxInnerDoubleTerm_column i k

lemma tsum_dmaxWeightedTerm_column (j : ℕ) :
    (∑' n : ℕ, dmaxWeightedTerm n j) = dmaxOuterTerm j := by
  calc
    _ = ∑' n : ℕ, ((riemannZeta (2 * (j + 2) : ℕ)).re / 4 ^ (j + 2)) *
        (arcsineHookCoeff (n + 2) / (n + 2 : ℝ) ^ (2 * (j + 1))) := by
      apply tsum_congr
      intro n
      unfold dmaxWeightedTerm arcsineZetaTerm
      simp only [div_eq_mul_inv, mul_inv]
      push_cast
      ring
    _ = (riemannZeta (2 * (j + 2) : ℕ)).re / 4 ^ (j + 2) * dmaxInnerSum j := by
      unfold dmaxInnerSum
      exact tsum_mul_left
    _ = dmaxOuterTerm j := by
      unfold dmaxOuterTerm
      rw [tsum_dmaxInnerSum]

lemma summable_dmaxOuterTerm : Summable dmaxOuterTerm := by
  have hs := summable_dmaxWeightedTerm_uncurry.prod_symm.prod
  apply hs.congr
  intro j
  exact tsum_dmaxWeightedTerm_column j

/-- Interchange the two sums in the nonconstant part of the weighted `A_h` sum. -/
theorem tsum_dmaxWeightedTail :
    (∑' n : ℕ, arcsineHookCoeff (n + 2) * ∑' j : ℕ, arcsineZetaTerm (n + 2) j) =
      ∑' j : ℕ, dmaxOuterTerm j := by
  have hcomm := summable_dmaxWeightedTerm_uncurry.tsum_comm
  calc
    _ = ∑' n : ℕ, ∑' j : ℕ, dmaxWeightedTerm n j := by
      apply tsum_congr
      intro n
      exact (tsum_dmaxWeightedTerm_row n).symm
    _ = ∑' j : ℕ, ∑' n : ℕ, dmaxWeightedTerm n j := hcomm.symm
    _ = ∑' j : ℕ, dmaxOuterTerm j := by
      apply tsum_congr
      intro j
      exact tsum_dmaxWeightedTerm_column j

lemma summable_dmaxWeightedTail :
    Summable (fun n : ℕ => arcsineHookCoeff (n + 2) * ∑' j : ℕ, arcsineZetaTerm (n + 2) j) := by
  have hs := summable_dmaxWeightedTerm_uncurry.prod
  apply hs.congr
  intro n
  exact tsum_dmaxWeightedTerm_row n

/-- The sum of the Sturmian reference constants against the hook coefficients. -/
noncomputable def dmaxEnergyIncrement : ℝ :=
  ∑' n : ℕ, arcsineHookCoeff (n + 2) * sturmianRoundingIntegral (n + 2)

/-- Exact evaluation of the weighted reference-energy increment. -/
theorem dmaxEnergyIncrement_eq :
    dmaxEnergyIncrement = 2 / 3 * Real.log 2 + 16 / π ^ 2 * ∑' j : ℕ, dmaxOuterTerm j := by
  have hC := hasSum_arcsineHookCoeff_from_two.summable
  have hT := summable_dmaxWeightedTail
  have hC2 := hC.mul_left (2 / 3 : ℝ)
  have hT2 := hT.mul_left (16 / π ^ 2)
  unfold dmaxEnergyIncrement
  calc
    _ = ∑' n : ℕ, ((2 / 3 : ℝ) * arcsineHookCoeff (n + 2) +
        (16 / π ^ 2) * (arcsineHookCoeff (n + 2) * ∑' j : ℕ, arcsineZetaTerm (n + 2) j)) := by
      apply tsum_congr
      intro n
      rw [sturmianRoundingIntegral_eq_zeta (Nat.le_add_left 2 n)]
      ring
    _ = (∑' n : ℕ, (2 / 3 : ℝ) * arcsineHookCoeff (n + 2)) +
        ∑' n : ℕ, (16 / π ^ 2) *
          (arcsineHookCoeff (n + 2) * ∑' j : ℕ, arcsineZetaTerm (n + 2) j) :=
      Summable.tsum_add hC2 hT2
    _ = (2 / 3 : ℝ) * (∑' n : ℕ, arcsineHookCoeff (n + 2)) +
        (16 / π ^ 2) * (∑' n : ℕ, arcsineHookCoeff (n + 2) *
          ∑' j : ℕ, arcsineZetaTerm (n + 2) j) := by
      rw [tsum_mul_left, tsum_mul_left]
    _ = _ := by rw [hasSum_arcsineHookCoeff_from_two.tsum_eq, tsum_dmaxWeightedTail]

/-- The Sturmian reference energy `2*dmax` from the paper. -/
noncomputable def arcsineReferenceEnergy : ℝ :=
  8 / π ^ 2 * Real.log π + dmaxEnergyIncrement

/-- The maximal-degree exponential constant. -/
noncomputable def arcsineDmax : ℝ := arcsineReferenceEnergy / 2

/-- The rapidly converging double-zeta evaluation of `2*dmax`. -/
theorem arcsineReferenceEnergy_eq_zeta :
    arcsineReferenceEnergy = 8 / π ^ 2 * Real.log π + 2 / 3 * Real.log 2 +
      16 / π ^ 2 * ∑' j : ℕ, dmaxOuterTerm j := by
  unfold arcsineReferenceEnergy
  rw [dmaxEnergyIncrement_eq]
  ring

/-- The same evaluation with the paper's `2*dmax` on the left. -/
theorem two_arcsineDmax_eq_zeta :
    2 * arcsineDmax = 8 / π ^ 2 * Real.log π + 2 / 3 * Real.log 2 +
      16 / π ^ 2 * ∑' j : ℕ, dmaxOuterTerm j := by
  rw [arcsineDmax, arcsineReferenceEnergy_eq_zeta]
  ring

end LargestTypicalDegrees.ExactEvaluations
