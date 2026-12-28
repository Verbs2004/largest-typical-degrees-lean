import IntervalEnergyInvariance
import ArcsineFirstVariation

/-!
# First variation paired with the rounded cumulative discrepancy
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Finite Abel summation over an integer interval. -/
theorem sum_Ico_mul_step_eq (V U x : ℤ → ℝ) (s : ℤ) (m : ℕ)
    (h0 : U s = 0) (hm : U (s + ((m + 1 : ℕ) : ℤ)) = 0)
    (hstep : ∀ j, U (j + 1) - U j = x j) :
    (∑ i ∈ Finset.Ico s (s + ((m + 1 : ℕ) : ℤ)), V i * x i) =
      -∑ i ∈ Finset.Ico (s + 1) (s + ((m + 1 : ℕ) : ℤ)),
        (V i - V (i - 1)) * U i := by
  let b : ℕ → ℝ := fun k => V (s + (k : ℤ))
  let v : ℕ → ℝ := fun k => U (s + (k : ℤ))
  have hv0 : v 0 = 0 := by simpa [v] using h0
  have hvm : v (m + 1) = 0 := by simpa [v] using hm
  have H := sum_range_mul_sub_apply_eq b v (m + 1) hv0 hvm
  have hvx (k : ℕ) : v (k + 1) - v k = x (s + (k : ℤ)) := by
    dsimp [v]
    convert hstep (s + (k : ℤ)) using 1 <;> push_cast <;> ring
  simp_rw [hvx] at H
  have hR : s + ((m + 1 : ℕ) : ℤ) = (s + 1) + (m : ℤ) := by
    push_cast
    ring
  rw [sum_Ico_int_eq_sum_range]
  conv_rhs => rw [hR, sum_Ico_int_eq_sum_range]
  convert H using 1
  simp only [Nat.add_sub_cancel]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro r hr
  dsimp [b, v]
  have h1 : s + 1 + (r : ℤ) = s + ((r + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have h2 : s + ((r + 1 : ℕ) : ℤ) - 1 = s + (r : ℤ) := by
    push_cast
    ring
  rw [h1, h2]
  simp only [Nat.cast_add, Nat.cast_one]

/-- The arcsine radius lies in the cardinality box once `16 ≤ n`. -/
theorem arcsineEnergyRadius_le_card {n : ℕ} (hn : 16 ≤ n) :
    arcsineEnergyRadius n ≤ n := by
  have ht4 : 4 ≤ arcsineScale n := by
    have H := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    norm_num at H
    simpa [arcsineScale] using H
  have ht0 : 0 ≤ arcsineScale n := by positivity
  have h4t : 4 * arcsineScale n ≤ (n : ℝ) := by
    have H := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [arcsineScale] at ht4 ⊢
    nlinarith
  have H := (arcsineEnergyRadius_le_four_mul (by omega)).trans h4t
  exact_mod_cast H

/-- The exterior potential correction is orthogonal to the actual rounded
position discrepancy. -/
theorem arcsinePotentialCorrection_mul_arcsineRoundedDiscrepancy {n : ℕ}
    (hn : 1 ≤ n) (i : ℤ) :
    arcsinePotentialCorrection (arcsineScale n) (i : ℝ) *
      arcsineRoundedDiscrepancy n i = 0 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  by_cases hi : |(i : ℝ)| ≤ 2 * arcsineScale n
  · simp [arcsinePotentialCorrection, hi]
  · have hgt : 2 * arcsineScale n < |(i : ℝ)| := lt_of_not_ge hi
    have hCi : ⌈2 * arcsineScale n⌉ ≤ |i| := by
      rw [Int.ceil_le]
      simpa only [Int.cast_abs] using hgt.le
    have hu : arcsineRoundedDiscrepancy n i = 0 := by
      by_cases hi0 : 0 ≤ i
      · have hC : ⌈2 * arcsineScale n⌉ ≤ i := by
          simpa [abs_of_nonneg hi0] using hCi
        apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
        · exact arcsineRoundedPosition_eq_vacuum_of_ceil_le hn hC
        · exact boundedLawPosition_arcsine_eq_vacuum_of_ceil_le ht hC
      · have hi0' : i < 0 := by omega
        have hC : ⌈2 * arcsineScale n⌉ ≤ -i := by
          simpa [abs_of_neg hi0'] using hCi
        have hj : i ≤ -⌈2 * arcsineScale n⌉ := by omega
        apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
        · exact arcsineRoundedPosition_eq_vacuum_of_le_neg_ceil hn hj
        · exact boundedLawPosition_arcsine_eq_vacuum_of_le_neg_ceil ht hj
    rw [hu, mul_zero]

/-- Exact first-variation pairing for the rounded configuration on the
cardinality box. -/
theorem sum_truncPotential_mul_roundedPerturbation_eq_neg {n : ℕ} (hn : 16 ≤ n) :
    (∑ i ∈ cellBox n,
      truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i *
        roundedPerturbation (arcsineRoundedSelection n) i) =
      -∑ i ∈ cellBox n,
        ((truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i -
          truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) (i - 1)) +
          arcsinePotentialCorrection (arcsineScale n) (i : ℝ)) *
            roundedPositionDiscrepancy (arcsineRoundedSelection n) i := by
  let V : ℤ → ℝ := fun i =>
    truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i
  let U : ℤ → ℝ := roundedPositionDiscrepancy (arcsineRoundedSelection n)
  let x : ℤ → ℝ := roundedPerturbation (arcsineRoundedSelection n)
  have hleft : U (-(n : ℤ)) = 0 := by
    change arcsineRoundedDiscrepancy n (-(n : ℤ)) = 0
    have hR := arcsineEnergyRadius_le_card hn
    have hR' : (arcsineEnergyRadius n : ℤ) ≤ (n : ℤ) := by exact_mod_cast hR
    apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
    · exact arcsineRoundedPosition_eq_vacuum_of_le_neg_radius (by omega)
    · apply boundedLawPosition_eq_vacuum_of_le_neg _ (symmetric_arcsineRoundedLaw _)
      change -(n : ℤ) ≤ -(arcsineEnergyRadius n : ℤ)
      omega
  have hright : U (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ)) = 0 := by
    have hidx : -(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      push_cast
      ring
    rw [hidx]
    change arcsineRoundedDiscrepancy n ((n : ℤ) + 1) = 0
    have hR := arcsineEnergyRadius_le_card hn
    have hR' : (arcsineEnergyRadius n : ℤ) ≤ (n : ℤ) := by exact_mod_cast hR
    apply arcsineRoundedDiscrepancy_eq_zero_of_vacuum
    · exact arcsineRoundedPosition_eq_vacuum_of_ge_radius (by omega)
    · apply boundedLawPosition_eq_vacuum_of_ge _
      change (arcsineEnergyRadius n : ℤ) ≤ (n : ℤ) + 1
      omega
  have H := sum_Ico_mul_step_eq V U x (-(n : ℤ)) (2 * n) hleft hright
    (fun j => by
      simpa [U, x] using
        (roundedPerturbation_eq_discrepancy_step (arcsineRoundedSelection n) j).symm)
  have hcell : cellBox n = Finset.Ico (-(n : ℤ)) (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ)) := by
    ext i
    simp only [cellBox, Finset.mem_Icc, Finset.mem_Ico]
    push_cast
    omega
  have hsmall : Finset.Ico (-(n : ℤ) + 1) (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ)) ⊆ cellBox n := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [cellBox, Finset.mem_Icc]
    push_cast at hi
    omega
  have hsum : (∑ i ∈ Finset.Ico (-(n : ℤ) + 1) (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ)),
      (V i - V (i - 1)) * U i) =
      ∑ i ∈ cellBox n, (V i - V (i - 1)) * U i := by
    apply Finset.sum_subset hsmall
    intro i hiC hiS
    have hi : i = -(n : ℤ) := by
      simp only [cellBox, Finset.mem_Icc] at hiC
      simp only [Finset.mem_Ico, not_and_or, not_le] at hiS
      push_cast at hiC hiS
      omega
    subst i
    rw [hleft]
    ring
  change (∑ i ∈ cellBox n, V i * x i) = _
  conv_lhs => rw [hcell]
  rw [H, hsum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  have hg := arcsinePotentialCorrection_mul_arcsineRoundedDiscrepancy (by omega : 1 ≤ n) i
  change (V i - V (i - 1)) * U i =
    ((V i - V (i - 1)) + arcsinePotentialCorrection (arcsineScale n) (i : ℝ)) * U i
  change arcsinePotentialCorrection (arcsineScale n) (i : ℝ) * U i = 0 at hg
  rw [add_mul, hg, add_zero]

/-- Uniform absolute bound for the first-variation pairing. -/
theorem abs_sum_truncPotential_mul_roundedPerturbation_le_uniform {n : ℕ} (hn : 16 ≤ n) :
    |∑ i ∈ cellBox n,
      truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i *
        roundedPerturbation (arcsineRoundedSelection n) i| ≤ uniformFirstVariationBound := by
  rw [sum_truncPotential_mul_roundedPerturbation_eq_neg hn, abs_neg]
  have ht : 1 ≤ arcsineScale n := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
    simpa [arcsineScale] using H
  have hL : ∀ i ∈ cellBox n, |(i : ℝ)| + ((arcsineRoundedLaw (arcsineScale n)).radius : ℝ) ≤
      ((2 * n : ℕ) : ℝ) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hiZ : |i| ≤ (n : ℤ) := abs_le.2 ⟨hi'.1, hi'.2⟩
    have hiR : |(i : ℝ)| ≤ (n : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hiZ
    have hR : (arcsineEnergyRadius n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast arcsineEnergyRadius_le_card hn
    change |(i : ℝ)| + (arcsineEnergyRadius n : ℝ) ≤ _
    push_cast
    linarith
  have hFV := sum_abs_truncPotential_sub_smoothedArcsine_add_correction_le_uniform
    ht (cellBox n) (fun _ => 2 * n) hL
  calc
    _ ≤ ∑ i ∈ cellBox n,
        |((truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i -
          truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) (i - 1)) +
          arcsinePotentialCorrection (arcsineScale n) (i : ℝ)) *
            roundedPositionDiscrepancy (arcsineRoundedSelection n) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ cellBox n,
        |(truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) i -
          truncPotential (arcsineScale n) (2 * n) (smoothedArcsine (arcsineScale n)) (i - 1)) +
          arcsinePotentialCorrection (arcsineScale n) (i : ℝ)| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have hu : |roundedPositionDiscrepancy (arcsineRoundedSelection n) i| ≤ 1 :=
        abs_arcsineRoundedDiscrepancy_le_one (by omega) i
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hu
          (abs_nonneg ((truncPotential (arcsineScale n) (2 * n)
              (smoothedArcsine (arcsineScale n)) i -
            truncPotential (arcsineScale n) (2 * n)
              (smoothedArcsine (arcsineScale n)) (i - 1)) +
            arcsinePotentialCorrection (arcsineScale n) (i : ℝ))))
    _ ≤ uniformFirstVariationBound := hFV

end LargestTypicalDegrees
