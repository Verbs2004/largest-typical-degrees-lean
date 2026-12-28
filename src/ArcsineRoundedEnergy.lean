import ArcsineResidualBound

/-!
# Rounded-partition energy estimates

For a unit-discrepancy configuration, the exact residual identity, reference
Riemann estimate, bounded-height linear estimate, and exceptional-residual
count give an absolute truncated-energy error of order `J + t/J + log J`.
All configuration properties remain explicit hypotheses.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Bounded-height linear discrepancy on the canonical support box. -/
theorem abs_supportBox_arcsineLinearCoefficient_mul_le_eight
    {t : ℝ} (ht : 0 < t) (J N : ℕ)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ B) :
    |∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i| ≤
      8 * B * (J : ℝ) := by
  let u : ℤ → ℝ := cumulativeDiscrepancy x N
  let L : ℤ := -(N : ℤ) - 1
  let n : ℕ := 2 * N + 2
  let U : ℕ → ℝ := fun r => u (L + (r : ℤ))
  have hU0 : U 0 = 0 := by
    simp [U, u, L, cumulativeDiscrepancy]
  have hUn : U n = 0 := by
    dsimp [U, u]
    apply cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum
    simp only [supportBox, Finset.mem_Icc, not_and_or, not_le]
    right
    dsimp [L, n]
    push_cast
    omega
  have hUB : ∀ r, |U r| ≤ B := fun r => hU _
  have hstep (r : ℕ) : U (r + 1) - U r = x (L + (r : ℤ)) := by
    dsimp [U, u]
    convert cumulativeDiscrepancy_step x N (L + (r : ℤ)) using 1 <;> push_cast <;> ring
  have H := abs_sum_range_arcsineLinearCoefficient_mul_shift_le
    ht J L n U B hB hU0 hUn hUB
  have H' : |∑ r ∈ Finset.range n,
      arcsineLinearCoefficient t J (L + (r : ℤ)) * x (L + (r : ℤ))| ≤
      8 * B * (J : ℝ) := by
    calc
      _ = |∑ r ∈ Finset.range n, arcsineLinearCoefficient t J (L + (r : ℤ)) *
          (U (r + 1) - U r)| := by
        apply congrArg abs
        apply Finset.sum_congr rfl
        intro r _
        rw [hstep r]
      _ ≤ _ := H
  have hleft : (∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i) =
      ∑ r ∈ Finset.range n,
        arcsineLinearCoefficient t J (L + (r : ℤ)) * x (L + (r : ℤ)) := by
    rw [← sum_Ico_int_eq_sum_range L n
      (fun i => arcsineLinearCoefficient t J i * x i)]
    have hbox : L + (n : ℤ) = (N : ℤ) + 1 := by
      dsimp [L, n]
      push_cast
      ring
    rw [hbox]
    apply Finset.sum_subset
    · intro i hi
      simp only [supportBox, Finset.mem_Icc] at hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i hi hnot
      rw [hx i hnot, mul_zero]
  rw [hleft]
  exact H'

/-- **Absolute truncated rounding-energy estimate.**  The unit-discrepancy
and vacuum-residual hypotheses are precisely the properties supplied by the
paper's threshold-rounded configuration. -/
theorem abs_arcsine_truncated_roundedEnergy_sub_fullProfile_le
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(K h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (K h a) (arcsineWindowMean t h a) = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ B) :
    |(∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2)) -
      t * sturmianWeightedProfileEnergy| ≤
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * B * (J : ℝ) +
        4 * (1 + Real.log (J : ℝ)) := by
  let Q : ℝ := ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
    (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))
  let L : ℝ := ∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i
  let R : ℝ := ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
    (∑' a : ℤ, roundingResidual (K h a) (arcsineWindowMean t h a))
  have hexact := weighted_intervalSum_sq_eq_reference_add_linear_add_residual
    ht J (supportBox N) x hx K hXN
  change _ = Q + L + R at hexact
  have href : |Q - t * sturmianWeightedProfileEnergy| ≤
      4 * ((J : ℝ) + 1) + t / (J : ℝ) := by
    dsimp [Q]
    rw [sum_Icc_two_hookCoeff_eq_sum_range]
    exact abs_weighted_arcsineWindowMean_sub_fullProfile_le ht hJ
  have hlin : |L| ≤ 8 * B * (J : ℝ) := by
    dsimp [L]
    exact abs_supportBox_arcsineLinearCoefficient_mul_le_eight
      ht J N x hx hsum B hB hU
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact weighted_roundingResidual_nonneg t J K
  have hRle : R ≤ 4 * (1 + Real.log (J : ℝ)) := by
    dsimp [R]
    exact weighted_arcsine_roundingResidual_le_four_log ht hJ (supportBox N)
      x hx K hXN hunit hvac
  rw [hexact]
  calc
    |Q + L + R - t * sturmianWeightedProfileEnergy| =
        |(Q - t * sturmianWeightedProfileEnergy) + L + R| := by
      congr 1 <;> ring
    _ ≤ |(Q - t * sturmianWeightedProfileEnergy) + L| + R := by
      exact (abs_add_le ((Q - t * sturmianWeightedProfileEnergy) + L) R).trans_eq
        (by rw [abs_of_nonneg hR0])
    _ ≤ |Q - t * sturmianWeightedProfileEnergy| + |L| + R := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * B * (J : ℝ) +
        4 * (1 + Real.log (J : ℝ)) := by
      exact add_le_add (add_le_add href hlin) hRle

/-- Unit-height specialization used for the threshold-rounded partition. -/
theorem abs_arcsine_truncated_roundedEnergy_sub_fullProfile_le_unit
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(K h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (K h a) (arcsineWindowMean t h a) = 0)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ 1) :
    |(∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2)) -
      t * sturmianWeightedProfileEnergy| ≤
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * (J : ℝ) +
        4 * (1 + Real.log (J : ℝ)) := by
  simpa using abs_arcsine_truncated_roundedEnergy_sub_fullProfile_le
    ht hJ x hx hsum K hXN hunit hvac 1 (by norm_num) hU

end LargestTypicalDegrees
