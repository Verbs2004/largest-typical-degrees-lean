/- Uniform summation of all near-window logarithmic contributions. -/
import BulkSummation
import EndpointFull

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- A near window centered farther than two units from the support is irrelevant. -/
theorem integral_nearWindowLog_mul_density_eq_zero_of_far {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : 2 * t + 2 < |(i : ℝ)|) :
    (∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
      nearWindowLog (i : ℝ) y * scaledArcsineDensity t y) = 0 := by
  calc
    _ = ∫ y in (i : ℝ) - 2..(i : ℝ) + 2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by linarith : (i : ℝ) - 2 ≤ (i : ℝ) + 2)] at hy
      have hd : |(i : ℝ) - y| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      have habs : |(i : ℝ)| - |y| ≤ 2 :=
        (abs_sub_abs_le_abs_sub (i : ℝ) y).trans hd
      have hu : 2 * t - |y| ≤ 0 := by linarith
      simp [scaledArcsineDensity_eq_zero_of_nonpos ht hu]
    _ = 0 := by simp

/-- Integer sites in one signed endpoint interval lie in an explicit six-point box. -/
theorem mem_endpoint_box_of_nonneg {t : ℝ} (ht : 0 < t) {j : ℤ} (hj : 0 ≤ j)
    (hj3 : 2 * t - |(j : ℝ)| < 3) (hjbound : |(j : ℝ)| ≤ 2 * t + 2) :
    j ∈ Finset.Icc ((⌈2 * t⌉₊ : ℤ) - 3) ((⌈2 * t⌉₊ : ℤ) + 2) := by
  have ht2 : 0 ≤ 2 * t := by positivity
  have hN0 : 2 * t ≤ (⌈2 * t⌉₊ : ℝ) := Nat.le_ceil _
  have hN1 : (⌈2 * t⌉₊ : ℝ) < 2 * t + 1 := Nat.ceil_lt_add_one ht2
  have hjR : 0 ≤ (j : ℝ) := by exact_mod_cast hj
  rw [abs_of_nonneg hjR] at hj3 hjbound
  rw [Finset.mem_Icc]
  have hl : (((⌈2 * t⌉₊ : ℤ) - 4 : ℤ) : ℝ) < (j : ℝ) := by
    push_cast
    linarith
  have hu : (j : ℝ) < (((⌈2 * t⌉₊ : ℤ) + 3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlZ : (⌈2 * t⌉₊ : ℤ) - 4 < j := by exact_mod_cast hl
  have huZ : j < (⌈2 * t⌉₊ : ℤ) + 3 := by exact_mod_cast hu
  omega

/-- There are at most twelve relevant endpoint indices. -/
theorem card_relevant_endpoints_le_twelve (S : Finset ℤ) (t : ℝ) (ht : 0 < t) :
    (S.filter (fun i : ℤ =>
      2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2)).card ≤ 12 := by
  let m : ℤ := (⌈2 * t⌉₊ : ℤ)
  let A := Finset.Icc (-m - 2) (-m + 3)
  let B := Finset.Icc (m - 3) (m + 2)
  have hsub : S.filter (fun i : ℤ =>
      2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2) ⊆ A ∪ B := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    by_cases hi0 : 0 ≤ i
    · apply Finset.mem_union_right A
      exact mem_endpoint_box_of_nonneg ht hi0 hi'.1 hi'.2
    · apply Finset.mem_union_left B
      have hj0 : 0 ≤ -i := by omega
      have hj3 : 2 * t - |((-i : ℤ) : ℝ)| < 3 := by simpa using hi'.1
      have hjbound : |((-i : ℤ) : ℝ)| ≤ 2 * t + 2 := by simpa using hi'.2
      have hj := mem_endpoint_box_of_nonneg ht hj0 hj3 hjbound
      rw [Finset.mem_Icc] at hj ⊢
      dsimp [m] at hj ⊢
      omega
  have hc := Finset.card_le_card hsub
  calc
    _ ≤ (A ∪ B).card := hc
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ = 12 := by
      dsimp [A, B]
      rw [Int.card_Icc, Int.card_Icc]
      have hA : -m + 3 + 1 - (-m - 2) = 6 := by omega
      have hB : m + 2 + 1 - (m - 3) = 6 := by omega
      rw [hA, hB]
      rfl

/-- The explicit bulk near-field bound. -/
noncomputable def bulkNearFieldBound (t : ℝ) : ℝ :=
  (4 * Real.log 2) * (√(2 * t))⁻¹ *
    (4 * √3 * √((⌈2 * t⌉₊ : ℕ) : ℝ))

/-- The explicit endpoint near-field bound for one site. -/
noncomputable def endpointNearFieldBound (t : ℝ) : ℝ :=
  (√(2 * t))⁻¹ * (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ))

/-- Every finite partial sum of near-window logarithmic integrals has one
uniform scale-free bound. -/
theorem sum_nearWindowLog_mul_density_le (S : Finset ℤ) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S, ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
      nearWindowLog (i : ℝ) y * scaledArcsineDensity t y) ≤
      bulkNearFieldBound t + 12 * endpointNearFieldBound t := by
  let J : ℤ → ℝ := fun i => ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
    nearWindowLog (i : ℝ) y * scaledArcsineDensity t y
  let B := S.filter (fun i : ℤ => 3 ≤ 2 * t - |(i : ℝ)|)
  let E := S.filter (fun i : ℤ =>
    2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2)
  have hpoint (i : ℤ) (hi : i ∈ S) : J i =
      (if 3 ≤ 2 * t - |(i : ℝ)| then J i else 0) +
      (if 2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2 then J i else 0) := by
    by_cases hB : 3 ≤ 2 * t - |(i : ℝ)|
    · have hE : ¬(2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2) := by
        intro h
        linarith [h.1]
      simp [hB, hE]
    · by_cases hE : 2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2
      · simp [hB, hE]
      · have hi3 : 2 * t - |(i : ℝ)| < 3 := lt_of_not_ge hB
        have hfar : 2 * t + 2 < |(i : ℝ)| := by
          by_contra h
          exact hE ⟨hi3, le_of_not_gt h⟩
        have hz : J i = 0 := integral_nearWindowLog_mul_density_eq_zero_of_far ht hfar
        simp [hB, hE, hz]
  have hsum : (∑ i ∈ S, J i) = (∑ i ∈ B, J i) + ∑ i ∈ E, J i := by
    calc
      _ = ∑ i ∈ S, ((if 3 ≤ 2 * t - |(i : ℝ)| then J i else 0) +
          (if 2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2 then J i else 0)) := by
        apply Finset.sum_congr rfl
        exact hpoint
      _ = (∑ i ∈ S, if 3 ≤ 2 * t - |(i : ℝ)| then J i else 0) +
          ∑ i ∈ S, if 2 * t - |(i : ℝ)| < 3 ∧ |(i : ℝ)| ≤ 2 * t + 2 then J i else 0 := by
        rw [Finset.sum_add_distrib]
      _ = _ := by simp only [B, E, Finset.sum_filter]
  have hbulk : (∑ i ∈ B, J i) ≤ bulkNearFieldBound t := by
    dsimp [B, J, bulkNearFieldBound]
    exact sum_bulk_nearWindowLog_mul_density_le_ceil _ _ ht (fun i hi =>
      (Finset.mem_filter.mp hi).2)
  have hend : (∑ i ∈ E, J i) ≤ 12 * endpointNearFieldBound t := by
    have hcard : E.card ≤ 12 := card_relevant_endpoints_le_twelve S t ht
    calc
      _ ≤ ∑ i ∈ E, endpointNearFieldBound t := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact integral_nearWindowLog_mul_density_le_endpoint_full ht hi'.1
      _ = E.card * endpointNearFieldBound t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 12 * endpointNearFieldBound t := by
        apply mul_le_mul_of_nonneg_right _ (endpointNearBound_nonneg ht)
        exact_mod_cast hcard
  change (∑ i ∈ S, J i) ≤ _
  rw [hsum]
  exact add_le_add hbulk hend

end LargestTypicalDegrees
