/-
A direct inverse-square bound for the Bessel lag correlations.  The proof uses
only the off-diagonal Wronskian formula and bilateral Bessel-square sums.
-/
import BesselCorrelationStep2
import BesselLagProductBound

open scoped BigOperators Topology

namespace LargestTypicalDegrees

/-- The Wronskian occurring in the off-diagonal projection at lag `h`. -/
noncomputable def besselLagWronskian (h i : ℤ) (x : ℝ) : ℝ :=
  besselJZ (i + h) x * besselJZ (i + 1) x -
    besselJZ (i + h + 1) x * besselJZ i x

lemma besselProjection_lag_sq_eq {h i : ℤ} (hh : h ≠ 0) (t : ℝ) :
    besselProjection (i + h) i t ^ 2 =
      (t / (h : ℝ)) ^ 2 * besselLagWronskian h i (2 * t) ^ 2 := by
  have hpq : i + h ≠ i := by omega
  rw [besselProjection_eq_offDiag hpq]
  have hden : ((i + h : ℤ) : ℝ) - (i : ℝ) = (h : ℝ) := by
    push_cast
    ring
  rw [hden]
  simp only [besselLagWronskian]
  ring

lemma summable_besselLagWronskian_sq (h : ℤ) (x : ℝ) :
    Summable (fun i : ℤ => besselLagWronskian h i x ^ 2) := by
  let A : ℤ → ℝ := fun i => besselJZ (i + h) x ^ 2 * besselJZ (i + 1) x ^ 2
  let B : ℤ → ℝ := fun i => besselJZ (i + h + 1) x ^ 2 * besselJZ i x ^ 2
  have hA : Summable A := summable_besselJZ_sq_mul_sq_shift h 1 x
  have hB : Summable B := by
    simpa only [B, add_zero, add_assoc] using summable_besselJZ_sq_mul_sq_shift (h + 1) 0 x
  apply (hA.mul_left 2 |>.add (hB.mul_left 2)).of_nonneg_of_le
  · intro i
    exact sq_nonneg _
  · intro i
    simp only [A, B, besselLagWronskian]
    nlinarith [sq_nonneg
      (besselJZ (i + h) x * besselJZ (i + 1) x +
        besselJZ (i + h + 1) x * besselJZ i x)]

lemma tsum_besselLagWronskian_sq_le_four (h : ℤ) (x : ℝ) :
    (∑' i : ℤ, besselLagWronskian h i x ^ 2) ≤ 4 := by
  let A : ℤ → ℝ := fun i => besselJZ (i + h) x ^ 2 * besselJZ (i + 1) x ^ 2
  let B : ℤ → ℝ := fun i => besselJZ (i + h + 1) x ^ 2 * besselJZ i x ^ 2
  have hA : Summable A := summable_besselJZ_sq_mul_sq_shift h 1 x
  have hB : Summable B := by
    simpa only [B, add_zero, add_assoc] using summable_besselJZ_sq_mul_sq_shift (h + 1) 0 x
  have hAle : (∑' i, A i) ≤ 1 := tsum_besselJZ_sq_mul_sq_shift_le_one h 1 x
  have hBle : (∑' i, B i) ≤ 1 := by
    simpa only [B, add_zero, add_assoc] using tsum_besselJZ_sq_mul_sq_shift_le_one (h + 1) 0 x
  have hpoint (i : ℤ) : besselLagWronskian h i x ^ 2 ≤ 2 * A i + 2 * B i := by
    simp only [A, B, besselLagWronskian]
    nlinarith [sq_nonneg
      (besselJZ (i + h) x * besselJZ (i + 1) x +
        besselJZ (i + h + 1) x * besselJZ i x)]
  calc
    (∑' i : ℤ, besselLagWronskian h i x ^ 2) ≤ ∑' i, (2 * A i + 2 * B i) :=
      Summable.tsum_le_tsum hpoint (summable_besselLagWronskian_sq h x)
        ((hA.mul_left 2).add (hB.mul_left 2))
    _ = 2 * (∑' i, A i) + 2 * (∑' i, B i) := by
      rw [(hA.mul_left 2).tsum_add (hB.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * 1 + 2 * 1 := by gcongr
    _ = 4 := by norm_num

lemma summable_besselLagCorrelationTerm {h : ℤ} (hh : h ≠ 0) (t : ℝ) :
    Summable (fun i : ℤ => besselProjection (i + h) i t ^ 2) := by
  apply ((summable_besselLagWronskian_sq h (2 * t)).mul_left
    ((t / (h : ℝ)) ^ 2)).congr
  intro i
  exact (besselProjection_lag_sq_eq hh t).symm

lemma besselLagCorrelation_eq_mul_tsum_wronskian_sq {h : ℤ} (hh : h ≠ 0) (t : ℝ) :
    besselLagCorrelation t h =
      (t / (h : ℝ)) ^ 2 * ∑' i : ℤ, besselLagWronskian h i (2 * t) ^ 2 := by
  unfold besselLagCorrelation
  simp_rw [besselProjection_lag_sq_eq hh t]
  exact tsum_mul_left

lemma besselLagCorrelation_nonneg_direct (t : ℝ) (h : ℤ) : 0 ≤ besselLagCorrelation t h := by
  exact tsum_nonneg (fun i => sq_nonneg _)

/-- Every nonzero lag correlation has the explicit inverse-square upper bound. -/
theorem besselLagCorrelation_le_four_mul_div_sq {h : ℤ} (hh : h ≠ 0) (t : ℝ) :
    besselLagCorrelation t h ≤ 4 * (t / (h : ℝ)) ^ 2 := by
  rw [besselLagCorrelation_eq_mul_tsum_wronskian_sq hh t]
  calc
    (t / (h : ℝ)) ^ 2 * (∑' i : ℤ, besselLagWronskian h i (2 * t) ^ 2) ≤
        (t / (h : ℝ)) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left (tsum_besselLagWronskian_sq_le_four h (2 * t))
        (sq_nonneg _)
    _ = 4 * (t / (h : ℝ)) ^ 2 := by ring

end LargestTypicalDegrees
