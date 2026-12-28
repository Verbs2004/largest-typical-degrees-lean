import ThresholdPosition

/-!
# Telescoping identities for a threshold-rounded configuration

These lemmas are algebraic.  They identify the real Maya perturbation with a
first difference of the position discrepancy and hence reduce support,
charge, window, and cumulative-height statements to bounds on `u`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- A bilateral real cumulative sum is determined by its increments. -/
theorem realPartialSums_eq_sub_of_step (u x : ℤ → ℝ)
    (hstep : ∀ j, u (j + 1) - u j = x j) (j : ℤ) :
    realPartialSums x j = u j - u 0 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have hs := realPartialSums_step x (n : ℤ)
      have hu := hstep (n : ℤ)
      linarith
  | pred n ih =>
      have hs := realPartialSums_step x (-(n : ℤ) - 1)
      have hu := hstep (-(n : ℤ) - 1)
      have hidx : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
      rw [hidx] at hs hu
      linarith

/-- The real discrepancy between the rounded Maya word and the first
difference of the reference position. -/
noncomputable def roundedPerturbation {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (j : ℤ) : ℝ :=
  (roundedEta R j : ℝ) - (P (j + 1) - P j)

@[simp] theorem roundedPerturbation_eq_discrepancy_step {P : ℤ → ℝ}
    {B : Finset ℤ} {k : ℕ} (R : SingleThresholdSelection P B k) (j : ℤ) :
    roundedPerturbation R j = roundedPositionDiscrepancy R (j + 1) -
      roundedPositionDiscrepancy R j := by
  simp only [roundedPerturbation, roundedEta, roundedPositionDiscrepancy]
  push_cast
  ring

@[simp] theorem realPartialSums_roundedPerturbation {P : ℤ → ℝ}
    {B : Finset ℤ} {k : ℕ} (R : SingleThresholdSelection P B k) (j : ℤ) :
    realPartialSums (roundedPerturbation R) j =
      roundedPositionDiscrepancy R j - roundedPositionDiscrepancy R 0 := by
  apply realPartialSums_eq_sub_of_step
  intro i
  exact (roundedPerturbation_eq_discrepancy_step R i).symm

@[simp] theorem cumulativeDiscrepancy_roundedPerturbation {P : ℤ → ℝ}
    {B : Finset ℤ} {k : ℕ} (R : SingleThresholdSelection P B k) (N : ℕ) (j : ℤ) :
    cumulativeDiscrepancy (roundedPerturbation R) N j =
      roundedPositionDiscrepancy R j -
        roundedPositionDiscrepancy R (-(N : ℤ) - 1) := by
  unfold cumulativeDiscrepancy
  rw [realPartialSums_roundedPerturbation, realPartialSums_roundedPerturbation]
  ring

/-- The centered cumulative discrepancy is exactly `u_j` when the left
boundary is in the vacuum. -/
theorem cumulativeDiscrepancy_roundedPerturbation_of_left {P : ℤ → ℝ}
    {B : Finset ℤ} {k : ℕ} (R : SingleThresholdSelection P B k) (N : ℕ)
    (hleft : roundedPositionDiscrepancy R (-(N : ℤ) - 1) = 0) (j : ℤ) :
    cumulativeDiscrepancy (roundedPerturbation R) N j =
      roundedPositionDiscrepancy R j := by
  rw [cumulativeDiscrepancy_roundedPerturbation, hleft, sub_zero]

/-- Zero charge on any box with vacuum positions at its two outer
boundaries. -/
theorem sum_roundedPerturbation_supportBox {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (N : ℕ)
    (hleft : roundedPositionDiscrepancy R (-(N : ℤ)) = 0)
    (hright : roundedPositionDiscrepancy R ((N : ℤ) + 1) = 0) :
    (∑ i ∈ supportBox N, roundedPerturbation R i) = 0 := by
  let M : ℕ := 2 * N + 1
  have hbox : supportBox N = Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (M : ℤ)) := by
    ext j
    simp only [supportBox, Finset.mem_Icc, Finset.mem_Ico]
    dsimp [M]
    push_cast
    omega
  rw [hbox]
  change intervalSum (roundedPerturbation R) (-(N : ℤ)) M = 0
  rw [intervalSum_eq_realPartialSums_diff]
  have hidx : -(N : ℤ) + (M : ℤ) = (N : ℤ) + 1 := by
    dsimp [M]
    push_cast
    ring
  rw [hidx, realPartialSums_roundedPerturbation,
    realPartialSums_roundedPerturbation, hleft, hright]
  ring

/-- Every forward window discrepancy is a difference of the two endpoint
position discrepancies. -/
theorem intervalSum_roundedPerturbation {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k) (a : ℤ) (h : ℕ) :
    intervalSum (roundedPerturbation R) a h =
      roundedPositionDiscrepancy R (a + (h : ℤ)) -
        roundedPositionDiscrepancy R a := by
  rw [intervalSum_eq_realPartialSums_diff,
    realPartialSums_roundedPerturbation, realPartialSums_roundedPerturbation]
  ring

/-- Any two threshold discrepancies differ by at most one. -/
theorem abs_roundedPositionDiscrepancy_sub_le_one {P : ℤ → ℝ} {B : Finset ℤ} {k : ℕ}
    (R : SingleThresholdSelection P B k)
    (hP : ∀ j ∉ B, Int.fract (P j) = 0) (i j : ℤ) :
    |roundedPositionDiscrepancy R i - roundedPositionDiscrepancy R j| ≤ 1 := by
  have Hi := roundedPositionDiscrepancy_mem R hP i
  have Hj := roundedPositionDiscrepancy_mem R hP j
  rw [abs_le]
  constructor <;> linarith

end LargestTypicalDegrees
