import LinearDiscrepancy
import HookEnergyExpansion

/-!
# Abel bound for the binary-centered linear term
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Total variation of a monotone sequence on a finite initial segment. -/
theorem sum_range_abs_shift_sub_of_monotone {f : ℕ → ℝ} (hf : Monotone f) (n : ℕ) :
    (∑ i ∈ Finset.range n, |f (i + 1) - f i|) = f n - f 0 := by
  calc
    (∑ i ∈ Finset.range n, |f (i + 1) - f i|) =
        ∑ i ∈ Finset.range n, (f (i + 1) - f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ i)))
    _ = f n - f 0 := Finset.sum_range_sub f n

/-- For an antitone probability profile, the centered coefficient `1-2ρ` has
variation at most two.  Abel summation bounds its pairing with a zero-charge
sequence by twice the cumulative-discrepancy supremum. -/
theorem abs_sum_centered_mul_le_two_of_antitone
    (rho : ℕ → ℝ) (hrho : Antitone rho)
    (hrho0 : ∀ i, 0 ≤ rho i) (hrho1 : ∀ i, rho i ≤ 1)
    (x : ℕ → ℝ) (n : ℕ) (hsum : ∑ i ∈ Finset.range n, x i = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hcum : ∀ r, |∑ i ∈ Finset.range r, x i| ≤ B) :
    |∑ i ∈ Finset.range n, (1 - 2 * rho i) * x i| ≤ 2 * B := by
  let b : ℕ → ℝ := fun i => 1 - 2 * rho i
  let U : ℕ → ℝ := fun r => ∑ i ∈ Finset.range r, x i
  have hb : Monotone b := by
    intro i j hij
    have h := hrho hij
    dsimp only [b]
    linarith
  have hb_bounds (i : ℕ) : -1 ≤ b i ∧ b i ≤ 1 := by
    have h0 := hrho0 i
    have h1 := hrho1 i
    dsimp only [b]
    constructor <;> linarith
  have hU0 : U 0 = 0 := by simp [U]
  have hUn : U n = 0 := by simpa only [U] using hsum
  have hU : ∀ r, |U r| ≤ B := by simpa only [U] using hcum
  have hstep (i : ℕ) : x i = U (i + 1) - U i := by
    simp [U, Finset.sum_range_succ]
  have hAbel : |∑ i ∈ Finset.range n, b i * x i| ≤
      B * ∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i| := by
    simp_rw [hstep]
    exact abs_sum_range_mul_sub_le b U n B hU0 hUn hU
  have hv : (∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i|) =
      b (n - 1) - b 0 := sum_range_abs_shift_sub_of_monotone hb (n - 1)
  have hvle : (∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i|) ≤ 2 := by
    rw [hv]
    have h1 := hb_bounds (n - 1)
    have h0 := hb_bounds 0
    linarith
  change |∑ i ∈ Finset.range n, b i * x i| ≤ 2 * B
  calc
    _ ≤ B * ∑ i ∈ Finset.range (n - 1), |b (i + 1) - b i| := hAbel
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hvle hB
    _ = 2 * B := by ring

/-- Reindex a symmetric integer box as an initial natural-number range. -/
theorem sum_cellBox_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    (∑ i ∈ cellBox N, f i) = ∑ k ∈ Finset.range (2 * N + 1),
      f (-(N : ℤ) + (k : ℤ)) := by
  symm
  apply Finset.sum_bij (s := Finset.range (2 * N + 1)) (t := cellBox N)
    (f := fun k : ℕ => f (-(N : ℤ) + (k : ℤ))) (g := f)
    (fun k _ => -(N : ℤ) + (k : ℤ))
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [cellBox, Finset.mem_Icc]
    omega
  · intro k hk l hl heq
    omega
  · intro i hi
    simp only [cellBox, Finset.mem_Icc] at hi
    let k := (i + (N : ℤ)).toNat
    have hk0 : 0 ≤ i + (N : ℤ) := by omega
    have hkcast : (k : ℤ) = i + (N : ℤ) := Int.toNat_of_nonneg hk0
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro k hk
    rfl

/-- Integer-box form of the centered-linear Abel estimate. -/
theorem abs_binaryReferenceLinear_le_two (N : ℕ) (rho x : ℤ → ℝ)
    (hrho : Antitone rho) (hrho0 : ∀ i, 0 ≤ rho i) (hrho1 : ∀ i, rho i ≤ 1)
    (hx : ∀ i, i ∉ cellBox N → x i = 0)
    (hcharge : ∑ i ∈ cellBox N, x i = 0) (B : ℝ) (hB : 0 ≤ B)
    (hcum : ∀ r ≤ 2 * N + 1, |∑ k ∈ Finset.range r,
      x (-(N : ℤ) + (k : ℤ))| ≤ B) :
    |binaryReferenceLinear N rho x| ≤ 2 * B := by
  let xN : ℕ → ℝ := fun k => x (-(N : ℤ) + (k : ℤ))
  let rhoN : ℕ → ℝ := fun k => rho (-(N : ℤ) + (k : ℤ))
  have hrhoN : Antitone rhoN := by
    intro k l hkl
    apply hrho
    omega
  have hchargeN : ∑ k ∈ Finset.range (2 * N + 1), xN k = 0 := by
    rw [← sum_cellBox_eq_sum_range]
    exact hcharge
  have hcumN : ∀ r, |∑ k ∈ Finset.range r, xN k| ≤ B := by
    intro r
    by_cases hr : r ≤ 2 * N + 1
    · exact hcum r hr
    · have hnr : 2 * N + 1 ≤ r := by omega
      have hsplit := Finset.sum_range_add_sum_Ico xN hnr
      have hzero : ∑ k ∈ Finset.Ico (2 * N + 1) r, xN k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        apply hx
        simp only [cellBox, Finset.mem_Icc, not_and_or, not_le]
        right
        omega
      have hsumzero : ∑ k ∈ Finset.range r, xN k = 0 := by
        rw [← hsplit, hchargeN, hzero]
        ring
      rw [hsumzero, abs_zero]
      exact hB
  have h := abs_sum_centered_mul_le_two_of_antitone rhoN hrhoN
    (fun k => hrho0 _) (fun k => hrho1 _) xN (2 * N + 1) hchargeN B hB hcumN
  unfold binaryReferenceLinear
  rw [sum_cellBox_eq_sum_range]
  exact h

end LargestTypicalDegrees
