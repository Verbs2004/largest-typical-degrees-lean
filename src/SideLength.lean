import PlancherelRSK

/-!
# The side-length lemma from the sharp RSK tail

The only unproved mathematical input in this file is the explicitly passed
`RSKFirstRowEquivalence`.  All subsequent analytic and deterministic steps are
proved, with the necessary positive-rank hypothesis retained.
-/

open scoped BigOperators
open Function

namespace LargestTypicalDegrees.SideLength

noncomputable section
attribute [local instance] Classical.propDecidable

open LargestTypicalDegrees

/-- An explicit admissible constant for information level `C`. -/
def sideLengthConstant (C : ℝ) : ℝ := Real.exp (C + 1)

/-- The critical base in the exponential tail at `k = C₀ √n`. -/
def sideLengthCriticalBase (C : ℝ) : ℝ :=
  Real.exp 1 ^ 2 / sideLengthConstant C ^ 2

theorem sideLengthConstant_pos (C : ℝ) : 0 < sideLengthConstant C := by
  unfold sideLengthConstant
  positivity

theorem one_lt_sideLengthConstant {C : ℝ} (hC : 0 < C) : 1 < sideLengthConstant C := by
  unfold sideLengthConstant
  exact Real.one_lt_exp_iff.mpr (by linarith)

theorem exp_one_lt_sideLengthConstant {C : ℝ} (hC : 0 < C) :
    Real.exp 1 < sideLengthConstant C := by
  unfold sideLengthConstant
  exact Real.exp_lt_exp.mpr (by linarith)

theorem sideLengthCriticalBase_pos (C : ℝ) : 0 < sideLengthCriticalBase C := by
  exact div_pos (pow_pos (Real.exp_pos 1) 2)
    (pow_pos (sideLengthConstant_pos C) 2)

theorem sideLengthCriticalBase_lt_one {C : ℝ} (hC : 0 < C) :
    sideLengthCriticalBase C < 1 := by
  have hc := exp_one_lt_sideLengthConstant hC
  have hc2 : Real.exp 1 ^ 2 < sideLengthConstant C ^ 2 := by
    nlinarith [Real.exp_pos 1, sideLengthConstant_pos C]
  exact (div_lt_one (sq_pos_of_pos (sideLengthConstant_pos C))).2 hc2

@[simp] theorem log_sideLengthCriticalBase {C : ℝ} (hC : 0 < C) :
    Real.log (sideLengthCriticalBase C) = -2 * C := by
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hc : sideLengthConstant C ≠ 0 := (sideLengthConstant_pos C).ne'
  rw [sideLengthCriticalBase, Real.log_div (pow_ne_zero 2 he) (pow_ne_zero 2 hc),
    Real.log_pow, Real.log_pow, sideLengthConstant, Real.log_exp, Real.log_exp]
  ring

theorem sideLengthConstant_mul_log_criticalBase {C : ℝ} (hC : 0 < C) :
    sideLengthConstant C * Real.log (sideLengthCriticalBase C) < -C := by
  rw [log_sideLengthCriticalBase hC]
  have h1 := one_lt_sideLengthConstant hC
  have hp : 0 < C * (2 * sideLengthConstant C - 1) :=
    mul_pos hC (by linarith)
  nlinarith

/-- Increasing `k` beyond `C₀ √n` decreases the exponential tail base to
at most the critical base. -/
theorem tailBase_le_criticalBase {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : sideLengthConstant C * Real.sqrt n ≤ (k : ℝ)) :
    Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2 ≤ sideLengthCriticalBase C := by
  have ht : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hkpos : 0 < (k : ℝ) :=
    lt_of_lt_of_le (mul_pos (sideLengthConstant_pos C) ht) hk
  have hksq : (sideLengthConstant C * Real.sqrt n) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sideLengthConstant_pos C).le ht.le) hk 2
  have hnreal : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  calc
    Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2 =
        Real.exp 1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by rw [← hnreal]
    _ ≤ Real.exp 1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 /
          (sideLengthConstant C * Real.sqrt n) ^ 2 := by
      exact div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos (mul_pos (sideLengthConstant_pos C) ht)) hksq
    _ = sideLengthCriticalBase C := by
      unfold sideLengthCriticalBase
      have ht0 : Real.sqrt (n : ℝ) ≠ 0 := ht.ne'
      have hc0 : sideLengthConstant C ≠ 0 := (sideLengthConstant_pos C).ne'
      field_simp

/-- The critical base raised to `k` is strictly below `exp (-C*t)` once
`k ≥ C₀*t`. -/
theorem criticalBase_pow_lt_exp {C : ℝ} (hC : 0 < C) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : sideLengthConstant C * t ≤ (k : ℝ)) :
    sideLengthCriticalBase C ^ k < Real.exp (-C * t) := by
  have hlogneg : Real.log (sideLengthCriticalBase C) < 0 := by
    rw [log_sideLengthCriticalBase hC]
    linarith
  have hmul₁ : (k : ℝ) * Real.log (sideLengthCriticalBase C) ≤
      sideLengthConstant C * t * Real.log (sideLengthCriticalBase C) := by
    exact mul_le_mul_of_nonpos_right hk hlogneg.le
  have hmul₂ : sideLengthConstant C * t * Real.log (sideLengthCriticalBase C) <
      -C * t := by
    calc
      sideLengthConstant C * t * Real.log (sideLengthCriticalBase C) =
          (sideLengthConstant C * Real.log (sideLengthCriticalBase C)) * t := by ring
      _ < (-C) * t := mul_lt_mul_of_pos_right (sideLengthConstant_mul_log_criticalBase hC) ht
      _ = -C * t := by ring
  have hmul : (k : ℝ) * Real.log (sideLengthCriticalBase C) < -C * t :=
    lt_of_le_of_lt hmul₁ hmul₂
  calc
    sideLengthCriticalBase C ^ k =
        Real.exp ((k : ℝ) * Real.log (sideLengthCriticalBase C)) := by
      rw [Real.exp_nat_mul, Real.exp_log (sideLengthCriticalBase_pos C)]
    _ < Real.exp (-C * t) := Real.exp_lt_exp.mpr hmul

/-- Strict exponential estimate at the ceiling threshold. -/
theorem tailBase_pow_lt_exp {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : sideLengthConstant C * Real.sqrt n ≤ (k : ℝ)) :
    (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k <
      Real.exp (-C * Real.sqrt n) := by
  have ht : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hb : 0 ≤ Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2 := by positivity
  calc
    (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k ≤ sideLengthCriticalBase C ^ k :=
      pow_le_pow_left₀ hb (tailBase_le_criticalBase hC hn hk) k
    _ < Real.exp (-C * Real.sqrt n) := criticalBase_pow_lt_exp hC ht hk

/-- Any side functional bounded by `n` and satisfying the sharp exponential
Plancherel tail is below the explicit threshold on the low-information event. -/
theorem sideComponent_lt_of_exponential_tail {C : ℝ} (hC : 0 < C) {n : ℕ}
    (hn : 0 < n) (ℓ : YoungDiagramOf n → ℕ) (hℓ : ∀ μ, ℓ μ ≤ n)
    (hTail : ∀ k, k ≤ n → plancherelEventTail n (fun μ => k ≤ ℓ μ) ≤
      (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k)
    (μ : YoungDiagramOf n)
    (hinfo : tableauInformation μ.1 ≤ C * Real.sqrt n) :
    (ℓ μ : ℝ) < sideLengthConstant C * Real.sqrt n := by
  suffices h : ℓ μ < ⌈sideLengthConstant C * Real.sqrt n⌉₊ from Nat.lt_ceil.mp h
  by_contra! hceil
  have hkn : ⌈sideLengthConstant C * Real.sqrt n⌉₊ ≤ n :=
    hceil.trans (hℓ μ)
  have hpoint : Real.exp (-C * Real.sqrt n) ≤ plancherelWeight μ.1 := by
    rw [plancherelWeight_eq_exp_neg_information]
    exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hinfo)
  have hweight : plancherelWeight μ.1 ≤
      plancherelEventTail n (fun ν => ⌈sideLengthConstant C * Real.sqrt n⌉₊ ≤ ℓ ν) :=
    plancherelWeight_le_eventTail μ hceil
  have htail := hTail ⌈sideLengthConstant C * Real.sqrt n⌉₊ hkn
  have hstrict := tailBase_pow_lt_exp hC hn
    (Nat.le_ceil (sideLengthConstant C * Real.sqrt n))
  exact (not_le_of_gt hstrict) (hpoint.trans (hweight.trans htail))

/-- **Conditional side-length lemma.**  The sole RSK input is explicit in the
conclusion's hypothesis; every other step, including conjugation and the strict
constant selection, is proved. -/
theorem sideLength_of_rsk (R : RSKFirstRowEquivalence) {C : ℝ} (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 0 < n → ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ C * Real.sqrt n →
        (μ.1.rowLen 0 : ℝ) < C₀ * Real.sqrt n ∧
        (μ.1.colLen 0 : ℝ) < C₀ * Real.sqrt n := by
  refine ⟨sideLengthConstant C, sideLengthConstant_pos C, ?_⟩
  intro n hn μ hinfo
  constructor
  · apply sideComponent_lt_of_exponential_tail hC hn (fun ν => ν.1.rowLen 0)
      (fun ν => by simpa only [ν.2] using rowLen_le_card ν.1 0) ?_ μ hinfo
    intro k hk
    exact plancherelRowTail_le_exponential R hk
  · apply sideComponent_lt_of_exponential_tail hC hn (fun ν => ν.1.colLen 0)
      (fun ν => by simpa only [ν.2] using colLen_le_card ν.1 0) ?_ μ hinfo
    intro k hk
    exact plancherelColTail_le_exponential R hk

/-- A numeric maximum form of the conditional side-length lemma. -/
theorem max_sideLength_of_rsk (R : RSKFirstRowEquivalence) {C : ℝ} (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 0 < n → ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ C * Real.sqrt n →
        (max (μ.1.rowLen 0) (μ.1.colLen 0) : ℝ) < C₀ * Real.sqrt n := by
  obtain ⟨C₀, hC₀, h⟩ := sideLength_of_rsk R hC
  refine ⟨C₀, hC₀, fun n hn μ hinfo => ?_⟩
  exact max_lt (h n hn μ hinfo).1 (h n hn μ hinfo).2

end

end LargestTypicalDegrees.SideLength
