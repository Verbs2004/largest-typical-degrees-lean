/-
Final coupling-independent assembly for the almost-sure Plancherel entropy
statement.  The analytic/determinantal work is isolated in the summable-tail
hypothesis; this file proves the exact error-window and normalized-limit
consequences, including the logarithmic limit in the paper's scale.
-/
import Concentration

open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.Poissonized

/-- The unnormalized error window in the paper's entropy theorem (with the
paper's explicit constant `3`). -/
noncomputable def plancherelEntropyWindow (n : ℕ) : ℝ :=
  3 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log ((n : ℝ) + 2) ^ 3

lemma tendsto_log_cube_div_rpow_quarter :
    Tendsto (fun x : ℝ => Real.log x ^ 3 / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  simpa only [Real.rpow_ofNat] using h

lemma tendsto_shifted_log_cube_div_rpow_quarter_nat :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
  have hbase := tendsto_log_cube_div_rpow_quarter.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmajor : Tendsto
      (fun n : ℕ => 8 * (Real.log (n : ℝ) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hbase.const_mul (8 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun n : ℕ =>
    div_nonneg (pow_nonneg (Real.log_nonneg (by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)) 3)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) _ hmajor
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hlog : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hlog20 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hcube : Real.log ((n : ℝ) + 2) ^ 3 ≤ 8 * Real.log (n : ℝ) ^ 3 := by
    calc
      Real.log ((n : ℝ) + 2) ^ 3 ≤ (2 * Real.log (n : ℝ)) ^ 3 := by
        exact pow_le_pow_left₀ hlog20 hlog 3
      _ = 8 * Real.log (n : ℝ) ^ 3 := by ring
  calc
    Real.log ((n : ℝ) + 2) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (8 * Real.log (n : ℝ) ^ 3) / (n : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hcube (Real.rpow_pos_of_pos hnpos _).le
    _ = 8 * (Real.log (n : ℝ) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring

/-- The error window divided by `sqrt n` tends to zero. -/
theorem tendsto_plancherelEntropyWindow_div_sqrt :
    Tendsto (fun n : ℕ => plancherelEntropyWindow n / |Real.sqrt (n : ℝ)|)
      atTop (𝓝 0) := by
  have h := tendsto_shifted_log_cube_div_rpow_quarter_nat.const_mul (3 : ℝ)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
  have hs : (n : ℝ) ^ (1 / 2 : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnR]
    congr 1
    ring
  simp only [plancherelEntropyWindow, Real.sqrt_eq_rpow, hs]
  field_simp
  rw [abs_of_nonneg (sq_nonneg ((n : ℝ) ^ (1 / 4 : ℝ)))]

section ArbitraryCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (Λ : ℕ → Type) [∀ n, Finite (Λ n)]
variable [∀ n, MeasurableSpace (Λ n)] [∀ n, MeasurableSingletonClass (Λ n)]
variable (ν : ∀ n, Measure (Λ n)) (info : ∀ n, Λ n → ℝ)
variable (X : ∀ n, Ω → Λ n) (H : ℝ)

omit [∀ n, Finite (Λ n)] [∀ n, MeasurableSingletonClass (Λ n)] in
/-- A uniform quadratic majorant is enough for the summable-tail input. -/
lemma summable_plancherelEntropyTail_of_quadratic_bound {C : ℝ}
    (hbound : ∀ n, (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|} ≤
        C / (((n + 1 : ℕ) : ℝ) ^ 2)) :
    Summable fun n => (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|} := by
  have hs : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    apply (summable_nat_add_iff
      (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    exact (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hcomp : Summable (fun n : ℕ => C / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hc := hs.mul_left C
    apply hc.congr
    intro n
    ring
  exact Summable.of_nonneg_of_le (fun n => by positivity) hbound hcomp

omit [IsProbabilityMeasure μ] in
/-- Transfer a summable family of rank-wise entropy-tail bounds to an arbitrary
coupling on one probability space. -/
lemma summable_entropy_tail_of_measurePreserving
    (hX : ∀ n, MeasurePreserving (X n) μ (ν n))
    (hbad : Summable fun n => (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|}) :
    Summable fun n => μ.real
      {ω | plancherelEntropyWindow n < |info n (X n ω) - H * Real.sqrt (n : ℝ)|} := by
  apply hbad.congr
  intro n
  symm
  have hs : MeasurableSet {y : Λ n |
      plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|} :=
    (Set.toFinite _).measurableSet
  exact (hX n).measureReal_preimage
    (s := {y : Λ n | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|})
    hs.nullMeasurableSet

/-- **Almost-sure explicit entropy window.**  If the exceptional rank-wise
probabilities are summable, then under every coupling across ranks, almost
surely the unnormalized error is eventually bounded by the paper's window. -/
theorem ae_eventually_plancherelEntropyWindow
    (hX : ∀ n, MeasurePreserving (X n) μ (ν n))
    (hbad : Summable fun n => (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |info n (X n ω) - H * Real.sqrt (n : ℝ)| ≤ plancherelEntropyWindow n := by
  have hsum := summable_entropy_tail_of_measurePreserving Λ ν info X H hX hbad
  have htop := Concentration.tsum_measure_ne_top_of_summable_real hsum
  filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
  simpa only [Set.mem_ofPred_eq, not_lt] using hω

/-- **Almost-sure Plancherel entropy limit, arbitrary coupling.**  This is the
last reduction in the paper: the only remaining analytic input is summability
of the rank-wise exceptional probabilities. -/
theorem ae_tendsto_plancherelEntropy_div_sqrt
    (hX : ∀ n, MeasurePreserving (X n) μ (ν n))
    (hbad : Summable fun n => (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => info n (X n ω) / Real.sqrt (n : ℝ)) atTop (𝓝 H) := by
  filter_upwards [ae_eventually_plancherelEntropyWindow Λ ν info X H hX hbad] with ω hω
  have habs : Tendsto
      (fun n => |info n (X n ω) / Real.sqrt (n : ℝ) - H|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _
      tendsto_plancherelEntropyWindow_div_sqrt
    filter_upwards [hω, eventually_gt_atTop 0] with n hbound hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have heq : info n (X n ω) / Real.sqrt (n : ℝ) - H =
        (info n (X n ω) - H * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hbound (Real.sqrt_pos.mpr hnR).le
  have hzero := (tendsto_zero_iff_abs_tendsto_zero
    (fun n => info n (X n ω) / Real.sqrt (n : ℝ) - H)).mpr habs
  simpa using hzero.add_const H

/-- Corollary with a ready-to-estimate `O(n⁻²)` rank-wise tail bound. -/
theorem ae_tendsto_plancherelEntropy_div_sqrt_of_quadratic_bound {C : ℝ}
    (hX : ∀ n, MeasurePreserving (X n) μ (ν n))
    (hbound : ∀ n, (ν n).real
      {y | plancherelEntropyWindow n < |info n y - H * Real.sqrt (n : ℝ)|} ≤
        C / (((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => info n (X n ω) / Real.sqrt (n : ℝ)) atTop (𝓝 H) :=
  ae_tendsto_plancherelEntropy_div_sqrt Λ ν info X H hX
    (summable_plancherelEntropyTail_of_quadratic_bound Λ ν info H hbound)

end ArbitraryCoupling

end LargestTypicalDegrees.Poissonized
