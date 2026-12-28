import ArcsineEnergyTail

/-!
# Quarter-root scale for the full rounded interval energy

Choosing `J = floor(sqrt(t))` and retaining a linear support bound `N ≤ C*t`
gives an explicit `(24 + 8*C) * sqrt(t)` error.  For `t = sqrt(n)`, this is the
paper's `n^(1/4)` scale.  The configuration hypotheses are unchanged.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Unit-discrepancy form of the full interval-energy error. -/
theorem abs_arcsine_full_roundedEnergy_sub_fullProfile_le_unit
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(K h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (K h a) (arcsineWindowMean t h a) = 0)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ 1) :
    |totalIntervalEnergy N x - t * sturmianWeightedProfileEnergy| ≤
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * (J : ℝ) +
        4 * (1 + Real.log (J : ℝ)) +
          (2 * ((2 * N + 1 : ℕ) : ℝ)) / (J : ℝ) := by
  have hX : ∀ h a, |intervalSum x a h| ≤ 1 := by
    intro h a
    rw [← hXN h a]
    exact hunit h a
  simpa using abs_arcsine_full_roundedEnergy_sub_fullProfile_le
    ht hJ x hx hsum K hXN hunit hvac 1 (by norm_num) hU hX

/-- **Explicit quarter-root scale.**  This is a full quadratic interval-energy
estimate, not yet the final tableau-information or maximal-degree assembly. -/
theorem abs_arcsine_full_roundedEnergy_sub_fullProfile_le_quarter
    {t C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) {N : ℕ} (hNC : (N : ℝ) ≤ C * t)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(K h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (K h a) (arcsineWindowMean t h a) = 0)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ 1) :
    |totalIntervalEnergy N x - t * sturmianWeightedProfileEnergy| ≤
      (24 + 8 * C) * √t := by
  let J : ℕ := ⌊√t⌋₊
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hs1 : 1 ≤ √t := by
    have H := Real.sqrt_le_sqrt ht
    simpa using H
  have hJ : 1 ≤ J := by
    have hpos : 0 < J := by
      dsimp [J]
      exact Nat.floor_pos.mpr hs1
    omega
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJupper : (J : ℝ) ≤ √t := by
    dsimp [J]
    exact Nat.floor_le hs0
  have hJnext : √t < (J : ℝ) + 1 := by
    dsimp [J]
    exact Nat.lt_floor_add_one _
  have hJtwo : √t ≤ 2 * (J : ℝ) := by linarith
  have htJ : t / (J : ℝ) ≤ 2 * √t := by
    rw [div_le_iff₀ hJpos]
    have hmul := mul_le_mul_of_nonneg_left hJtwo hs0
    calc
      t = (√t) ^ 2 := (Real.sq_sqrt ht0.le).symm
      _ = √t * √t := by ring
      _ ≤ √t * (2 * (J : ℝ)) := hmul
      _ = 2 * √t * (J : ℝ) := by ring
  have hJinv : 1 / (J : ℝ) ≤ √t := by
    rw [div_le_iff₀ hJpos]
    have hmul := mul_le_mul_of_nonneg_left hJ1 hs0
    nlinarith
  have hlogJ : Real.log (J : ℝ) ≤ √t - 1 := by
    calc
      Real.log (J : ℝ) ≤ Real.log (√t) := Real.log_le_log hJpos hJupper
      _ ≤ √t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
  have hJplus : 4 * ((J : ℝ) + 1) ≤ 8 * √t := by linarith
  have hlogBound : 4 * (1 + Real.log (J : ℝ)) ≤ 4 * √t := by linarith
  have htail1 : 4 * (N : ℝ) / (J : ℝ) ≤ 8 * C * √t := by
    calc
      4 * (N : ℝ) / (J : ℝ) ≤ 4 * (C * t) / (J : ℝ) := by
        apply div_le_div_of_nonneg_right _ hJpos.le
        exact mul_le_mul_of_nonneg_left hNC (by norm_num)
      _ = (4 * C) * (t / (J : ℝ)) := by ring
      _ ≤ (4 * C) * (2 * √t) := by
        exact mul_le_mul_of_nonneg_left htJ (by positivity)
      _ = 8 * C * √t := by ring
  have htail2 : 2 / (J : ℝ) ≤ 2 * √t := by
    have hJinv' : (J : ℝ)⁻¹ ≤ √t := by simpa only [one_div] using hJinv
    exact mul_le_mul_of_nonneg_left hJinv' (by norm_num)
  have htailDecomp : (2 * ((2 * N + 1 : ℕ) : ℝ)) / (J : ℝ) =
      4 * (N : ℝ) / (J : ℝ) + 2 / (J : ℝ) := by
    push_cast
    field_simp [ne_of_gt hJpos]
    ring
  have hfull := abs_arcsine_full_roundedEnergy_sub_fullProfile_le_unit
    ht0 hJ x hx hsum K hXN hunit hvac hU
  change |totalIntervalEnergy N x - t * sturmianWeightedProfileEnergy| ≤ _ at hfull
  rw [show (2 * ((2 * N + 1 : ℕ) : ℝ)) / (J : ℝ) =
    4 * (N : ℝ) / (J : ℝ) + 2 / (J : ℝ) from htailDecomp] at hfull
  nlinarith

end LargestTypicalDegrees
