import GlobalCutoffLower
import RSKUnconditional

/-!
# Linear support radius for global near-maximizers

The explicit ceiling radius is eventually admissible for every fixed side-length
constant.  All bounds are elementary and independent of the diagram.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The support radius attached to a side-length constant. -/
noncomputable def globalSupportRadius (C0 : ℝ) (n : ℕ) : ℕ :=
  ⌈max C0 4 * arcsineScale n⌉₊

/-- The numerical properties needed by the bootstrapped lower bound. -/
structure GlobalSupportAdmissible (C0 : ℝ) (n : ℕ) : Prop where
  one_le : 1 ≤ globalSupportRadius C0 n
  card_le : globalSupportRadius C0 n ≤ n
  arcsine_le : (arcsineRoundedLaw (arcsineScale n)).radius ≤ globalSupportRadius C0 n
  cutoff_le : maximalDegreeCutoff (arcsineScale n) ≤ globalSupportRadius C0 n
  log_le_scale : 1 + 8 * Real.log (Real.pi *
    ((2 * globalSupportRadius C0 n + 1 : ℕ) : ℝ)) ≤ arcsineScale n
  log_le_linear : 1 + 8 * Real.log (Real.pi *
    ((2 * globalSupportRadius C0 n + 1 : ℕ) : ℝ)) ≤ 1 + 24 * Real.log (n : ℝ)

/-- Any strict `C0*t` side bound is below the chosen ceiling radius. -/
theorem side_le_globalSupportRadius_of_lt {C0 : ℝ} {n m : ℕ}
    (hm : (m : ℝ) < C0 * arcsineScale n) :
    m ≤ globalSupportRadius C0 n := by
  have hC : C0 * arcsineScale n ≤ max C0 4 * arcsineScale n := by
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hceil : max C0 4 * arcsineScale n ≤ (globalSupportRadius C0 n : ℝ) := by
    exact Nat.le_ceil _
  have hlt : (m : ℝ) < (globalSupportRadius C0 n : ℝ) := hm.trans_le (hC.trans hceil)
  have hnat : m < globalSupportRadius C0 n := by exact_mod_cast hlt
  omega

/-- The logarithmic support majorant is at most `1 + 24*log n` once `N ≤ n`
and `16 ≤ n`. -/
theorem supportLog_le_linear_of_card_le {N n : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (hn : 16 ≤ n) :
    1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      1 + 24 * Real.log (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNRn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have harg : Real.pi * ((2 * N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hcast : ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      push_cast
      nlinarith
    calc
      Real.pi * ((2 * N + 1 : ℕ) : ℝ) ≤ 4 * (2 * (n : ℝ) + 1) := by
        apply mul_le_mul Real.pi_le_four hcast (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hlog := Real.log_le_log (by positivity : 0 < Real.pi * ((2 * N + 1 : ℕ) : ℝ)) harg
  rw [Real.log_pow] at hlog
  norm_num at hlog
  push_cast at hlog ⊢
  nlinarith

/-- **Eventual admissibility of the explicit support radius.** -/
theorem eventually_globalSupportAdmissible (C0 : ℝ) :
    ∀ᶠ n : ℕ in atTop, GlobalSupportAdmissible C0 n := by
  let C1 := max C0 4
  let M := ⌈C1⌉₊
  let K := max 16 (max ((M + 2) ^ 2) (10000 ^ 2))
  filter_upwards [eventually_ge_atTop K] with n hn
  have hn16 : 16 ≤ n := by dsimp [K] at hn; omega
  have hnM : (M + 2) ^ 2 ≤ n := by dsimp [K] at hn; omega
  have hnBig : 10000 ^ 2 ≤ n := by dsimp [K] at hn; omega
  have hn0 : 0 < n := by omega
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  have ht0 : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have htM : (M : ℝ) + 2 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (((M + 2) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hnM)
    norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at H
    change √(((M : ℝ) + 2) ^ 2) ≤ √(n : ℝ) at H
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M : ℝ) + 2)] at H
    exact H
  have htBig : (10000 : ℝ) ≤ t := by
    have H := Real.sqrt_le_sqrt (show ((10000 ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hnBig)
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)] at H
    exact H
  have ht1 : 1 ≤ t := by linarith
  have hC1M : C1 ≤ (M : ℝ) := Nat.le_ceil C1
  have hC14 : 4 ≤ C1 := le_max_right _ _
  have hC10 : 0 ≤ C1 := by linarith
  have hceilLower : C1 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hceilUpper : (N : ℝ) < C1 * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hC1t_n : C1 * t + 1 ≤ (n : ℝ) := by
    have hMt : C1 * t ≤ (M : ℝ) * t :=
      mul_le_mul_of_nonneg_right hC1M ht0.le
    have htSq : t ^ 2 = (n : ℝ) := by
      dsimp [t, arcsineScale]
      exact Real.sq_sqrt (Nat.cast_nonneg n)
    have hnR : (M : ℝ) + 2 ≤ t := htM
    nlinarith [sq_nonneg (t - (M : ℝ))]
  have hNn : N ≤ n := by
    have h : (N : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h
  have hN1 : 1 ≤ N := by
    have h : (1 : ℝ) ≤ (N : ℝ) := by
      have h4 : 4 ≤ C1 * t := by nlinarith
      linarith
    exact_mod_cast h
  have hRad : (arcsineRoundedLaw t).radius ≤ N := by
    have hR := arcsineEnergyRadius_le_four_mul hn0
    change ((arcsineRoundedLaw t).radius : ℝ) ≤ 4 * t at hR
    have h4 : 4 * t ≤ C1 * t := by nlinarith
    have : ((arcsineRoundedLaw t).radius : ℝ) ≤ (N : ℝ) := hR.trans (h4.trans hceilLower)
    exact_mod_cast this
  have hJN : maximalDegreeCutoff t ≤ N := by
    have hJ := (maximalDegreeCutoff_bounds ht1).2.1
    have hu : t ^ ((1 : ℝ) / 3) ≤ t := by
      have h := Real.rpow_le_rpow_of_exponent_le ht1 (show (1 : ℝ) / 3 ≤ 1 by norm_num)
      simpa using h
    have h4 : t ≤ C1 * t := by nlinarith
    have hcast : ((maximalDegreeCutoff t : ℕ) : ℝ) ≤ (N : ℝ) :=
      hJ.trans (hu.trans (h4.trans hceilLower))
    exact_mod_cast hcast
  have hlogLinear : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      1 + 24 * Real.log (n : ℝ) := supportLog_le_linear_of_card_le hN1 hNn hn16
  have hlogn : Real.log (n : ℝ) = 2 * Real.log t := by
    dsimp [t, arcsineScale]
    rw [Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  have hlogt : Real.log t ≤ 2 * (√t - 1) := by
    have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
    have Hs := Real.log_sqrt ht0.le
    nlinarith
  have hsqrt100 : 100 ≤ √t := by
    have H := Real.sqrt_le_sqrt (show (10000 : ℝ) ≤ t by linarith)
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at H
    exact H
  have htSqrtSq : (√t) ^ 2 = t := Real.sq_sqrt ht0.le
  have hlogScale : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤ t := by
    have hlogLinear' := hlogLinear
    rw [hlogn] at hlogLinear'
    nlinarith
  exact ⟨hN1, hNn, hRad, hJN, hlogScale, hlogLinear⟩

end LargestTypicalDegrees
