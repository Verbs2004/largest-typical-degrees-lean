import GlobalCutoffLower

/-!
# Standalone bootstrapped error components

These are the pairing and height components of the global lower estimate,
exported separately for the near-maximizer residual bound.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Pairing and centered-height errors after the actual scalar bootstrap. -/
theorem actual_error_components_bootstrapped
    (μ : YoungDiagram) {J N : ℕ} {Cinfo : ℝ} (hCinfo : 0 < Cinfo)
    (hcard : 0 < μ.card) (ht : 1 ≤ arcsineScale μ.card)
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hJupper : (J : ℝ) ≤ arcsineScale μ.card ^ ((1 : ℝ) / 3))
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card)
    (hinfo : tableauInformation μ ≤ Cinfo * arcsineScale μ.card)
    (hLt : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.card) :
    arcsinePairingError (arcsineScale μ.card) J N
        (2 * (8 * arcsineScale μ.card / Real.pi ^ 2 + 1 +
          totalIntervalEnergy μ.card (mayaPerturbation μ
            (smoothedArcsine (arcsineScale μ.card)))) +
        4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2) ≤
      actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) *
        arcsineScale μ.card ^ ((2 : ℝ) / 3) ∧
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N ≤
      actualHeightConstant Cinfo *
        √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) *
        √(arcsineScale μ.card) := by

  let t := arcsineScale μ.card
  let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
  let Q := totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))
  let E0 := 2 * (8 * t / Real.pi ^ 2 + 1 + Q) + 4 * L / Real.pi ^ 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  change L ≤ t at hLt
  change (J : ℝ) ≤ t ^ ((1 : ℝ) / 3) at hJupper
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hn : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hL : 0 ≤ L := by linarith
  have hboot := actual_energy_and_height_bootstrapped μ hCinfo hcard ht
    hrow hcol hN hNc hinfo hLt
  change Q ≤ scalarEnergyBound (actualBasicConstant Cinfo) 2 * t ∧
    (actualGlobalHeight μ N) ^ 2 ≤ scalarHeightBound (actualBasicConstant Cinfo) 2 * L * t ∧
    actualGlobalHeight μ N ≤ √(scalarHeightBound (actualBasicConstant Cinfo) 2) * √L * √t at hboot
  have hQ : 0 ≤ Q := totalIntervalEnergy_nonneg μ.card _
  have hE0 : 0 ≤ E0 := by dsimp [E0]; positivity
  have hCi : 0 < actualInsideConstant Cinfo := by
    unfold actualInsideConstant scalarEnergyBound actualBasicConstant
    have hF := uniformFirstVariationBound_nonneg
    positivity
  have hEbound : E0 ≤ actualInsideConstant Cinfo * t := by
    have hQ2 := mul_le_mul_of_nonneg_left hboot.1 (by norm_num : (0 : ℝ) ≤ 2)
    have hL' : 4 * L / Real.pi ^ 2 ≤ 4 * t / Real.pi ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hLt (by norm_num)
    calc
      E0 ≤ 2 * (8 * t / Real.pi ^ 2 + 1 +
          scalarEnergyBound (actualBasicConstant Cinfo) 2 * t) + 4 * t / Real.pi ^ 2 := by
        dsimp [E0]
        nlinarith [hQ2, hL']
      _ ≤ 2 * (8 * t / Real.pi ^ 2 + t +
          scalarEnergyBound (actualBasicConstant Cinfo) 2 * t) + 4 * t / Real.pi ^ 2 := by
        nlinarith [ht]
      _ = actualInsideConstant Cinfo * t := by
        unfold actualInsideConstant
        ring
  have hsE := Real.sqrt_le_sqrt hEbound
  rw [Real.sqrt_mul hCi.le] at hsE
  have hlogN0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have := Real.log_nonneg hNR
    linarith
  have hFirst : √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) =
      √384 * √(J : ℝ) * (1 + Real.log (N : ℝ)) := by
    rw [show 384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 =
      (384 * (J : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 384 * (J : ℝ)), Real.sqrt_sq hlogN0,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 384)]
  have hP := mul_le_mul_of_nonneg_left hsE
    (show 0 ≤ (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) by positivity)
  have hZ : √(J : ℝ) * √t ≤ t ^ ((2 : ℝ) / 3) := by
    apply (sq_le_sq₀ (by positivity) (Real.rpow_nonneg ht0.le _)).1
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg J), Real.sq_sqrt ht0.le]
    have hV2 : (t ^ ((2 : ℝ) / 3)) ^ 2 = t ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      norm_num
    rw [hV2]
    calc
      (J : ℝ) * t ≤ t ^ ((1 : ℝ) / 3) * t :=
        mul_le_mul_of_nonneg_right hJupper ht0.le
      _ = t ^ ((4 : ℝ) / 3) := by
        rw [show (4 : ℝ) / 3 = 1 / 3 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
  have hPfinal : arcsinePairingError t J N E0 ≤
      actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) * t ^ ((2 : ℝ) / 3) := by
    calc
      _ ≤ (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
          (√(actualInsideConstant Cinfo) * √t) := by
        simpa only [arcsinePairingError] using hP
      _ = actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) *
          (√(J : ℝ) * √t) := by
        rw [hFirst]
        unfold actualPairingConstant
        ring
      _ ≤ _ := by
        have hcoef : 0 ≤ actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) := by
          unfold actualPairingConstant
          positivity
        exact mul_le_mul_of_nonneg_left hZ hcoef
  have hBfinal : (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N ≤
      actualHeightConstant Cinfo * √L * √t := by
    have hcoef : 0 ≤ 2 * uniformFirstVariationBound + 2 * Real.log 2 := by
      have := uniformFirstVariationBound_nonneg
      have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      positivity
    have hmul := mul_le_mul_of_nonneg_left hboot.2.2 hcoef
    unfold actualHeightConstant
    nlinarith
  exact ⟨hPfinal, hBfinal⟩

end LargestTypicalDegrees
