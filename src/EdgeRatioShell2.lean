/-
Base-two endpoint-shell ratio estimates.
-/
import EdgeRatioShell
import DyadicShellSum2

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean.Base2

/-- Comparable-shell estimate with the common dyadic majorant. -/
theorem sum_edgeRatioTerm_le_comparable {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ)
    (hcomp : ((2 : ℝ) ^ ℓ) < a ∨
      4 * ((2 : ℝ) ^ ℓ) < abs (abs (e : ℝ) - 2 * t)) :
    (∑ p ∈ (edgeShellA a₀ h e (2 ^ ℓ)) ×ˢ (edgeShellB J e (2 ^ ℓ)),
      edgeRatioTerm a t (2 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight2 h ℓ := by
  let r : ℝ := (2 : ℝ) ^ ℓ
  let A := edgeShellA a₀ h e (2 ^ ℓ)
  let B := edgeShellB J e (2 ^ ℓ)
  let S : ℝ := (min h (4 * 2 ^ ℓ) : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by positivity
  have hSR : S ≤ 4 * r := by
    dsimp [S, r]
    exact_mod_cast (min_le_right h (4 * 2 ^ ℓ))
  have hpoint : ∀ p ∈ A ×ˢ B, edgeRatioTerm a t (2 ^ ℓ) p.1 p.2 ≤ 6 / r ^ 2 := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hi := (mem_edgeShellA hp'.1).2
    have hj := (mem_edgeShellB hp'.2).2
    have hcomp' : (((2 ^ ℓ : ℕ) : ℝ) < a) ∨
        4 * ((2 ^ ℓ : ℕ) : ℝ) < abs (abs (e : ℝ) - 2 * t) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcomp
    have h := edgeRatio_le_six_of_comparable (t := t) ha
      (by positivity : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ)) hcomp' hi hj
    simp only [edgeRatioTerm, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right h (sq_nonneg r)
  have hsum : (∑ p ∈ A ×ˢ B, edgeRatioTerm a t (2 ^ ℓ) p.1 p.2) ≤
      6 * ((A.card : ℝ) * (B.card : ℝ)) / r ^ 2 := by
    calc
      _ ≤ (A ×ˢ B).card • (6 / r ^ 2) := Finset.sum_le_card_nsmul _ _ _ hpoint
      _ = 6 * ((A.card : ℝ) * (B.card : ℝ)) / r ^ 2 := by
        rw [nsmul_eq_mul, Finset.card_product]
        push_cast
        ring
  have hAc : (A.card : ℝ) ≤ S := by
    dsimp [A, S]
    exact_mod_cast card_edgeShellA_le_min a₀ h e (2 ^ ℓ)
  have hBc : (B.card : ℝ) ≤ 4 * r := by
    dsimp [B, r]
    exact_mod_cast card_edgeShellB_le_window J e (2 ^ ℓ)
  have hcard : (A.card : ℝ) * (B.card : ℝ) ≤ S * (4 * r) := by
    exact mul_le_mul hAc hBc (by positivity) hS
  have hx : S / r ≤ 2 * Real.sqrt (S / r) := div_le_two_sqrt_div hS hr hSR
  have hweight : Real.sqrt (S / r) = dyadicShellWeight2 h ℓ := by
    dsimp [S, r, dyadicShellWeight2]
  apply hsum.trans
  have hmain : 6 * ((A.card : ℝ) * (B.card : ℝ)) / r ^ 2 ≤
      48 * Real.sqrt (S / r) := by
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 6)) (sq_nonneg r)
    apply hmul.trans
    have heq : 6 * (S * (4 * r)) / r ^ 2 = 24 * (S / r) := by
      field_simp [hr.ne']
      ring
    rw [heq]
    nlinarith
  rw [hweight] at hmain
  exact hmain.trans (by
    have hw := Real.sqrt_nonneg (S / r)
    nlinarith)


/-- Near-edge shells have the same dyadic majorant as comparable shells. -/
theorem sum_edgeRatioTerm_le_near {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ)
    (hnear : a ≤ ((2 : ℝ) ^ ℓ) ∧
      abs (abs (e : ℝ) - 2 * t) ≤ 4 * ((2 : ℝ) ^ ℓ)) :
    (∑ p ∈ (edgeShellA a₀ h e (2 ^ ℓ)) ×ˢ (edgeShellB J e (2 ^ ℓ)),
      edgeRatioTerm a t (2 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight2 h ℓ := by
  let r : ℝ := (2 : ℝ) ^ ℓ
  let A := edgeShellA a₀ h e (2 ^ ℓ)
  let B := edgeShellB J e (2 ^ ℓ)
  let S : ℝ := (min h (4 * 2 ^ ℓ) : ℝ)
  let SA := ∑ i ∈ A, Real.sqrt (edgeDistance a t i)
  let SB := ∑ j ∈ B, Real.sqrt (edgeDistance a t j)
  let WA := ∑ i ∈ A, edgeWeight a t i
  let WB := ∑ j ∈ B, edgeWeight a t j
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by positivity
  have hSR : S ≤ 4 * r := by
    dsimp [S, r]
    exact_mod_cast (min_le_right h (4 * 2 ^ ℓ))
  have hAc : (A.card : ℝ) ≤ S := by
    dsimp [A, S]
    exact_mod_cast card_edgeShellA_le_min a₀ h e (2 ^ ℓ)
  have hBc : (B.card : ℝ) ≤ 4 * r := by
    dsimp [B, r]
    exact_mod_cast card_edgeShellB_le_window J e (2 ^ ℓ)
  have hAwin : ∀ m ∈ A, |(m : ℝ) - (e : ℝ)| < 2 * r := by
    intro m hm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using (mem_edgeShellA hm).2
  have hBwin : ∀ m ∈ B, |(m : ℝ) - (e : ℝ)| < 2 * r := by
    intro m hm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using (mem_edgeShellB hm).2
  have hnear' : a ≤ r ∧ abs (abs (e : ℝ) - 2 * t) ≤ 4 * r := hnear
  have hSA : SA ≤ Real.sqrt (7 * r) * S := by
    have h := sum_sqrt_edgeDistance_le (t := t) (r := 2 ^ ℓ) ha
      (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.2) A
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hAwin)
    calc
      SA ≤ Real.sqrt (7 * r) * (A.card : ℝ) := by
        simpa only [SA, Nat.cast_pow, Nat.cast_ofNat, r] using h
      _ ≤ Real.sqrt (7 * r) * S :=
        mul_le_mul_of_nonneg_left hAc (Real.sqrt_nonneg _)
  have hSB : SB ≤ Real.sqrt (7 * r) * (4 * r) := by
    have h := sum_sqrt_edgeDistance_le (t := t) (r := 2 ^ ℓ) ha
      (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.2) B
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hBwin)
    calc
      SB ≤ Real.sqrt (7 * r) * (B.card : ℝ) := by
        simpa only [SB, Nat.cast_pow, Nat.cast_ofNat, r] using h
      _ ≤ Real.sqrt (7 * r) * (4 * r) :=
        mul_le_mul_of_nonneg_left hBc (Real.sqrt_nonneg _)
  have hWA : WA ≤ 9 * Real.sqrt S := by
    calc
      WA ≤ 9 * Real.sqrt (A.card : ℝ) := sum_edgeWeight_le_nine_sqrt ha t A
      _ ≤ 9 * Real.sqrt S := by gcongr
  have hWB : WB ≤ 9 * Real.sqrt (4 * r) := by
    calc
      WB ≤ 9 * Real.sqrt (B.card : ℝ) := sum_edgeWeight_le_nine_sqrt ha t B
      _ ≤ 9 * Real.sqrt (4 * r) := by gcongr
  have hSA0 : 0 ≤ SA := by
    dsimp [SA]
    exact Finset.sum_nonneg (fun i hi => Real.sqrt_nonneg _)
  have hSB0 : 0 ≤ SB := by
    dsimp [SB]
    exact Finset.sum_nonneg (fun i hi => Real.sqrt_nonneg _)
  have hWA0 : 0 ≤ WA := by
    dsimp [WA]
    exact Finset.sum_nonneg (fun i hi => by dsimp [edgeWeight]; positivity)
  have hWB0 : 0 ≤ WB := by
    dsimp [WB]
    exact Finset.sum_nonneg (fun i hi => by dsimp [edgeWeight]; positivity)
  have hR2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h7 : Real.sqrt 7 ≤ 3 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have h7r : Real.sqrt (7 * r) = Real.sqrt 7 * Real.sqrt r :=
    Real.sqrt_mul (by norm_num) r
  have h4r : Real.sqrt (4 * r) = 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num]
  have hx : S / r ≤ 2 * Real.sqrt (S / r) := div_le_two_sqrt_div hS hr hSR
  have hw : Real.sqrt (S / r) = Real.sqrt S / Real.sqrt r := Real.sqrt_div hS r
  have hweight : Real.sqrt (S / r) = dyadicShellWeight2 h ℓ := by
    dsimp [S, r, dyadicShellWeight2]
  have hfactor := sum_ratio_factor
    (u := edgeDistance a t) (v := edgeDistance a t)
    (fun i => (edgeDistance_pos (t := t) ha i).le)
    (fun j => (edgeDistance_pos (t := t) ha j).le) A B (2 ^ ℓ)
  change (∑ p ∈ A ×ˢ B,
    (Real.sqrt (edgeDistance a t p.1 / edgeDistance a t p.2) +
      Real.sqrt (edgeDistance a t p.2 / edgeDistance a t p.1)) /
      ((2 ^ ℓ : ℕ) : ℝ) ^ 2) ≤ _
  rw [hfactor]
  have hprod1 : (1 / ((2 ^ ℓ : ℕ) : ℝ) ^ 2) * SA * WB ≤
      (1 / r ^ 2) * (Real.sqrt (7 * r) * S) * (9 * Real.sqrt (4 * r)) := by
    have hp := mul_le_mul hSA hWB hWB0 (by positivity)
    have hc : 0 ≤ 1 / ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
    have hp' := mul_le_mul_of_nonneg_left hp hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r, mul_assoc] using hp'
  have hprod2 : (1 / ((2 ^ ℓ : ℕ) : ℝ) ^ 2) * WA * SB ≤
      (1 / r ^ 2) * (9 * Real.sqrt S) * (Real.sqrt (7 * r) * (4 * r)) := by
    have hp := mul_le_mul hWA hSB hSB0 (by positivity)
    have hc : 0 ≤ 1 / ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
    have hp' := mul_le_mul_of_nonneg_left hp hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r, mul_assoc] using hp'
  apply (add_le_add hprod1 hprod2).trans
  have hfirst : (1 / r ^ 2) * (Real.sqrt (7 * r) * S) * (9 * Real.sqrt (4 * r)) ≤
      108 * Real.sqrt (S / r) := by
    rw [h7r, h4r]
    have heq : (1 / r ^ 2) * (Real.sqrt 7 * Real.sqrt r * S) *
        (9 * (2 * Real.sqrt r)) = 18 * Real.sqrt 7 * (S / r) := by
      have hs := (Real.sqrt_pos.mpr hr).ne'
      field_simp [hr.ne', hs]
      nlinarith [hR2]
    rw [heq]
    have hx0 : 0 ≤ S / r := div_nonneg hS hr.le
    have h7x := mul_le_mul_of_nonneg_right h7 hx0
    nlinarith only [h7x, hx]
  have hsecond : (1 / r ^ 2) * (9 * Real.sqrt S) *
      (Real.sqrt (7 * r) * (4 * r)) ≤ 108 * Real.sqrt (S / r) := by
    rw [h7r, hw]
    have heq : (1 / r ^ 2) * (9 * Real.sqrt S) *
        (Real.sqrt 7 * Real.sqrt r * (4 * r)) =
        36 * Real.sqrt 7 * (Real.sqrt S / Real.sqrt r) := by
      have hs := (Real.sqrt_pos.mpr hr).ne'
      field_simp [hr.ne', hs]
      rw [show (Real.sqrt r) ^ 2 = r by nlinarith [hR2]]
      ring
    rw [heq]
    have h7w := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (S / r))
    rw [hw] at h7w
    nlinarith only [h7w]
  rw [hweight] at hfirst hsecond
  have hadd := add_le_add hfirst hsecond
  have hw0 : 0 ≤ dyadicShellWeight2 h ℓ := by
    unfold dyadicShellWeight2
    positivity
  exact hadd.trans (by nlinarith [hw0])


/-- Case-free ratio estimate on every base-four endpoint shell. -/
theorem sum_edgeRatioTerm_le_shell {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ) :
    (∑ p ∈ (edgeShellA a₀ h e (2 ^ ℓ)) ×ˢ (edgeShellB J e (2 ^ ℓ)),
      edgeRatioTerm a t (2 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight2 h ℓ := by
  by_cases hcomp : ((2 : ℝ) ^ ℓ) < a ∨
      4 * ((2 : ℝ) ^ ℓ) < abs (abs (e : ℝ) - 2 * t)
  · exact sum_edgeRatioTerm_le_comparable ha a₀ h J e ℓ hcomp
  · apply sum_edgeRatioTerm_le_near ha a₀ h J e ℓ
    push_neg at hcomp
    exact hcomp

end LargestTypicalDegrees.PoissonMean.Base2
