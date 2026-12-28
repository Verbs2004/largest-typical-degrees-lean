/-
Weighted ratio sums on finite base-four endpoint shells.
-/
import EdgeShellBasic
import DyadicShellSum

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- Ratio part of the squared-kernel majorant, on the `r`-shell. -/
noncomputable def edgeRatioTerm (a t : ℝ) (r : ℕ) (i j : ℤ) : ℝ :=
  (Real.sqrt (edgeDistance a t i / edgeDistance a t j) +
    Real.sqrt (edgeDistance a t j / edgeDistance a t i)) / (r : ℝ) ^ 2

lemma edgeDistance_pos {a t : ℝ} (ha : 1 ≤ a) (m : ℤ) :
    0 < edgeDistance a t m := by
  dsimp [edgeDistance]
  positivity

lemma sqrt_ratio_le_three_of_le_five {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 5 * y) (hyx : y ≤ 5 * x) :
    Real.sqrt (x / y) + Real.sqrt (y / x) ≤ 6 := by
  have hxy' : x / y ≤ 5 := (div_le_iff₀ hy).2 hxy
  have hyx' : y / x ≤ 5 := (div_le_iff₀ hx).2 hyx
  have h5 : Real.sqrt 5 ≤ 3 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have h₁ := (Real.sqrt_le_sqrt hxy').trans h5
  have h₂ := (Real.sqrt_le_sqrt hyx').trans h5
  linarith

/-- On a comparable shell, both edge-scale ratios are at most five. -/
lemma edgeRatio_le_six_of_comparable {a t : ℝ} (ha : 1 ≤ a) {e i j : ℤ} {r : ℕ}
    (hr : 0 < (r : ℝ))
    (hcomp : (r : ℝ) < a ∨ 4 * (r : ℝ) < abs (abs (e : ℝ) - 2 * t))
    (hi : |(i : ℝ) - (e : ℝ)| < 2 * (r : ℝ))
    (hj : |(j : ℝ) - (e : ℝ)| < 2 * (r : ℝ)) :
    Real.sqrt (edgeDistance a t i / edgeDistance a t j) +
      Real.sqrt (edgeDistance a t j / edgeDistance a t i) ≤ 6 := by
  have hdi := edgeDistance_pos (t := t) ha i
  have hdj := edgeDistance_pos (t := t) ha j
  have hde := edgeDistance_pos (t := t) ha e
  have hni := edgeDistance_near (a := a) (t := t) (r := 2 * (r : ℝ))
    (by positivity) hi.le
  have hnj := edgeDistance_near (a := a) (t := t) (r := 2 * (r : ℝ))
    (by positivity) hj.le
  have hfive : edgeDistance a t i ≤ 5 * edgeDistance a t j ∧
      edgeDistance a t j ≤ 5 * edgeDistance a t i := by
    rcases hcomp with hsmall | hfar
    · have hai : a ≤ edgeDistance a t i := by
        have habs := abs_nonneg (abs (i : ℝ) - 2 * t)
        dsimp [edgeDistance]
        linarith
      have haj : a ≤ edgeDistance a t j := by
        have habs := abs_nonneg (abs (j : ℝ) - 2 * t)
        dsimp [edgeDistance]
        linarith
      constructor <;> dsimp [edgeDistance] at hni hnj hai haj ⊢ <;> nlinarith
    · have hrawi : 2 * (r : ℝ) ≤ abs (abs (i : ℝ) - 2 * t) := by
        have h₁ : |abs (i : ℝ) - abs (e : ℝ)| ≤ |(i : ℝ) - (e : ℝ)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        have h₂ : |abs (abs (i : ℝ) - 2 * t) - abs (abs (e : ℝ) - 2 * t)| ≤
            |abs (i : ℝ) - abs (e : ℝ)| := by
          have h := abs_abs_sub_abs_le_abs_sub
            (abs (i : ℝ) - 2 * t) (abs (e : ℝ) - 2 * t)
          have heq : (abs (i : ℝ) - 2 * t) - (abs (e : ℝ) - 2 * t) =
              abs (i : ℝ) - abs (e : ℝ) := by ring
          rw [heq] at h
          exact h
        have hb := abs_le.mp (h₂.trans (h₁.trans hi.le))
        linarith
      have hrawj : 2 * (r : ℝ) ≤ abs (abs (j : ℝ) - 2 * t) := by
        have h₁ : |abs (j : ℝ) - abs (e : ℝ)| ≤ |(j : ℝ) - (e : ℝ)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        have h₂ : |abs (abs (j : ℝ) - 2 * t) - abs (abs (e : ℝ) - 2 * t)| ≤
            |abs (j : ℝ) - abs (e : ℝ)| := by
          have h := abs_abs_sub_abs_le_abs_sub
            (abs (j : ℝ) - 2 * t) (abs (e : ℝ) - 2 * t)
          have heq : (abs (j : ℝ) - 2 * t) - (abs (e : ℝ) - 2 * t) =
              abs (j : ℝ) - abs (e : ℝ) := by ring
          rw [heq] at h
          exact h
        have hb := abs_le.mp (h₂.trans (h₁.trans hj.le))
        linarith
      have hthree : edgeDistance a t i ≤ 3 * edgeDistance a t j ∧
          edgeDistance a t j ≤ 3 * edgeDistance a t i := by
        dsimp [edgeDistance] at hni hnj hdi hdj hde ⊢
        constructor <;> nlinarith
      constructor <;> nlinarith [hthree.1, hthree.2]
  exact sqrt_ratio_le_three_of_le_five hdi hdj hfive.1 hfive.2

lemma div_le_two_sqrt_div {S R : ℝ} (hS : 0 ≤ S) (hR : 0 < R)
    (hSR : S ≤ 4 * R) : S / R ≤ 2 * Real.sqrt (S / R) := by
  have hw : 0 ≤ Real.sqrt (S / R) := Real.sqrt_nonneg _
  have hw2 : (Real.sqrt (S / R)) ^ 2 = S / R :=
    Real.sq_sqrt (div_nonneg hS hR.le)
  have hwle : Real.sqrt (S / R) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · exact (div_le_iff₀ hR).2 (by nlinarith [hSR])
  nlinarith

lemma sum_sqrt_edgeDistance_le {a t : ℝ} (ha : 1 ≤ a) {e : ℤ} {r : ℕ}
    (hr : 0 < (r : ℝ)) (hu : a ≤ (r : ℝ))
    (he : abs (abs (e : ℝ) - 2 * t) ≤ 4 * (r : ℝ)) (A : Finset ℤ)
    (hA : ∀ m ∈ A, |(m : ℝ) - (e : ℝ)| < 2 * (r : ℝ)) :
    (∑ m ∈ A, Real.sqrt (edgeDistance a t m)) ≤
      Real.sqrt (7 * (r : ℝ)) * (A.card : ℝ) := by
  calc
    _ ≤ A.card • Real.sqrt (7 * (r : ℝ)) := by
      apply Finset.sum_le_card_nsmul
      intro m hm
      exact Real.sqrt_le_sqrt (edgeDistance_le_seven_mul hu he (hA m hm))
    _ = Real.sqrt (7 * (r : ℝ)) * (A.card : ℝ) := by rw [nsmul_eq_mul]; ring

/-- Comparable-shell estimate with the common dyadic majorant. -/
theorem sum_edgeRatioTerm_le_comparable {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ)
    (hcomp : ((4 : ℝ) ^ ℓ) < a ∨
      4 * ((4 : ℝ) ^ ℓ) < abs (abs (e : ℝ) - 2 * t)) :
    (∑ p ∈ (edgeShellA a₀ h e (4 ^ ℓ)) ×ˢ (edgeShellB J e (4 ^ ℓ)),
      edgeRatioTerm a t (4 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight h ℓ := by
  let r : ℝ := (4 : ℝ) ^ ℓ
  let A := edgeShellA a₀ h e (4 ^ ℓ)
  let B := edgeShellB J e (4 ^ ℓ)
  let S : ℝ := (min h (4 * 4 ^ ℓ) : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by positivity
  have hSR : S ≤ 4 * r := by
    dsimp [S, r]
    exact_mod_cast (min_le_right h (4 * 4 ^ ℓ))
  have hpoint : ∀ p ∈ A ×ˢ B, edgeRatioTerm a t (4 ^ ℓ) p.1 p.2 ≤ 6 / r ^ 2 := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hi := (mem_edgeShellA hp'.1).2
    have hj := (mem_edgeShellB hp'.2).2
    have hcomp' : (((4 ^ ℓ : ℕ) : ℝ) < a) ∨
        4 * ((4 ^ ℓ : ℕ) : ℝ) < abs (abs (e : ℝ) - 2 * t) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcomp
    have h := edgeRatio_le_six_of_comparable (t := t) ha
      (by positivity : (0 : ℝ) < ((4 ^ ℓ : ℕ) : ℝ)) hcomp' hi hj
    simp only [edgeRatioTerm, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right h (sq_nonneg r)
  have hsum : (∑ p ∈ A ×ˢ B, edgeRatioTerm a t (4 ^ ℓ) p.1 p.2) ≤
      6 * ((A.card : ℝ) * (B.card : ℝ)) / r ^ 2 := by
    calc
      _ ≤ (A ×ˢ B).card • (6 / r ^ 2) := Finset.sum_le_card_nsmul _ _ _ hpoint
      _ = 6 * ((A.card : ℝ) * (B.card : ℝ)) / r ^ 2 := by
        rw [nsmul_eq_mul, Finset.card_product]
        push_cast
        ring
  have hAc : (A.card : ℝ) ≤ S := by
    dsimp [A, S]
    exact_mod_cast card_edgeShellA_le_min a₀ h e (4 ^ ℓ)
  have hBc : (B.card : ℝ) ≤ 4 * r := by
    dsimp [B, r]
    exact_mod_cast card_edgeShellB_le_window J e (4 ^ ℓ)
  have hcard : (A.card : ℝ) * (B.card : ℝ) ≤ S * (4 * r) := by
    exact mul_le_mul hAc hBc (by positivity) hS
  have hx : S / r ≤ 2 * Real.sqrt (S / r) := div_le_two_sqrt_div hS hr hSR
  have hweight : Real.sqrt (S / r) = dyadicShellWeight h ℓ := by
    dsimp [S, r, dyadicShellWeight]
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

/-- Exact factorization of the two ratio sums over a finite product. -/
lemma sum_ratio_factor {u v : ℤ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (A B : Finset ℤ) (r : ℕ) :
    (∑ p ∈ A ×ˢ B, (Real.sqrt (u p.1 / v p.2) +
      Real.sqrt (v p.2 / u p.1)) / (r : ℝ) ^ 2) =
      (1 / (r : ℝ) ^ 2) * (∑ i ∈ A, Real.sqrt (u i)) *
          (∑ j ∈ B, 1 / Real.sqrt (v j)) +
        (1 / (r : ℝ) ^ 2) * (∑ i ∈ A, 1 / Real.sqrt (u i)) *
          (∑ j ∈ B, Real.sqrt (v j)) := by
  classical
  let c : ℝ := 1 / (r : ℝ) ^ 2
  let F : ℤ → ℤ → ℝ := fun i j => c * Real.sqrt (u i) * (1 / Real.sqrt (v j))
  let G : ℤ → ℤ → ℝ := fun i j => c * (1 / Real.sqrt (u i)) * Real.sqrt (v j)
  have hF : (∑ i ∈ A, ∑ j ∈ B, F i j) =
      c * (∑ i ∈ A, Real.sqrt (u i)) * (∑ j ∈ B, 1 / Real.sqrt (v j)) := by
    calc
      _ = ∑ i ∈ A, (c * Real.sqrt (u i)) * (∑ j ∈ B, 1 / Real.sqrt (v j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = (∑ i ∈ A, c * Real.sqrt (u i)) * (∑ j ∈ B, 1 / Real.sqrt (v j)) := by
        rw [← Finset.sum_mul]
      _ = c * (∑ i ∈ A, Real.sqrt (u i)) * (∑ j ∈ B, 1 / Real.sqrt (v j)) := by
        rw [← Finset.mul_sum]
  have hG : (∑ i ∈ A, ∑ j ∈ B, G i j) =
      c * (∑ i ∈ A, 1 / Real.sqrt (u i)) * (∑ j ∈ B, Real.sqrt (v j)) := by
    calc
      _ = ∑ i ∈ A, (c * (1 / Real.sqrt (u i))) * (∑ j ∈ B, Real.sqrt (v j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = (∑ i ∈ A, c * (1 / Real.sqrt (u i))) * (∑ j ∈ B, Real.sqrt (v j)) := by
        rw [← Finset.sum_mul]
      _ = c * (∑ i ∈ A, 1 / Real.sqrt (u i)) * (∑ j ∈ B, Real.sqrt (v j)) := by
        rw [← Finset.mul_sum]
  calc
    (∑ p ∈ A ×ˢ B, (Real.sqrt (u p.1 / v p.2) +
        Real.sqrt (v p.2 / u p.1)) / (r : ℝ) ^ 2) =
        ∑ i ∈ A, ∑ j ∈ B, (Real.sqrt (u i / v j) +
          Real.sqrt (v j / u i)) / (r : ℝ) ^ 2 := Finset.sum_product _ _ _
    _ = ∑ i ∈ A, ∑ j ∈ B, (F i j + G i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [F, G, c]
      rw [Real.sqrt_div (hu i), Real.sqrt_div (hv j)]
      ring
    _ = (∑ i ∈ A, ∑ j ∈ B, F i j) + (∑ i ∈ A, ∑ j ∈ B, G i j) := by
      simp_rw [Finset.sum_add_distrib]
    _ = _ := by rw [hF, hG]

/-- Near-edge shells have the same dyadic majorant as comparable shells. -/
theorem sum_edgeRatioTerm_le_near {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ)
    (hnear : a ≤ ((4 : ℝ) ^ ℓ) ∧
      abs (abs (e : ℝ) - 2 * t) ≤ 4 * ((4 : ℝ) ^ ℓ)) :
    (∑ p ∈ (edgeShellA a₀ h e (4 ^ ℓ)) ×ˢ (edgeShellB J e (4 ^ ℓ)),
      edgeRatioTerm a t (4 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight h ℓ := by
  let r : ℝ := (4 : ℝ) ^ ℓ
  let A := edgeShellA a₀ h e (4 ^ ℓ)
  let B := edgeShellB J e (4 ^ ℓ)
  let S : ℝ := (min h (4 * 4 ^ ℓ) : ℝ)
  let SA := ∑ i ∈ A, Real.sqrt (edgeDistance a t i)
  let SB := ∑ j ∈ B, Real.sqrt (edgeDistance a t j)
  let WA := ∑ i ∈ A, edgeWeight a t i
  let WB := ∑ j ∈ B, edgeWeight a t j
  have hr : 0 < r := by dsimp [r]; positivity
  have hS : 0 ≤ S := by positivity
  have hSR : S ≤ 4 * r := by
    dsimp [S, r]
    exact_mod_cast (min_le_right h (4 * 4 ^ ℓ))
  have hAc : (A.card : ℝ) ≤ S := by
    dsimp [A, S]
    exact_mod_cast card_edgeShellA_le_min a₀ h e (4 ^ ℓ)
  have hBc : (B.card : ℝ) ≤ 4 * r := by
    dsimp [B, r]
    exact_mod_cast card_edgeShellB_le_window J e (4 ^ ℓ)
  have hAwin : ∀ m ∈ A, |(m : ℝ) - (e : ℝ)| < 2 * r := by
    intro m hm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using (mem_edgeShellA hm).2
  have hBwin : ∀ m ∈ B, |(m : ℝ) - (e : ℝ)| < 2 * r := by
    intro m hm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using (mem_edgeShellB hm).2
  have hnear' : a ≤ r ∧ abs (abs (e : ℝ) - 2 * t) ≤ 4 * r := hnear
  have hSA : SA ≤ Real.sqrt (7 * r) * S := by
    have h := sum_sqrt_edgeDistance_le (t := t) (r := 4 ^ ℓ) ha
      (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hnear'.2) A
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat, r] using hAwin)
    calc
      SA ≤ Real.sqrt (7 * r) * (A.card : ℝ) := by
        simpa only [SA, Nat.cast_pow, Nat.cast_ofNat, r] using h
      _ ≤ Real.sqrt (7 * r) * S :=
        mul_le_mul_of_nonneg_left hAc (Real.sqrt_nonneg _)
  have hSB : SB ≤ Real.sqrt (7 * r) * (4 * r) := by
    have h := sum_sqrt_edgeDistance_le (t := t) (r := 4 ^ ℓ) ha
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
  have hweight : Real.sqrt (S / r) = dyadicShellWeight h ℓ := by
    dsimp [S, r, dyadicShellWeight]
  have hfactor := sum_ratio_factor
    (u := edgeDistance a t) (v := edgeDistance a t)
    (fun i => (edgeDistance_pos (t := t) ha i).le)
    (fun j => (edgeDistance_pos (t := t) ha j).le) A B (4 ^ ℓ)
  change (∑ p ∈ A ×ˢ B,
    (Real.sqrt (edgeDistance a t p.1 / edgeDistance a t p.2) +
      Real.sqrt (edgeDistance a t p.2 / edgeDistance a t p.1)) /
      ((4 ^ ℓ : ℕ) : ℝ) ^ 2) ≤ _
  rw [hfactor]
  have hprod1 : (1 / ((4 ^ ℓ : ℕ) : ℝ) ^ 2) * SA * WB ≤
      (1 / r ^ 2) * (Real.sqrt (7 * r) * S) * (9 * Real.sqrt (4 * r)) := by
    have hp := mul_le_mul hSA hWB hWB0 (by positivity)
    have hc : 0 ≤ 1 / ((4 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
    have hp' := mul_le_mul_of_nonneg_left hp hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat, r, mul_assoc] using hp'
  have hprod2 : (1 / ((4 ^ ℓ : ℕ) : ℝ) ^ 2) * WA * SB ≤
      (1 / r ^ 2) * (9 * Real.sqrt S) * (Real.sqrt (7 * r) * (4 * r)) := by
    have hp := mul_le_mul hWA hSB hSB0 (by positivity)
    have hc : 0 ≤ 1 / ((4 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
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
  have hw0 : 0 ≤ dyadicShellWeight h ℓ := by
    unfold dyadicShellWeight
    positivity
  exact hadd.trans (by nlinarith [hw0])

/-- Case-free ratio estimate on every base-four endpoint shell. -/
theorem sum_edgeRatioTerm_le_shell {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (J : Finset ℤ) (e : ℤ) (ℓ : ℕ) :
    (∑ p ∈ (edgeShellA a₀ h e (4 ^ ℓ)) ×ˢ (edgeShellB J e (4 ^ ℓ)),
      edgeRatioTerm a t (4 ^ ℓ) p.1 p.2) ≤
      256 * dyadicShellWeight h ℓ := by
  by_cases hcomp : ((4 : ℝ) ^ ℓ) < a ∨
      4 * ((4 : ℝ) ^ ℓ) < abs (abs (e : ℝ) - 2 * t)
  · exact sum_edgeRatioTerm_le_comparable ha a₀ h J e ℓ hcomp
  · apply sum_edgeRatioTerm_le_near ha a₀ h J e ℓ
    push_neg at hcomp
    exact hcomp

end LargestTypicalDegrees.PoissonMean
