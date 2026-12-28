/-
Verified algebraic components of "The largest and typical degrees of the
symmetric group".

This file is a work in progress on the paper's exact discrete identities.
It deliberately does not state the asymptotic main theorems with unproved
hypotheses or axioms.
-/

import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The fractional-part quadratic in the Sturmian lower bound. -/
noncomputable def roundingQ (m : ℝ) : ℝ :=
  Int.fract m * (1 - Int.fract m)

/-- The coefficient of the linear term in the integer-discrepancy identity. -/
noncomputable def roundingS (m : ℝ) : ℝ :=
  1 - 2 * Int.fract m

/-- The nonnegative integer residual in equation (4.3) of the paper. -/
noncomputable def roundingResidual (N : ℤ) (m : ℝ) : ℝ :=
  ((N : ℝ) - (⌊m⌋ : ℝ)) * ((N : ℝ) - (⌊m⌋ : ℝ) - 1)

/-- Exact integer-rounding identity, equation (4.3). -/
theorem integer_discrepancy (N : ℤ) (m : ℝ) :
    ((N : ℝ) - m) ^ 2 = roundingQ m + roundingS m * ((N : ℝ) - m) +
      roundingResidual N m := by
  simp only [roundingQ, roundingS, roundingResidual, Int.fract]
  ring

/-- Every product of two consecutive integers is nonnegative. -/
theorem int_mul_pred_nonneg (k : ℤ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  by_cases hk : k ≤ 0
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hk1 : (k : ℝ) - 1 ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos hk0 hk1
  · have hkpos : 0 < k := lt_of_not_ge hk
    have hk' : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (0 : ℤ) ≤ k - 1 := by omega
      exact_mod_cast this
    exact mul_nonneg hk0 hk1

theorem roundingResidual_nonneg (N : ℤ) (m : ℝ) : 0 ≤ roundingResidual N m := by
  simpa only [roundingResidual, Int.cast_sub, Int.cast_one] using
    int_mul_pred_nonneg (N - ⌊m⌋)

/-- The residual is zero exactly at two consecutive integers. -/
theorem roundingResidual_eq_zero_iff (N : ℤ) (m : ℝ) :
    roundingResidual N m = 0 ↔ N = ⌊m⌋ ∨ N = ⌊m⌋ + 1 := by
  have hk : ((N : ℝ) - (⌊m⌋ : ℝ)) = ((N - ⌊m⌋ : ℤ) : ℝ) := by norm_num
  rw [roundingResidual, hk]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · left
      have h2 : N - ⌊m⌋ = 0 := by exact_mod_cast h0
      omega
    · right
      have h1 : ((N - ⌊m⌋ : ℤ) : ℝ) = 1 := by linarith
      have h2 : N - ⌊m⌋ = 1 := by exact_mod_cast h1
      omega
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Dropping the nonnegative residual gives the Sturmian lower bound. -/
theorem rounding_lower_bound (N : ℤ) (m : ℝ) :
    roundingQ m + roundingS m * ((N : ℝ) - m) ≤ ((N : ℝ) - m) ^ 2 := by
  rw [integer_discrepancy]
  have := roundingResidual_nonneg N m
  linarith

/-- The residual vanishes at the floor and at the ceiling. -/
theorem roundingResidual_eq_zero_of_mem_floor_ceil {N : ℤ} {m : ℝ}
    (hN : N = ⌊m⌋ ∨ N = ⌈m⌉) : roundingResidual N m = 0 := by
  rw [roundingResidual_eq_zero_iff]
  rcases hN with rfl | hN
  · exact Or.inl rfl
  · by_cases hm : m = (⌊m⌋ : ℝ)
    · have hc : ⌈m⌉ = ⌊m⌋ := by
        calc
          ⌈m⌉ = ⌈(⌊m⌋ : ℝ)⌉ := congrArg Int.ceil hm
          _ = ⌊m⌋ := Int.ceil_intCast _
      left
      omega
    · right
      have hc : ⌈m⌉ = ⌊m⌋ + 1 := by
        apply (Int.ceil_eq_floor_add_one_iff_notMem m).2
        intro hm'
        rcases hm' with ⟨z, hz⟩
        apply hm
        rw [← hz]
        simp
      simpa [hc] using hN

/-- The positive-part tent function `(h - d)₊`, with real values. -/
noncomputable def tent (h d : ℕ) : ℝ := max ((h : ℝ) - (d : ℝ)) 0

/-- The discrete second difference at a positive integer. -/
noncomputable def secondDiff (F : ℕ → ℝ) (h : ℕ) : ℝ :=
  F (h + 1) - 2 * F h + F (h - 1)

/-- The tent decomposition of any kernel constant from `L` onwards.

This is the purely algebraic step behind Proposition 3.3 of the paper. -/
theorem capped_tent_decomposition (F : ℕ → ℝ) (L : ℕ)
    (hF : ∀ k ≥ L, F k = F L) (d : ℕ) :
    F d - F L = ∑ h ∈ Icc 1 L, secondDiff F h * tent h d := by
  by_cases hdL : d ≤ L
  · induction hdL using Nat.decreasingInduction with
    | self =>
        simp only [sub_self]
        apply Eq.symm
        apply sum_eq_zero
        intro h hh
        have hhL : h ≤ L := (mem_Icc.mp hh).2
        have hcast : (h : ℝ) ≤ (L : ℝ) := by exact_mod_cast hhL
        have hnonpos : (h : ℝ) - (L : ℝ) ≤ 0 := by linarith
        rw [tent, max_eq_right hnonpos, mul_zero]
    | of_succ d hd ih =>
        have htent (h : ℕ) : tent h d - tent h (d + 1) =
            if d < h then 1 else 0 := by
          by_cases hdh : d < h
          · have h₁ : (0 : ℝ) ≤ (h : ℝ) - (d : ℝ) := by
              have hdle : d ≤ h := hdh.le
              exact sub_nonneg.mpr (by exact_mod_cast hdle)
            have h₂ : (0 : ℝ) ≤ (h : ℝ) - ((d + 1 : ℕ) : ℝ) := by
              have hdle : d + 1 ≤ h := hdh
              exact sub_nonneg.mpr (by exact_mod_cast hdle)
            rw [tent, tent, max_eq_left h₁, max_eq_left h₂, if_pos hdh]
            push_cast
            ring
          · have hhd : h ≤ d := Nat.le_of_not_gt hdh
            have hcast : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast hhd
            have h₁ : (h : ℝ) - (d : ℝ) ≤ 0 := by linarith
            have h₂ : (h : ℝ) - ((d + 1 : ℕ) : ℝ) ≤ 0 := by
              push_cast
              linarith
            rw [tent, tent, max_eq_right h₁, max_eq_right h₂, if_neg hdh, sub_self]
        have hdiff :
            (∑ h ∈ Icc 1 L, secondDiff F h * tent h d) -
              (∑ h ∈ Icc 1 L, secondDiff F h * tent h (d + 1)) = F d - F (d + 1) := by
          calc
            _ = ∑ h ∈ Icc 1 L, secondDiff F h * (tent h d - tent h (d + 1)) := by
                rw [← sum_sub_distrib]
                apply sum_congr rfl
                intro h hh
                ring
            _ = ∑ h ∈ Icc 1 L, if d < h then secondDiff F h else 0 := by
                apply sum_congr rfl
                intro h hh
                rw [htent]
                by_cases hdh : d < h <;> simp [hdh]
            _ = ∑ h ∈ (Icc 1 L).filter (fun h => d < h), secondDiff F h := by
                rw [sum_filter]
            _ = ∑ h ∈ Icc (d + 1) L, secondDiff F h := by
                apply sum_congr
                · ext h
                  simp only [mem_filter, mem_Icc]
                  omega
                · intro h hh
                  rfl
            _ = F d - F (d + 1) := by
                rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
                change (∑ k ∈ range (L + 1 - (d + 1)), secondDiff F (d + 1 + k)) = _
                have hr : L + 1 - (d + 1) = L - d := by omega
                rw [hr]
                let G : ℕ → ℝ := fun k => F (d + 1 + k) - F (d + k)
                calc
                  (∑ k ∈ range (L - d), secondDiff F (d + 1 + k)) =
                      ∑ k ∈ range (L - d), (G (k + 1) - G k) := by
                        apply sum_congr rfl
                        intro k hk
                        have hkL : k < L - d := mem_range.mp hk
                        simp only [secondDiff, G]
                        have e₁ : d + 1 + k + 1 = d + (k + 1) + 1 := by omega
                        have e₂ : d + 1 + k - 1 = d + k := by omega
                        rw [e₁, e₂]
                        have e₃ : d + (k + 1) = d + 1 + k := by omega
                        have e₄ : d + 1 + (k + 1) = d + 1 + k + 1 := by omega
                        rw [e₃, e₄]
                        ring
                  _ = G (L - d) - G 0 := sum_range_sub G (L - d)
                  _ = F d - F (d + 1) := by
                        simp only [G]
                        have e₁ : d + 1 + (L - d) = L + 1 := by omega
                        have e₂ : d + (L - d) = L := by omega
                        rw [e₁, e₂, hF (L + 1) (by omega)]
                        simp
        have hd' : d + 1 ≤ L := hd
        have ih' := ih
        rw [show F (d + 1) - F L =
          ∑ h ∈ Icc 1 L, secondDiff F h * tent h (d + 1) from ih'] at *
        linarith
  · have hLd : L < d := Nat.lt_of_not_ge hdL
    have hFd : F d = F L := hF d (by omega)
    rw [hFd, sub_self]
    apply Eq.symm
    apply sum_eq_zero
    intro h hh
    have hhL : h ≤ L := (mem_Icc.mp hh).2
    have hcast : (h : ℝ) ≤ (d : ℝ) := by
      have : h ≤ d := hhL.trans hLd.le
      exact_mod_cast this
    have hnonpos : (h : ℝ) - (d : ℝ) ≤ 0 := by linarith
    rw [tent, max_eq_right hnonpos, mul_zero]

/-- `f_L(k) = log (min k L)`, including `f_L(0) = 0`. -/
noncomputable def cappedLog (L k : ℕ) : ℝ := Real.log ((min k L : ℕ) : ℝ)

/-- Equation (3.4): the capped logarithm is a signed sum of tents. -/
theorem cappedLog_tent_decomposition (L d : ℕ) :
    cappedLog L d - Real.log L =
      ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * tent h d := by
  have hcap : ∀ k ≥ L, cappedLog L k = cappedLog L L := by
    intro k hk
    simp [cappedLog, min_eq_right hk]
  simpa [cappedLog] using capped_tent_decomposition (cappedLog L) L hcap d

/-- The positive coefficient `c_h` in the paper. -/
noncomputable def hookCoeff (h : ℕ) : ℝ :=
  Real.log ((h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1))

/-- The coefficient of the boundary tent at `h = L`. -/
noncomputable def boundaryCoeff (L : ℕ) : ℝ :=
  Real.log ((L : ℝ) / ((L : ℝ) - 1))

theorem secondDiff_cappedLog_one {L : ℕ} (hL : 2 ≤ L) :
    secondDiff (cappedLog L) 1 = Real.log 2 := by
  have h₂ : min 2 L = 2 := min_eq_left hL
  have h₁ : min 1 L = 1 := min_eq_left (by omega)
  simp [secondDiff, cappedLog, h₂, h₁]

theorem secondDiff_cappedLog_middle {h L : ℕ} (hh : 2 ≤ h) (hL : h < L) :
    secondDiff (cappedLog L) h = -hookCoeff h := by
  have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hne : (h : ℝ) ≠ 0 := by linarith
  have hm1 : (0 : ℝ) < (h : ℝ) - 1 := by linarith
  have hp1 : (0 : ℝ) < (h : ℝ) + 1 := by linarith
  have hsq : (0 : ℝ) < (h : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((h : ℝ) - 1)]
  have hmins : min (h + 1) L = h + 1 ∧ min h L = h ∧ min (h - 1) L = h - 1 := by
    exact ⟨min_eq_left (by omega), min_eq_left hL.le, min_eq_left (by omega)⟩
  rcases hmins with ⟨hmin₁, hmin₂, hmin₃⟩
  simp only [secondDiff, cappedLog, hmin₁, hmin₂, hmin₃, hookCoeff]
  rw [Real.log_div (pow_ne_zero 2 hne) (ne_of_gt hsq), Real.log_pow]
  have hfactor : (h : ℝ) ^ 2 - 1 = ((h : ℝ) - 1) * ((h : ℝ) + 1) := by ring
  rw [hfactor, Real.log_mul (ne_of_gt hm1) (ne_of_gt hp1)]
  rw [Nat.cast_sub (show 1 ≤ h by omega)]
  push_cast
  ring

theorem secondDiff_cappedLog_boundary {L : ℕ} (hL : 2 ≤ L) :
    secondDiff (cappedLog L) L = -boundaryCoeff L := by
  have hr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hne : (L : ℝ) ≠ 0 := by linarith
  have hm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hmin₁ : min (L + 1) L = L := min_eq_right (Nat.le_succ L)
  have hmin₂ : min (L - 1) L = L - 1 := min_eq_left (by omega)
  simp only [secondDiff, cappedLog, hmin₁, hmin₂, min_self, boundaryCoeff]
  rw [Real.log_div hne (ne_of_gt hm1)]
  rw [Nat.cast_sub (show 1 ≤ L by omega)]
  push_cast
  ring

/-- The tent evaluated at the real distance between two integer sites. -/
noncomputable def intTent (h : ℕ) (i j : ℤ) : ℝ :=
  max ((h : ℝ) - |(i : ℝ) - (j : ℝ)|) 0

/-- A finite box containing the support of a sequence. -/
noncomputable def supportBox (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)

/-- All interval starts whose length-`h` window can meet `supportBox N`. -/
noncomputable def startBox (N : ℕ) (h : ℕ) : Finset ℤ :=
  Icc (-(N : ℤ) - (h : ℤ) + 1) (N : ℤ)

theorem windowStarts (N h : ℕ) {i j : ℤ}
    (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) :
    (startBox N h).filter (fun a =>
      i ∈ Ico a (a + (h : ℤ)) ∧ j ∈ Ico a (a + (h : ℤ))) =
      Icc (max i j - (h : ℤ) + 1) (min i j) := by
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  ext a
  rcases le_total i j with hij | hji
  · simp only [mem_filter, mem_Ico, mem_Icc, startBox, max_eq_right hij,
      min_eq_left hij]
    omega
  · simp only [mem_filter, mem_Ico, mem_Icc, startBox, max_eq_left hji,
      min_eq_right hji]
    omega

theorem card_windowStarts (N h : ℕ) {i j : ℤ}
    (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) :
    ((#((startBox N h).filter (fun a =>
      i ∈ Ico a (a + (h : ℤ)) ∧ j ∈ Ico a (a + (h : ℤ)))) : ℕ) : ℝ) =
      intTent h i j := by
  rw [windowStarts N h hi hj]
  have habscast : |((i - j : ℤ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
    rw [Int.cast_sub]
  by_cases hd : |(i : ℝ) - (j : ℝ)| ≤ (h : ℝ)
  · have hdZ : |i - j| ≤ (h : ℤ) := by
      rw [← habscast] at hd
      exact_mod_cast hd
    have hempty : max i j - (h : ℤ) + 1 ≤ min i j + 1 := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij]
        rw [abs_of_nonpos (sub_nonpos.mpr hij)] at hdZ
        omega
      · rw [max_eq_left hji, min_eq_right hji]
        rw [abs_of_nonneg (sub_nonneg.mpr hji)] at hdZ
        omega
    have hc : ((#(Icc (max i j - (h : ℤ) + 1) (min i j)) : ℕ) : ℤ) =
        min i j + 1 - (max i j - (h : ℤ) + 1) := Int.card_Icc_of_le _ _ hempty
    have hcR : ((#(Icc (max i j - (h : ℤ) + 1) (min i j)) : ℕ) : ℝ) =
        ((min i j + 1 - (max i j - (h : ℤ) + 1) : ℤ) : ℝ) := by exact_mod_cast hc
    have htent : intTent h i j = (h : ℝ) - |(i : ℝ) - (j : ℝ)| := by
      apply max_eq_left
      exact sub_nonneg.mpr hd
    rw [hcR, htent]
    rcases le_total i j with hij | hji
    · have hij' : (i : ℝ) - (j : ℝ) ≤ 0 := by
        have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        linarith
      rw [max_eq_right hij, min_eq_left hij, abs_of_nonpos hij']
      push_cast
      ring
    · have hji' : 0 ≤ (i : ℝ) - (j : ℝ) := by
        have : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
        linarith
      rw [max_eq_left hji, min_eq_right hji, abs_of_nonneg hji']
      push_cast
      ring
  · have hdZ : (h : ℤ) < |i - j| := by
      rw [← habscast] at hd
      exact_mod_cast (lt_of_not_ge hd)
    have hempty : Icc (max i j - (h : ℤ) + 1) (min i j) = ∅ := by
      apply Finset.Icc_eq_empty
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij]
        rw [abs_of_nonpos (sub_nonpos.mpr hij)] at hdZ
        omega
      · rw [max_eq_left hji, min_eq_right hji]
        rw [abs_of_nonneg (sub_nonneg.mpr hji)] at hdZ
        omega
    have htent : intTent h i j = 0 := by
      apply max_eq_right
      have hd' : (h : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := le_of_not_ge hd
      linarith
    rw [hempty]
    simp [htent]

/-- The sum of a sequence over the integer interval `[a, a+h)`. -/
noncomputable def intervalSum (x : ℤ → ℝ) (a : ℤ) (h : ℕ) : ℝ :=
  ∑ i ∈ Ico a (a + (h : ℤ)), x i

/-- The finite sum of squared interval discrepancies at one lag. -/
noncomputable def intervalEnergy (N : ℕ) (h : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ a ∈ startBox N h, (intervalSum x a h) ^ 2

/-- The quadratic form associated with the tent kernel. -/
noncomputable def tentQuadratic (N : ℕ) (h : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, intTent h i j * x i * x j

theorem intervalSum_eq_box {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0) (a : ℤ) (h : ℕ) :
    intervalSum x a h = ∑ i ∈ supportBox N,
      if i ∈ Ico a (a + (h : ℤ)) then x i else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i hiI hiFilter
    by_cases hiB : i ∈ supportBox N
    · exfalso
      apply hiFilter
      exact mem_filter.mpr ⟨hiB, hiI⟩
    · exact hx i hiB

/-- Expanding a squared interval sum gives the tent quadratic form. -/
theorem intervalEnergy_eq_tentQuadratic {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0) (h : ℕ) :
    intervalEnergy N h x = tentQuadratic N h x := by
  unfold intervalEnergy tentQuadratic
  calc
    (∑ a ∈ startBox N h, (intervalSum x a h) ^ 2) =
        ∑ a ∈ startBox N h, ∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
          (if i ∈ Ico a (a + (h : ℤ)) then x i else 0) *
            (if j ∈ Ico a (a + (h : ℤ)) then x j else 0) := by
      apply sum_congr rfl
      intro a ha
      rw [intervalSum_eq_box hx, pow_two, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
    _ = ∑ i ∈ supportBox N, ∑ a ∈ startBox N h, ∑ j ∈ supportBox N,
          (if i ∈ Ico a (a + (h : ℤ)) then x i else 0) *
            (if j ∈ Ico a (a + (h : ℤ)) then x j else 0) := sum_comm
    _ = ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, ∑ a ∈ startBox N h,
          (if i ∈ Ico a (a + (h : ℤ)) then x i else 0) *
            (if j ∈ Ico a (a + (h : ℤ)) then x j else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, intTent h i j * x i * x j := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      calc
        (∑ a ∈ startBox N h,
          (if i ∈ Ico a (a + (h : ℤ)) then x i else 0) *
            (if j ∈ Ico a (a + (h : ℤ)) then x j else 0)) =
            ∑ a ∈ startBox N h, if
              (i ∈ Ico a (a + (h : ℤ)) ∧ j ∈ Ico a (a + (h : ℤ)))
            then x i * x j else 0 := by
          apply sum_congr rfl
          intro a ha
          by_cases hi' : i ∈ Ico a (a + (h : ℤ)) <;>
            by_cases hj' : j ∈ Ico a (a + (h : ℤ)) <;> simp [hi', hj']
        _ = ((#((startBox N h).filter (fun a =>
              i ∈ Ico a (a + (h : ℤ)) ∧ j ∈ Ico a (a + (h : ℤ)))) : ℕ) : ℝ) *
            (x i * x j) := by
          rw [← sum_filter]
          simp
        _ = intTent h i j * x i * x j := by
          rw [card_windowStarts N h hi hj]
          ring

/-- The real cast of `Int.natAbs` is the real absolute value. -/
theorem natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have hz : (z.natAbs : ℤ) = |z| := by simp
  have hzR : ((z.natAbs : ℕ) : ℝ) = ((|z| : ℤ) : ℝ) :=
    congrArg (fun k : ℤ => (k : ℝ)) hz
  rw [hzR, Int.cast_abs]

/-- The capped logarithmic kernel on pairs of integer sites. -/
noncomputable def cappedLogPair (L : ℕ) (i j : ℤ) : ℝ :=
  cappedLog L (i - j).natAbs

theorem intTent_eq_tent (h : ℕ) (i j : ℤ) :
    intTent h i j = tent h (i - j).natAbs := by
  unfold intTent tent
  rw [natAbs_cast_real, Int.cast_sub]

/-- Pairwise form of the capped-logarithm/tent decomposition. -/
theorem cappedLogPair_tent_decomposition (L : ℕ) (i j : ℤ) :
    cappedLogPair L i j - Real.log L =
      ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intTent h i j := by
  rw [cappedLogPair, cappedLog_tent_decomposition]
  apply sum_congr rfl
  intro h hh
  rw [intTent_eq_tent]

/-- The capped logarithmic quadratic form on a finite support box. -/
noncomputable def cappedLogQuadratic (N L : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, cappedLogPair L i j * x i * x j

/-- The tent-energy expansion with second-difference weights. -/
noncomputable def weightedIntervalEnergy (N L : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intervalEnergy N h x

/-- Finite-support, zero-charge form of the capped second-difference identity. -/
theorem cappedLogQuadratic_eq_weightedIntervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) (L : ℕ) :
    cappedLogQuadratic N L x = weightedIntervalEnergy N L x := by
  have hpair (i j : ℤ) : cappedLogPair L i j = Real.log L +
      ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intTent h i j := by
    have h := cappedLogPair_tent_decomposition L i j
    linarith
  have hfactor :
      (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, Real.log L * x i * x j) =
        Real.log L * (∑ i ∈ supportBox N, x i) * (∑ j ∈ supportBox N, x j) := by
    calc
      _ = ∑ i ∈ supportBox N, (Real.log L * x i) * (∑ j ∈ supportBox N, x j) := by
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
      _ = (∑ i ∈ supportBox N, Real.log L * x i) * (∑ j ∈ supportBox N, x j) := by
        rw [sum_mul]
      _ = Real.log L * (∑ i ∈ supportBox N, x i) * (∑ j ∈ supportBox N, x j) := by
        rw [← mul_sum]
  have hconst :
      (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, Real.log L * x i * x j) = 0 := by
    rw [hfactor, hsum]
    ring
  have hswap :
      (∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
        (∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intTent h i j) * x i * x j) =
      ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h *
        (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, intTent h i j * x i * x j) := by
    calc
      _ = ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, ∑ h ∈ Icc 1 L,
          secondDiff (cappedLog L) h * intTent h i j * x i * x j := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        rw [sum_mul, sum_mul]
      _ = ∑ i ∈ supportBox N, ∑ h ∈ Icc 1 L, ∑ j ∈ supportBox N,
          secondDiff (cappedLog L) h * intTent h i j * x i * x j := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ = ∑ h ∈ Icc 1 L, ∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
          secondDiff (cappedLog L) h * intTent h i j * x i * x j := sum_comm
      _ = ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h *
          (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, intTent h i j * x i * x j) := by
        apply sum_congr rfl
        intro h hh
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
  unfold cappedLogQuadratic weightedIntervalEnergy
  calc
    _ = (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, Real.log L * x i * x j) +
        ∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
          (∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intTent h i j) * x i * x j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [hpair]
      ring
    _ = ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h *
        (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, intTent h i j * x i * x j) := by
      rw [hconst, hswap, zero_add]
    _ = ∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intervalEnergy N h x := by
      apply sum_congr rfl
      intro h hh
      change secondDiff (cappedLog L) h * tentQuadratic N h x = _
      rw [intervalEnergy_eq_tentQuadratic hx]

/-- The paper's identity (3.3), before expanding the three weight regimes. -/
theorem neg_cappedLogQuadratic {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) (L : ℕ) :
    -cappedLogQuadratic N L x =
      -(∑ h ∈ Icc 1 L, secondDiff (cappedLog L) h * intervalEnergy N h x) := by
  rw [cappedLogQuadratic_eq_weightedIntervalEnergy hx hsum]
  rfl

/-- At lag one, interval energy is exactly the diagonal quadratic form. -/
theorem intervalEnergy_one (N : ℕ) (x : ℤ → ℝ) :
    intervalEnergy N 1 x = ∑ i ∈ supportBox N, x i ^ 2 := by
  have hIco (a : ℤ) : Ico a (a + 1) = {a} := by
    ext i
    simp only [mem_Ico, mem_singleton]
    omega
  simp [intervalEnergy, startBox, supportBox, intervalSum, hIco]

/-- The three regimes of second-difference weights, summed over all lags. -/
theorem weightedIntervalEnergy_expand (N L : ℕ) (x : ℤ → ℝ) (hL : 2 ≤ L) :
    weightedIntervalEnergy N L x =
      Real.log 2 * (∑ i ∈ supportBox N, x i ^ 2) -
        (∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) -
        boundaryCoeff L * intervalEnergy N L x := by
  have hmid :
      (∑ h ∈ Icc 2 (L - 1), secondDiff (cappedLog L) h * intervalEnergy N h x) =
        -(∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) := by
    calc
      _ = ∑ h ∈ Icc 2 (L - 1), (-hookCoeff h) * intervalEnergy N h x := by
        apply sum_congr rfl
        intro h hh
        have hh' := mem_Icc.mp hh
        rw [secondDiff_cappedLog_middle hh'.1 (by omega)]
      _ = -(∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro h hh
        ring
  have h₁ : Icc 1 L = insert 1 (Icc 2 L) := by
    ext h
    simp only [mem_Icc, mem_insert]
    omega
  have h₂ : Icc 2 L = insert L (Icc 2 (L - 1)) := by
    ext h
    simp only [mem_Icc, mem_insert]
    omega
  have hn₁ : 1 ∉ Icc 2 L := by simp
  have hn₂ : L ∉ Icc 2 (L - 1) := by
    simp only [mem_Icc, not_and, not_le]
    omega
  unfold weightedIntervalEnergy
  rw [h₁, sum_insert hn₁, h₂, sum_insert hn₂, secondDiff_cappedLog_one hL,
    secondDiff_cappedLog_boundary hL, hmid, intervalEnergy_one]
  ring

/-- Equation (3.3): the capped logarithmic quadratic form as squared interval
discrepancies, for any finite-support zero-charge sequence. -/
theorem neg_cappedLogQuadratic_expanded {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) {L : ℕ} (hL : 2 ≤ L) :
    -cappedLogQuadratic N L x =
      -(Real.log 2) * (∑ i ∈ supportBox N, x i ^ 2) +
        (∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) +
        boundaryCoeff L * intervalEnergy N L x := by
  rw [neg_cappedLogQuadratic hx hsum]
  change -weightedIntervalEnergy N L x = _
  rw [weightedIntervalEnergy_expand N L x hL]
  ring

theorem hookCoeff_nonneg {h : ℕ} (hh : 2 ≤ h) : 0 ≤ hookCoeff h := by
  have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hden : (0 : ℝ) < (h : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((h : ℝ) - 1)]
  apply Real.log_nonneg
  rw [le_div_iff₀ hden]
  nlinarith

theorem boundaryCoeff_nonneg {L : ℕ} (hL : 2 ≤ L) : 0 ≤ boundaryCoeff L := by
  have hr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hden : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  apply Real.log_nonneg
  rw [le_div_iff₀ hden]
  linarith

theorem intervalEnergy_nonneg (N h : ℕ) (x : ℤ → ℝ) :
    0 ≤ intervalEnergy N h x := by
  apply sum_nonneg
  intro a ha
  exact sq_nonneg _

theorem middleIntervalEnergy_nonneg (N L : ℕ) (x : ℤ → ℝ) :
    0 ≤ ∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x := by
  apply sum_nonneg
  intro h hh
  exact mul_nonneg (hookCoeff_nonneg (mem_Icc.mp hh).1) (intervalEnergy_nonneg N h x)

/-- Nonnegativity of the capped hook energy after restoring its diagonal term. -/
theorem cappedLogQuadratic_defect_nonneg {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) {L : ℕ} (hL : 2 ≤ L) :
    0 ≤ Real.log 2 * (∑ i ∈ supportBox N, x i ^ 2) - cappedLogQuadratic N L x := by
  have hid := neg_cappedLogQuadratic_expanded hx hsum hL
  have hm := middleIntervalEnergy_nonneg N L x
  have hb := mul_nonneg (boundaryCoeff_nonneg hL) (intervalEnergy_nonneg N L x)
  linarith

/-- The exact binary-centering identity used after Proposition 3.3. -/
theorem binary_centered_sq {eta rho : ℝ} (heta : eta = 0 ∨ eta = 1) :
    (eta - rho) ^ 2 = rho * (1 - rho) + (1 - 2 * rho) * (eta - rho) := by
  rcases heta with rfl | rfl <;> ring

/-! ### The uncapped identity and the infinite-lag limit -/

theorem supportBox_natAbs_sub_le {N : ℕ} {i j : ℤ}
    (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) :
    (i - j).natAbs ≤ 2 * N := by
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hdZ : |i - j| ≤ (2 * N : ℕ) := by
    rw [abs_le]
    constructor <;> push_cast <;> omega
  have hc : ((i - j).natAbs : ℤ) = |i - j| := by simp
  rw [← hc] at hdZ
  exact_mod_cast hdZ

/-- The ordinary logarithmic kernel, with `log 0 = 0` as in the paper. -/
noncomputable def logPair (i j : ℤ) : ℝ := Real.log |(i : ℝ) - (j : ℝ)|

/-- The uncapped logarithmic quadratic form on a finite support box. -/
noncomputable def logQuadratic (N : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, logPair i j * x i * x j

theorem cappedLogPair_eq_logPair {N L : ℕ} {i j : ℤ}
    (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) (hL : 2 * N ≤ L) :
    cappedLogPair L i j = logPair i j := by
  have hd := (supportBox_natAbs_sub_le hi hj).trans hL
  simp only [cappedLogPair, cappedLog, logPair, min_eq_left hd]
  rw [natAbs_cast_real, Int.cast_sub]

theorem cappedLogQuadratic_eq_logQuadratic {N L : ℕ} (x : ℤ → ℝ) (hL : 2 * N ≤ L) :
    cappedLogQuadratic N L x = logQuadratic N x := by
  unfold cappedLogQuadratic logQuadratic
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [cappedLogPair_eq_logPair hi hj hL]

/-- The coefficient-independent quadratic form obtained at large lags. -/
noncomputable def distanceQuadratic (N : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, |(i : ℝ) - (j : ℝ)| * x i * x j

theorem intTent_eq_sub_of_mem_supportBox {N h : ℕ} {i j : ℤ}
    (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) (hh : 2 * N ≤ h) :
    intTent h i j = (h : ℝ) - |(i : ℝ) - (j : ℝ)| := by
  have hdN := supportBox_natAbs_sub_le hi hj
  have hdR : ((i - j).natAbs : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hdN.trans hh
  rw [natAbs_cast_real, Int.cast_sub] at hdR
  exact max_eq_left (sub_nonneg.mpr hdR)

theorem tentQuadratic_eq_neg_distanceQuadratic {x : ℤ → ℝ} {N h : ℕ}
    (hsum : ∑ i ∈ supportBox N, x i = 0) (hh : 2 * N ≤ h) :
    tentQuadratic N h x = -distanceQuadratic N x := by
  have hfactor :
      (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, (h : ℝ) * x i * x j) =
        (h : ℝ) * (∑ i ∈ supportBox N, x i) * (∑ j ∈ supportBox N, x j) := by
    calc
      _ = ∑ i ∈ supportBox N, ((h : ℝ) * x i) * (∑ j ∈ supportBox N, x j) := by
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
      _ = (∑ i ∈ supportBox N, (h : ℝ) * x i) * (∑ j ∈ supportBox N, x j) := by
        rw [sum_mul]
      _ = (h : ℝ) * (∑ i ∈ supportBox N, x i) * (∑ j ∈ supportBox N, x j) := by
        rw [← mul_sum]
  have hpoint (i j : ℤ) (hi : i ∈ supportBox N) (hj : j ∈ supportBox N) :
      intTent h i j * x i * x j =
        (h : ℝ) * x i * x j - |(i : ℝ) - (j : ℝ)| * x i * x j := by
    rw [intTent_eq_sub_of_mem_supportBox hi hj hh]
    ring
  unfold tentQuadratic distanceQuadratic
  calc
    _ = ∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
        ((h : ℝ) * x i * x j - |(i : ℝ) - (j : ℝ)| * x i * x j) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact hpoint i j hi hj
    _ = (∑ i ∈ supportBox N, ∑ j ∈ supportBox N, (h : ℝ) * x i * x j) -
        ∑ i ∈ supportBox N, ∑ j ∈ supportBox N, |(i : ℝ) - (j : ℝ)| * x i * x j := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_sub_distrib]
    _ = -∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
        |(i : ℝ) - (j : ℝ)| * x i * x j := by
      rw [hfactor, hsum]
      ring

theorem intervalEnergy_eq_neg_distanceQuadratic {x : ℤ → ℝ} {N h : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) (hh : 2 * N ≤ h) :
    intervalEnergy N h x = -distanceQuadratic N x := by
  rw [intervalEnergy_eq_tentQuadratic hx]
  exact tentQuadratic_eq_neg_distanceQuadratic hsum hh

theorem hookCoeff_nonneg_all (h : ℕ) : 0 ≤ hookCoeff h := by
  by_cases hh : 2 ≤ h
  · exact hookCoeff_nonneg hh
  · have h' : h = 0 ∨ h = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num [hookCoeff]

theorem hookCoeff_le_two_div_sq (h : ℕ) : hookCoeff h ≤ 2 / (h : ℝ) ^ 2 := by
  by_cases hh : 2 ≤ h
  · have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hpos : (0 : ℝ) < (h : ℝ) := by linarith
    have hden : (0 : ℝ) < (h : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((h : ℝ) - 1)]
    have hratio : 0 < (h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1) := div_pos (sq_pos_of_pos hpos) hden
    calc
      hookCoeff h ≤ (h : ℝ) ^ 2 / ((h : ℝ) ^ 2 - 1) - 1 :=
        Real.log_le_sub_one_of_pos hratio
      _ = 1 / ((h : ℝ) ^ 2 - 1) := by
        field_simp
        ring
      _ ≤ 2 / (h : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hden (sq_pos_of_pos hpos)]
        nlinarith
  · have h' : h = 0 ∨ h = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num [hookCoeff]

theorem summable_hookCoeff : Summable hookCoeff := by
  have hg : Summable (fun h : ℕ => 2 / (h : ℝ) ^ 2) := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by omega)
    simpa [div_eq_mul_inv, mul_assoc] using hs.mul_left (2 : ℝ)
  exact Summable.of_nonneg_of_le (fun h => hookCoeff_nonneg_all h)
    (fun h => hookCoeff_le_two_div_sq h) hg

theorem boundaryCoeff_le_two_div (L : ℕ) : boundaryCoeff L ≤ 2 / (L : ℝ) := by
  by_cases hL : 2 ≤ L
  · have hr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hpos : (0 : ℝ) < L := by linarith
    have hden : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    have hratio : 0 < (L : ℝ) / ((L : ℝ) - 1) := div_pos hpos hden
    calc
      boundaryCoeff L ≤ (L : ℝ) / ((L : ℝ) - 1) - 1 :=
        Real.log_le_sub_one_of_pos hratio
      _ = 1 / ((L : ℝ) - 1) := by
        field_simp
        ring
      _ ≤ 2 / (L : ℝ) := by
        rw [div_le_div_iff₀ hden hpos]
        linarith
  · have h' : L = 0 ∨ L = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num [boundaryCoeff]

theorem boundaryCoeff_nonneg_all (L : ℕ) : 0 ≤ boundaryCoeff L := by
  by_cases hL : 2 ≤ L
  · exact boundaryCoeff_nonneg hL
  · have h' : L = 0 ∨ L = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num [boundaryCoeff]

theorem tendsto_boundaryCoeff : Tendsto boundaryCoeff atTop (𝓝 0) := by
  apply squeeze_zero boundaryCoeff_nonneg_all boundaryCoeff_le_two_div
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  simpa [div_eq_mul_inv, mul_assoc] using ht

/-- The term at lag `h` in the infinite bulk energy. -/
noncomputable def bulkEnergyTerm (N : ℕ) (x : ℤ → ℝ) (h : ℕ) : ℝ :=
  if 2 ≤ h then hookCoeff h * intervalEnergy N h x else 0

/-- The infinite sum of bulk interval energies. -/
noncomputable def totalIntervalEnergy (N : ℕ) (x : ℤ → ℝ) : ℝ :=
  ∑' h, bulkEnergyTerm N x h

theorem summable_hookCoeff_mul_intervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    Summable (fun h => hookCoeff h * intervalEnergy N h x) := by
  rw [← summable_nat_add_iff (2 * N)]
  have hs := ((summable_nat_add_iff (2 * N)).mpr summable_hookCoeff).mul_right
    (-distanceQuadratic N x)
  apply hs.congr
  intro n
  rw [intervalEnergy_eq_neg_distanceQuadratic hx hsum (by omega)]

theorem summable_bulkEnergyTerm {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    Summable (bulkEnergyTerm N x) := by
  apply (summable_hookCoeff_mul_intervalEnergy hx hsum).congr
  intro h
  by_cases hh : 2 ≤ h
  · simp [bulkEnergyTerm, hh]
  · have h' : h = 0 ∨ h = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num [bulkEnergyTerm, hookCoeff]

theorem tendsto_bulkIntervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    Tendsto (fun L => ∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x)
      atTop (𝓝 (totalIntervalEnergy N x)) := by
  have ht := (summable_bulkEnergyTerm hx hsum).hasSum.tendsto_sum_nat
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hset : Icc 2 (L - 1) = (range L).filter (fun h => 2 ≤ h) := by
    ext h
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [hset, sum_filter]
  rfl

theorem tendsto_boundaryIntervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    Tendsto (fun L => boundaryCoeff L * intervalEnergy N L x) atTop (𝓝 0) := by
  have ht := tendsto_boundaryCoeff.mul_const (-distanceQuadratic N x)
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 * N)] with L hL
  rw [intervalEnergy_eq_neg_distanceQuadratic hx hsum hL]

/-- Equation (3.4): the uncapped logarithmic quadratic form is the infinite
sum of squared interval discrepancies, for finite-support zero-charge `x`. -/
theorem neg_logQuadratic_eq_totalIntervalEnergy {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i, i ∉ supportBox N → x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) :
    -logQuadratic N x =
      -(Real.log 2) * (∑ i ∈ supportBox N, x i ^ 2) + totalIntervalEnergy N x := by
  have hcap : Tendsto (fun L => cappedLogQuadratic N L x) atTop (𝓝 (logQuadratic N x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 * N)] with L hL
    exact (cappedLogQuadratic_eq_logQuadratic x hL).symm
  have hleft : Tendsto (fun L => -cappedLogQuadratic N L x) atTop (𝓝 (-logQuadratic N x)) :=
    hcap.neg
  have hright : Tendsto (fun L =>
      -(Real.log 2) * (∑ i ∈ supportBox N, x i ^ 2) +
        (∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) +
        boundaryCoeff L * intervalEnergy N L x) atTop
      (𝓝 (-(Real.log 2) * (∑ i ∈ supportBox N, x i ^ 2) +
        totalIntervalEnergy N x + 0)) :=
    ((tendsto_const_nhds.add (tendsto_bulkIntervalEnergy hx hsum)).add
      (tendsto_boundaryIntervalEnergy hx hsum))
  have heq : (fun L =>
      -(Real.log 2) * (∑ i ∈ supportBox N, x i ^ 2) +
        (∑ h ∈ Icc 2 (L - 1), hookCoeff h * intervalEnergy N h x) +
        boundaryCoeff L * intervalEnergy N L x) =ᶠ[atTop]
      (fun L => -cappedLogQuadratic N L x) := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    exact (neg_cappedLogQuadratic_expanded hx hsum hL).symm
  have hright' := hright.congr' heq
  have hu := tendsto_nhds_unique hleft hright'
  simpa using hu

/-! ### Deterministic balanced sequences -/

/-- The cumulative sum of an integer sequence, normalized to vanish at zero. -/
def partialSums (eta : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ i ∈ range n, eta i
  | .negSucc n => -∑ i ∈ range (n + 1), eta (-(i + 1 : ℕ))

@[simp] theorem partialSums_zero (eta : ℤ → ℤ) : partialSums eta 0 = 0 := by
  simp [partialSums]

theorem partialSums_step (eta : ℤ → ℤ) (j : ℤ) :
    partialSums eta (j + 1) - partialSums eta j = eta j := by
  cases j with
  | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) by
        simp [Int.ofNat_eq_natCast]]
      simp [partialSums, sum_range_succ]
  | negSucc n =>
      cases n with
      | zero =>
          rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by
            simp [Int.negSucc_eq, Int.ofNat_eq_natCast]]
          simp [partialSums]
      | succ n =>
          rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by
            simp [Int.negSucc_eq]]
          simp only [partialSums, sum_range_succ, Int.negSucc_eq]
          push_cast
          ring

theorem sum_Ico_eq_partialSums_diff (eta : ℤ → ℤ) (r : ℤ) (h : ℕ) :
    (∑ i ∈ Ico r (r + (h : ℤ)), eta i) =
      partialSums eta (r + h) - partialSums eta r := by
  induction h with
  | zero => simp
  | succ h ih =>
      have hset : Ico r (r + ((h + 1 : ℕ) : ℤ)) =
          insert (r + (h : ℤ)) (Ico r (r + (h : ℤ))) := by
        ext i
        simp only [mem_Ico, mem_insert]
        push_cast
        omega
      rw [hset, sum_insert (by simp), ih]
      have hs : partialSums eta (r + ((h + 1 : ℕ) : ℤ)) -
          partialSums eta (r + (h : ℤ)) = eta (r + (h : ℤ)) := by
        have hid : r + ((h + 1 : ℕ) : ℤ) = r + (h : ℤ) + 1 := by
          push_cast
          ring
        rw [hid]
        exact partialSums_step eta (r + (h : ℤ))
      push_cast at hs ⊢
      omega

/-- Every interval particle count is one of the two adjacent integers. -/
def TwoValueBalanced (eta : ℤ → ℤ) (p : ℝ) : Prop :=
  ∀ (r : ℤ) (h : ℕ), 0 < h →
    (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌊(h : ℝ) * p⌋ ∨
    (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌈(h : ℝ) * p⌉

theorem irrational_mul_intCast_ne_intCast {p : ℝ} (hp : Irrational p)
    {a : ℤ} (ha : a ≠ 0) (z : ℤ) : (a : ℝ) * p ≠ (z : ℝ) := by
  intro heq
  have hne : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  apply hp.ne_rational z a
  apply (eq_div_iff hne).2
  calc
    p * (a : ℝ) = (a : ℝ) * p := mul_comm _ _
    _ = (z : ℝ) := heq

theorem balanced_discrepancy_interval {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (r : ℤ) (h : ℕ) (hh : 0 < h) :
    |(((partialSums eta (r + h) - partialSums eta r : ℤ) : ℝ) - (h : ℝ) * p)| < 1 := by
  have hsum := sum_Ico_eq_partialSums_diff eta r h
  have hyint : (h : ℝ) * p ∉ Set.range Int.cast := by
    intro hy
    rcases hy with ⟨z, hz⟩
    have hne : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
    have := irrational_mul_intCast_ne_intCast hp (a := (h : ℤ)) hne z
    apply this
    exact hz.symm
  have hceil : ⌈(h : ℝ) * p⌉ = ⌊(h : ℝ) * p⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).2 hyint
  rcases hb r h hh with hfloor | hceilval
  · have hi : partialSums eta (r + h) - partialSums eta r = ⌊(h : ℝ) * p⌋ := by
      rw [← hsum]
      exact hfloor
    rw [hi]
    have heq : ((⌊(h : ℝ) * p⌋ : ℝ) - (h : ℝ) * p) = -Int.fract ((h : ℝ) * p) := by
      have := Int.floor_add_fract ((h : ℝ) * p)
      linarith
    rw [heq, abs_neg, abs_of_nonneg (Int.fract_nonneg _)]
    exact Int.fract_lt_one _
  · have hi : partialSums eta (r + h) - partialSums eta r = ⌈(h : ℝ) * p⌉ := by
      rw [← hsum]
      exact hceilval
    rw [hi, hceil]
    have heq : (((⌊(h : ℝ) * p⌋ + 1 : ℤ) : ℝ) - (h : ℝ) * p) =
        1 - Int.fract ((h : ℝ) * p) := by
      have := Int.floor_add_fract ((h : ℝ) * p)
      push_cast
      linarith
    rw [heq, abs_of_nonneg (by have := Int.fract_lt_one ((h : ℝ) * p); linarith)]
    have hpos : 0 < Int.fract ((h : ℝ) * p) := by
      apply Int.fract_pos.mpr
      intro heq
      apply hyint
      exact ⟨⌊(h : ℝ) * p⌋, heq.symm⟩
    linarith

/-- The centered cumulative sum `N_j - jp`. -/
noncomputable def sturmDiscrepancy (eta : ℤ → ℤ) (p : ℝ) (j : ℤ) : ℝ :=
  (partialSums eta j : ℝ) - (j : ℝ) * p

theorem balanced_discrepancy_pair {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j r : ℤ) :
    |sturmDiscrepancy eta p j - sturmDiscrepancy eta p r| < 1 := by
  have hcase (a b : ℤ) (hab : a ≤ b) :
      |sturmDiscrepancy eta p b - sturmDiscrepancy eta p a| < 1 := by
    by_cases heq : a = b
    · subst b
      simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      let h : ℕ := (b - a).toNat
      have hh : 0 < h := by
        simp only [h]
        omega
      have hsum : a + (h : ℤ) = b := by
        simp only [h]
        omega
      have hd := balanced_discrepancy_interval hp hb a h hh
      rw [hsum] at hd
      have hc : (h : ℝ) = (b : ℝ) - (a : ℝ) := by
        have hi : (h : ℤ) = b - a := by omega
        exact_mod_cast hi
      rw [hc] at hd
      convert hd using 1
      simp only [sturmDiscrepancy]
      push_cast
      ring
  rcases le_total j r with hjr | hrj
  · rw [abs_sub_comm]
    exact hcase j r hjr
  · exact hcase r j hrj

/-- The supremum of the centered cumulative sums. -/
noncomputable def sturmBeta (eta : ℤ → ℤ) (p : ℝ) : ℝ :=
  sSup (Set.range (sturmDiscrepancy eta p))

theorem balanced_bddAbove {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) :
    BddAbove (Set.range (sturmDiscrepancy eta p)) := by
  refine ⟨sturmDiscrepancy eta p 0 + 1, ?_⟩
  rintro y ⟨j, rfl⟩
  have hd := balanced_discrepancy_pair hp hb j 0
  rw [abs_lt] at hd
  linarith

theorem balanced_discrepancy_le_beta {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j : ℤ) :
    sturmDiscrepancy eta p j ≤ sturmBeta eta p := by
  exact le_csSup (balanced_bddAbove hp hb) ⟨j, rfl⟩

theorem balanced_beta_le_discrepancy_add_one {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j : ℤ) :
    sturmBeta eta p ≤ sturmDiscrepancy eta p j + 1 := by
  unfold sturmBeta
  apply csSup_le (Set.range_nonempty (sturmDiscrepancy eta p))
  rintro y ⟨r, rfl⟩
  have hd := balanced_discrepancy_pair hp hb r j
  rw [abs_lt] at hd
  linarith

/-- Away from an exceptional integer point, the cumulative sum is a floor. -/
theorem balanced_floor_formula {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j : ℤ)
    (hj : (j : ℝ) * p + sturmBeta eta p ∉ Set.range Int.cast) :
    partialSums eta j = ⌊(j : ℝ) * p + sturmBeta eta p⌋ := by
  symm
  apply Int.floor_eq_iff.mpr
  constructor
  · have hd := balanced_discrepancy_le_beta hp hb j
    unfold sturmDiscrepancy at hd
    linarith
  · have hd := balanced_beta_le_discrepancy_add_one hp hb j
    have hle : (j : ℝ) * p + sturmBeta eta p ≤ (partialSums eta j : ℝ) + 1 := by
      unfold sturmDiscrepancy at hd
      linarith
    apply lt_of_le_of_ne hle
    intro heq
    apply hj
    refine ⟨partialSums eta j + 1, ?_⟩
    push_cast
    exact heq.symm

/-- There is at most one exceptional index for an irrational density. -/
theorem balanced_exceptional_unique {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (_hb : TwoValueBalanced eta p) {j k : ℤ}
    (hj : (j : ℝ) * p + sturmBeta eta p ∈ Set.range Int.cast)
    (hk : (k : ℝ) * p + sturmBeta eta p ∈ Set.range Int.cast) : j = k := by
  rcases hj with ⟨z, hz⟩
  rcases hk with ⟨w, hw⟩
  by_contra hne
  have hne' : j - k ≠ 0 := sub_ne_zero.mpr hne
  have hpne := irrational_mul_intCast_ne_intCast hp hne' (z - w)
  apply hpne
  push_cast
  linarith

theorem balanced_exceptional_subsingleton {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) :
    Set.Subsingleton {j : ℤ | (j : ℝ) * p + sturmBeta eta p ∈ Set.range Int.cast} := by
  intro j hj k hk
  exact balanced_exceptional_unique hp hb hj hk

/-- The phase in `[0,1)` associated with the supremum construction. -/
noncomputable def sturmTheta (eta : ℤ → ℤ) (p : ℝ) : ℝ :=
  Int.fract (sturmBeta eta p)

theorem balanced_floor_formula_theta {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j : ℤ)
    (hj : (j : ℝ) * p + sturmBeta eta p ∉ Set.range Int.cast) :
    partialSums eta j = ⌊(j : ℝ) * p + sturmTheta eta p⌋ + ⌊sturmBeta eta p⌋ := by
  rw [balanced_floor_formula hp hb j hj]
  have hbeta : ((⌊sturmBeta eta p⌋ : ℝ) + sturmTheta eta p) = sturmBeta eta p :=
    Int.floor_add_fract _
  have heq : (j : ℝ) * p + sturmBeta eta p =
      ((j : ℝ) * p + sturmTheta eta p) + (⌊sturmBeta eta p⌋ : ℝ) := by
    linarith
  rw [heq, Int.floor_add_intCast]

/-- The mechanical Sturmian formula, valid unless either endpoint is the unique
exceptional index. -/
theorem balanced_eta_eq_floor_sub_floor {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) (j : ℤ)
    (hj : (j : ℝ) * p + sturmBeta eta p ∉ Set.range Int.cast)
    (hj1 : ((j + 1 : ℤ) : ℝ) * p + sturmBeta eta p ∉ Set.range Int.cast) :
    eta j = ⌊((j + 1 : ℤ) : ℝ) * p + sturmTheta eta p⌋ -
      ⌊(j : ℝ) * p + sturmTheta eta p⌋ := by
  rw [← partialSums_step eta j, balanced_floor_formula_theta hp hb j hj,
    balanced_floor_formula_theta hp hb (j + 1) hj1]
  ring

end LargestTypicalDegrees
