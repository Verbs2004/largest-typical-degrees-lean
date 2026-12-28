import CircleMoments

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- The scalar function whose expectation gives the two non-boundary terms in
the reference moment expansion. -/
noncomputable def referencePsi (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * logSecond y - (3 / 4 : ℝ) * y ^ 2

/-- Its derivative away from zero. -/
noncomputable def referencePsiDeriv (y : ℝ) : ℝ := y * (Real.log y - 1)

theorem hasDerivAt_referencePsi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt referencePsi (referencePsiDeriv x) x := by
  have hlog := Real.hasDerivAt_log hx
  have h := ((((hasDerivAt_id x).pow 2).mul hlog).const_mul (1 / 2 : ℝ)).sub
    (((hasDerivAt_id x).pow 2).const_mul (3 / 4 : ℝ))
  have hfun : referencePsi = (fun y => 1 / 2 * ((id : ℝ → ℝ) ^ 2 * Real.log) y) -
      fun y => 3 / 4 * ((id : ℝ → ℝ) ^ 2) y := by
    funext y
    simp only [referencePsi, logSecond, Real.log_abs, Pi.sub_apply, id_eq,
      Pi.pow_apply, Pi.mul_apply]
  rw [hfun]
  apply h.congr_deriv
  simp only [referencePsiDeriv, id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
  field_simp [hx]
  ring

theorem hasDerivAt_referencePsiDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt referencePsiDeriv (Real.log x) x := by
  have h := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx).sub (hasDerivAt_const x (1 : ℝ)))
  have hfun : referencePsiDeriv = id * (Real.log - fun _ => 1) := by
    funext y
    rfl
  rw [hfun]
  apply h.congr_deriv
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, one_mul, sub_zero]
  field_simp [hx]
  ring

/-- Second-order Taylor estimate on an interval bounded away from zero. -/
theorem referencePsi_taylor_remainder {x₀ x M : ℝ} (hx : x₀ ≠ x)
    (hpos : ∀ u ∈ Set.uIcc x₀ x, 1 ≤ |u|)
    (hM : ∀ u ∈ Set.uIcc x₀ x, |u| ≤ M) (hM1 : 1 ≤ M)
    (he : |x - x₀| ≤ 2) :
    |referencePsi x - referencePsi x₀ - referencePsiDeriv x₀ * (x - x₀)| ≤
      2 * Real.log M := by
  let s : Set ℝ := Set.uIcc x₀ x
  have hne (u : ℝ) (hu : u ∈ s) : u ≠ 0 := by
    intro hu0
    subst u
    have h := hpos 0 hu
    norm_num at h
  have hlog : ContDiffOn ℝ 2 Real.log s :=
    Real.contDiffOn_log.mono (fun u hu => hne u hu)
  have hcont : ContDiffOn ℝ 2 referencePsi s := by
    unfold referencePsi logSecond
    simp_rw [Real.log_abs]
    exact (contDiffOn_const.mul ((contDiffOn_id.pow 2).mul hlog)).sub
      (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hud : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hx
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 referencePsi s) (Set.uIoo x₀ x) :=
    (hcont.differentiableOn_iteratedDerivWithin (by norm_num) hud).mono
      Set.uIoo_subset_uIcc_self
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange hx hcont.of_succ hdiff
  have hξs : ξ ∈ s := Set.uIoo_subset_uIcc_self hξ
  have hx0s : x₀ ∈ s := Set.left_mem_uIcc
  have hderiv (u : ℝ) (hu : u ∈ s) : derivWithin referencePsi s u = referencePsiDeriv u :=
    (hasDerivAt_referencePsi (hne u hu)).hasDerivWithinAt.derivWithin (hud u hu)
  have hsecond : iteratedDerivWithin 2 referencePsi s ξ = Real.log ξ := by
    rw [show (2 : ℕ) = 1 + 1 by omega, iteratedDerivWithin_succ,
      iteratedDerivWithin_one]
    rw [derivWithin_congr hderiv (hderiv ξ hξs)]
    exact (hasDerivAt_referencePsiDeriv (hne ξ hξs)).hasDerivWithinAt.derivWithin
      (hud ξ hξs)
  have htaylor : taylorWithinEval referencePsi 1 s x₀ x =
      referencePsi x₀ + referencePsiDeriv x₀ * (x - x₀) := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, pow_zero, one_smul, zero_add,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_one,
      pow_one, smul_eq_mul]
    rw [hderiv x₀ hx0s]
    ring
  rw [htaylor, hsecond] at hT
  have hmain : referencePsi x - referencePsi x₀ - referencePsiDeriv x₀ * (x - x₀) =
      Real.log ξ * (x - x₀) ^ 2 / 2 := by
    convert hT using 1 <;> norm_num <;> ring
  have hlog0 : 0 ≤ Real.log ξ := by
    rw [← Real.log_abs]
    exact Real.log_nonneg (hpos ξ hξs)
  have hlogM : Real.log ξ ≤ Real.log M := by
    rw [← Real.log_abs]
    exact Real.log_le_log (abs_pos.mpr (hne ξ hξs)) (hM ξ hξs)
  have hsq : (x - x₀) ^ 2 ≤ 4 := by
    have he' := abs_le.mp he
    nlinarith
  have hmul : Real.log ξ * (x - x₀) ^ 2 ≤ Real.log M * 4 := by
    exact mul_le_mul hlogM hsq (sq_nonneg _) (Real.log_nonneg hM1)
  rw [hmain, abs_of_nonneg (div_nonneg (mul_nonneg hlog0 (sq_nonneg _)) (by norm_num))]
  linarith

end LargestTypicalDegrees.RandomizedRounding

namespace LargestTypicalDegrees.RandomizedRounding

/-- A crude global bound for `y² log |y|`, useful on bounded sets. -/
theorem abs_logSecond_le (y : ℝ) : |logSecond y| ≤ |y| + |y| ^ 3 := by
  let a := |y|
  have ha : 0 ≤ a := abs_nonneg y
  have hform : logSecond y = a ^ 2 * Real.log a := by
    unfold logSecond
    dsimp [a]
    rw [sq_abs, Real.log_abs]
  rw [hform]
  change |a ^ 2 * Real.log a| ≤ a + a ^ 3
  by_cases ha1 : a ≤ 1
  · by_cases ha0 : a = 0
    · rw [ha0]
      simp
    have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbound := (Real.abs_log_mul_self_lt a hpos ha1).le
    have hcomm : |a * Real.log a| = |Real.log a * a| := by congr 1; ring
    have hbound' : |a * Real.log a| ≤ 1 := by rwa [hcomm]
    have habs : |a ^ 2 * Real.log a| = a * |a * Real.log a| := by
      rw [show a ^ 2 * Real.log a = a * (a * Real.log a) by ring,
        abs_mul, abs_of_nonneg ha]
    rw [habs]
    have hm := mul_le_mul_of_nonneg_left hbound' ha
    nlinarith [pow_nonneg ha 3]
  · have ha1' : 1 ≤ a := le_of_not_ge ha1
    have hlog0 := Real.log_nonneg ha1'
    have hloga := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ha1')
    have habs : |a ^ 2 * Real.log a| = a ^ 2 * Real.log a :=
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hlog0)
    rw [habs]
    have hm : a ^ 2 * Real.log a ≤ a ^ 2 * a :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    calc
      _ ≤ a ^ 3 := by nlinarith
      _ ≤ a + a ^ 3 := le_add_of_nonneg_left ha

/-- A global bound for `y * log y` in Mathlib's absolute-value logarithm. -/
theorem abs_mul_log_le (y : ℝ) : |y * Real.log y| ≤ 1 + |y| + y ^ 2 := by
  let a := |y|
  have ha : 0 ≤ a := abs_nonneg y
  have habs : |y * Real.log y| = a * |Real.log a| := by
    rw [abs_mul, ← Real.log_abs y]
  rw [habs, ← sq_abs y]
  change a * |Real.log a| ≤ 1 + a + a ^ 2
  by_cases ha1 : a ≤ 1
  · by_cases ha0 : a = 0
    · rw [ha0]
      simp
    have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbound := (Real.abs_log_mul_self_lt a hpos ha1).le
    have heq : a * |Real.log a| = |Real.log a * a| := by
      calc
        _ = |a * Real.log a| := by rw [abs_mul, abs_of_nonneg ha]
        _ = _ := by congr 1; ring
    rw [heq]
    nlinarith [sq_nonneg a]
  · have ha1' : 1 ≤ a := le_of_not_ge ha1
    have hlog0 := Real.log_nonneg ha1'
    have hloga := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ha1')
    rw [abs_of_nonneg hlog0]
    have hm : a * Real.log a ≤ a * a := mul_le_mul_of_nonneg_left (by linarith) ha
    nlinarith [sq_nonneg a]

theorem abs_referencePsiDeriv_le (y : ℝ) :
    |referencePsiDeriv y| ≤ 1 + 2 * |y| + y ^ 2 := by
  unfold referencePsiDeriv
  calc
    |y * (Real.log y - 1)| = |y * Real.log y - y| := by congr 1; ring
    _ ≤ |y * Real.log y| + |y| := abs_sub _ _
    _ ≤ (1 + |y| + y ^ 2) + |y| := add_le_add (abs_mul_log_le y) le_rfl
    _ = 1 + 2 * |y| + y ^ 2 := by ring

theorem abs_referencePsi_le (y : ℝ) :
    |referencePsi y| ≤ (1 / 2 : ℝ) * (|y| + |y| ^ 3) + (3 / 4 : ℝ) * y ^ 2 := by
  unfold referencePsi
  calc
    _ ≤ |(1 / 2 : ℝ) * logSecond y| + |(3 / 4 : ℝ) * y ^ 2| := abs_sub _ _
    _ = (1 / 2 : ℝ) * |logSecond y| + (3 / 4 : ℝ) * y ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), abs_of_nonneg (sq_nonneg y)]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (abs_logSecond_le y) (by norm_num)
      · exact le_rfl

theorem abs_referencePsi_le_eightyFour {u : ℝ} (hu : |u| ≤ 5) :
    |referencePsi u| ≤ 84 := by
  have hu0 := abs_nonneg u
  have hu2 : u ^ 2 ≤ 25 := by nlinarith [abs_le.mp hu]
  have hu3 : |u| ^ 3 ≤ 125 := by
    nlinarith [pow_le_pow_left₀ hu0 hu 3]
  calc
    _ ≤ (1 / 2 : ℝ) * (|u| + |u| ^ 3) + (3 / 4 : ℝ) * u ^ 2 :=
      abs_referencePsi_le u
    _ ≤ 84 := by nlinarith

/-- The bounded (near-zero) case of the second-order remainder estimate. -/
theorem referencePsi_remainder_near {x₀ x : ℝ}
    (h0 : |x₀| ≤ 3) (hx : |x| ≤ 5) (he : |x - x₀| ≤ 2) :
    |referencePsi x - referencePsi x₀ - referencePsiDeriv x₀ * (x - x₀)| ≤ 200 := by
  have hderiv : |referencePsiDeriv x₀| ≤ 16 := by
    calc
      _ ≤ 1 + 2 * |x₀| + x₀ ^ 2 := abs_referencePsiDeriv_le _
      _ ≤ 16 := by
        have hx02 : x₀ ^ 2 ≤ 9 := by nlinarith [abs_le.mp h0]
        nlinarith [abs_nonneg x₀]
  have hprod : |referencePsiDeriv x₀ * (x - x₀)| ≤ 32 := by
    rw [abs_mul]
    calc
      _ ≤ 16 * 2 := mul_le_mul hderiv he (abs_nonneg _) (by norm_num)
      _ = 32 := by norm_num
  calc
    _ ≤ |referencePsi x - referencePsi x₀| +
        |referencePsiDeriv x₀ * (x - x₀)| := abs_sub _ _
    _ ≤ (|referencePsi x| + |referencePsi x₀|) +
        |referencePsiDeriv x₀ * (x - x₀)| := by
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (84 + 84) + 32 := by
      exact add_le_add
        (add_le_add (abs_referencePsi_le_eightyFour hx)
          (abs_referencePsi_le_eightyFour (h0.trans (by norm_num)))) hprod
    _ = 200 := by norm_num

/-- Absolute values on an unordered interval are bounded by those at its endpoints. -/
theorem abs_le_max_abs_of_mem_uIcc {a b u : ℝ} (hu : u ∈ Set.uIcc a b) :
    |u| ≤ max |a| |b| := by
  apply abs_le.mpr
  have ha := abs_le.mp (le_max_left |a| |b|)
  have hb := abs_le.mp (le_max_right |a| |b|)
  rcases Set.mem_uIcc.mp hu with hu | hu <;> constructor <;> linarith

/-- The away-from-zero case of the second-order remainder estimate. -/
theorem referencePsi_remainder_far {x₀ x M : ℝ}
    (h0 : 3 < |x₀|) (hM1 : 1 ≤ M) (h0M : |x₀| ≤ M) (hxM : |x| ≤ M)
    (he : |x - x₀| ≤ 2) :
    |referencePsi x - referencePsi x₀ - referencePsiDeriv x₀ * (x - x₀)| ≤
      2 * Real.log M := by
  by_cases hx : x₀ = x
  · subst x
    simp only [sub_self, mul_zero, abs_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hM1)
  apply referencePsi_taylor_remainder hx _ _ hM1 he
  · intro u hu
    have he' := abs_le.mp he
    have hs : (1 < x₀ ∧ 1 < x) ∨ (x₀ < -1 ∧ x < -1) := by
      by_cases hpos : 0 ≤ x₀
      · left
        rw [abs_of_nonneg hpos] at h0
        constructor <;> linarith
      · right
        have hneg : x₀ < 0 := lt_of_not_ge hpos
        rw [abs_of_neg hneg] at h0
        constructor <;> linarith
    rcases hs with hs | hs
    · rcases le_total x₀ x with hle | hle
      · rw [Set.uIcc_of_le hle] at hu
        rw [abs_of_pos (by linarith [hu.1] : 0 < u)]
        linarith [hu.1]
      · rw [Set.uIcc_of_ge hle] at hu
        rw [abs_of_pos (by linarith [hu.1] : 0 < u)]
        linarith [hu.1]
    · rcases le_total x₀ x with hle | hle
      · rw [Set.uIcc_of_le hle] at hu
        rw [abs_of_neg (by linarith [hu.2] : u < 0)]
        linarith [hu.2]
      · rw [Set.uIcc_of_ge hle] at hu
        rw [abs_of_neg (by linarith [hu.2] : u < 0)]
        linarith [hu.2]
  · intro u hu
    exact (abs_le_max_abs_of_mem_uIcc hu).trans (max_le h0M hxM)

/-- Unified explicit second-order estimate used for randomized rounding. -/
theorem referencePsi_remainder_le {x₀ x M : ℝ}
    (hM1 : 1 ≤ M) (h0M : |x₀| ≤ M) (hxM : |x| ≤ M) (he : |x - x₀| ≤ 2) :
    |referencePsi x - referencePsi x₀ - referencePsiDeriv x₀ * (x - x₀)| ≤
      200 + 2 * Real.log M := by
  by_cases h0 : |x₀| ≤ 3
  · have hx : |x| ≤ 5 := by
      calc
        |x| ≤ |x - x₀| + |x₀| := by
          simpa using abs_sub_le x x₀ 0
        _ ≤ 5 := by linarith
    exact (referencePsi_remainder_near h0 hx he).trans (by
      have := Real.log_nonneg hM1
      linarith)
  · have h0' : 3 < |x₀| := lt_of_not_ge h0
    exact (referencePsi_remainder_far h0' hM1 h0M hxM he).trans (by
      have := Real.log_nonneg hM1
      linarith)

end LargestTypicalDegrees.RandomizedRounding
