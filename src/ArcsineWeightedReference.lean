import ArcsineReferenceRounding

/-!
# Weighted reference and rounding estimates

This file assembles the actual arcsine window and Riemann bounds with the
hook weights.  The omitted profile tail is evaluated by the accepted
telescoping coefficient series.  All conclusions are explicit finite-`J`
inequalities; no unproved near-maximizer hypothesis is introduced.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The signed defect between the actual window quadratic and its endpoint
sample. -/
noncomputable def arcsineReferenceWindowDefect (t : ℝ) (h : ℕ) (a : ℤ) : ℝ :=
  roundingQ (arcsineWindowMean t h a) -
    roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))

/-- The scaled Riemann sample has finite support. -/
theorem hasFiniteSupport_scaledArcsineSample {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Function.HasFiniteSupport
      (fun a : ℤ => roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))) := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + 1
  have hC0 : 0 ≤ C := Int.ceil_nonneg (show 0 ≤ 2 * t by positivity)
  have hCn0 : C ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hn : 2 * t ≤ (n : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hCn0)
  apply Set.Finite.subset (Finset.Ico (-(n : ℤ)) (n : ℤ)).finite_toSet
  intro a ha
  by_cases hmem : a ∈ Finset.Ico (-(n : ℤ)) (n : ℤ)
  · exact hmem
  · exfalso
    exact ha (scaledArcsineSample_eq_zero_of_notMem_box ht h n hn hmem)

/-- The signed reference-window defect has finite support. -/
theorem hasFiniteSupport_arcsineReferenceWindowDefect {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Function.HasFiniteSupport (arcsineReferenceWindowDefect t h) := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + h + 2
  have hC0 : 0 ≤ C := Int.ceil_nonneg (show 0 ≤ 2 * t by positivity)
  have hCn0 : C ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hn : 2 * t ≤ (n : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hCn0)
  have hCn : ⌈2 * t⌉ + (h : ℤ) + 1 ≤ (n : ℤ) := by
    dsimp [C] at hCn0 ⊢
    omega
  apply Set.Finite.subset (Finset.Ico (-(n : ℤ)) (n : ℤ)).finite_toSet
  intro a ha
  by_cases hmem : a ∈ Finset.Ico (-(n : ℤ)) (n : ℤ)
  · exact hmem
  · exfalso
    apply ha
    have hz := arcsineWindowMean_roundingQ_error_eq_zero_of_notMem_box
      ht h n hn hCn hmem
    exact abs_eq_zero.mp hz

/-- The signed defect is absolutely summable. -/
theorem summable_arcsineReferenceWindowDefect {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Summable (arcsineReferenceWindowDefect t h) :=
  summable_of_hasFiniteSupport (hasFiniteSupport_arcsineReferenceWindowDefect ht h)

/-- The signed full defect has absolute value at most `h²`. -/
theorem abs_tsum_arcsineReferenceWindowDefect_le {t : ℝ} (ht : 0 < t) (h : ℕ) :
    |∑' a : ℤ, arcsineReferenceWindowDefect t h a| ≤ (h : ℝ) ^ 2 := by
  have hs := summable_arcsineReferenceWindowDefect ht h
  calc
    |∑' a : ℤ, arcsineReferenceWindowDefect t h a| =
        ‖∑' a : ℤ, arcsineReferenceWindowDefect t h a‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∑' a : ℤ, ‖arcsineReferenceWindowDefect t h a‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ = ∑' a : ℤ, |roundingQ (arcsineWindowMean t h a) -
        roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))| := by
      apply tsum_congr
      intro a
      rfl
    _ ≤ (h : ℝ) ^ 2 := tsum_abs_arcsineWindowMean_roundingQ_sub_le_sq ht h

/-- The actual full window quadratic differs from `t*A_h` by at most
`h²+h`. -/
theorem abs_tsum_roundingQ_arcsineWindowMean_sub_mul_profileA_le
    {t : ℝ} (ht : 0 < t) (h : ℕ) :
    |(∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) -
      t * sturmianProfileA h| ≤ (h : ℝ) ^ 2 + (h : ℝ) := by
  let d : ℤ → ℝ := arcsineReferenceWindowDefect t h
  let s : ℤ → ℝ := fun a => roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))
  have hd : Summable d := summable_arcsineReferenceWindowDefect ht h
  have hs : Summable s := summable_of_hasFiniteSupport
    (hasFiniteSupport_scaledArcsineSample ht h)
  have hdecomp : (∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) =
      (∑' a : ℤ, d a) + ∑' a : ℤ, s a := by
    rw [← hd.tsum_add hs]
    apply tsum_congr
    intro a
    dsimp [d, s, arcsineReferenceWindowDefect]
    ring
  rw [hdecomp]
  have hd' : |∑' a : ℤ, d a| ≤ (h : ℝ) ^ 2 :=
    abs_tsum_arcsineReferenceWindowDefect_le ht h
  have hs' : |(∑' a : ℤ, s a) - t * sturmianProfileA h| ≤ (h : ℝ) :=
    abs_tsum_scaledArcsineSample_sub_mul_profileA_le' ht h
  calc
    |(∑' a : ℤ, d a) + (∑' a : ℤ, s a) - t * sturmianProfileA h| =
        |(∑' a : ℤ, d a) + ((∑' a : ℤ, s a) - t * sturmianProfileA h)| := by
      congr 1 <;> ring
    _ ≤ |∑' a : ℤ, d a| + |(∑' a : ℤ, s a) - t * sturmianProfileA h| :=
      abs_add_le _ _
    _ ≤ (h : ℝ) ^ 2 + (h : ℝ) := add_le_add hd' hs'

/-- The complete weighted Sturmian profile series. -/
noncomputable def sturmianWeightedProfileEnergy : ℝ :=
  ∑' h : ℕ, hookCoeff h * sturmianProfileA h

/-- The weighted profile terms are summable, by `0 ≤ A_h ≤ 1` and
summability of the hook coefficients. -/
theorem summable_hookCoeff_mul_sturmianProfileA :
    Summable (fun h : ℕ => hookCoeff h * sturmianProfileA h) := by
  apply Summable.of_nonneg_of_le (f := hookCoeff)
  · intro h
    exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
  · intro h
    calc
      hookCoeff h * sturmianProfileA h ≤ hookCoeff h * 1 :=
        mul_le_mul_of_nonneg_left (sturmianProfileA_le_one h) (hookCoeff_nonneg_all h)
      _ = hookCoeff h := mul_one _
  · exact summable_hookCoeff

/-- The tail of the bare hook coefficients past `J` is the accepted log
ratio. -/
theorem hasSum_hookCoeff_tail {J : ℕ} (hJ : 1 ≤ J) :
    HasSum (fun h : ℕ => if J < h then hookCoeff h else 0)
      (ExactEvaluations.arcsineLogRatio J) := by
  have hshift : HasSum (fun n : ℕ => hookCoeff (J + 1 + n))
      (ExactEvaluations.arcsineLogRatio J) := by
    have H := ExactEvaluations.hasSum_arcsineHookCoeff_tail (J - 1)
    have hJeq : J - 1 + 1 = J := Nat.sub_add_cancel hJ
    rw [hJeq] at H
    apply H.congr_fun
    intro n
    rw [exact_arcsineHookCoeff_eq_hookCoeff]
    congr 2
    omega
  have hc : Summable (fun h : ℕ => if J < h then hookCoeff h else 0) := by
    apply Summable.of_nonneg_of_le (f := hookCoeff)
    · intro h
      by_cases hh : J < h
      · rw [if_pos hh]
        exact hookCoeff_nonneg_all h
      · rw [if_neg hh]
    · intro h
      by_cases hh : J < h
      · rw [if_pos hh]
      · rw [if_neg hh]
        exact hookCoeff_nonneg_all h
    · exact summable_hookCoeff
  have hinj : Function.Injective (fun n : ℕ => J + 1 + n) := by
    intro a b hab
    dsimp at hab
    omega
  have hsupp : Function.support (fun h : ℕ => if J < h then hookCoeff h else 0) ⊆
      Set.range (fun n : ℕ => J + 1 + n) := by
    intro h hh
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hh
    have hJh : J < h := hh.1
    refine ⟨h - (J + 1), ?_⟩
    dsimp
    omega
  have H := hinj.tsum_eq (f := fun h : ℕ => if J < h then hookCoeff h else 0) hsupp
  have heq : (fun n : ℕ => (if J < J + 1 + n then hookCoeff (J + 1 + n) else 0)) =
      (fun n : ℕ => hookCoeff (J + 1 + n)) := by
    funext n
    rw [if_pos (by omega)]
  rw [heq] at H
  have Hsum : (∑' h : ℕ, if J < h then hookCoeff h else 0) =
      ExactEvaluations.arcsineLogRatio J := by
    calc
      _ = ∑' n : ℕ, hookCoeff (J + 1 + n) := H.symm
      _ = ExactEvaluations.arcsineLogRatio J := hshift.tsum_eq
  rw [← Hsum]
  exact hc.hasSum

/-- The weighted profile tail past `J` is nonnegative and at most the
log-ratio tail of the bare hook coefficients. -/
theorem sturmianWeightedProfile_tail_bounds {J : ℕ} (hJ : 1 ≤ J) :
    0 ≤ (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0) ∧
      (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0) ≤
        ExactEvaluations.arcsineLogRatio J := by
  let f : ℕ → ℝ := fun h => if J < h then hookCoeff h * sturmianProfileA h else 0
  let c : ℕ → ℝ := fun h => if J < h then hookCoeff h else 0
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le
      (f := fun h : ℕ => hookCoeff h * sturmianProfileA h)
    · intro h
      dsimp [f]
      split_ifs with hh
      · exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
      · exact le_rfl
    · intro h
      dsimp [f]
      split_ifs with hh
      · exact le_rfl
      · exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
    · exact summable_hookCoeff_mul_sturmianProfileA
  have hc : Summable c := (hasSum_hookCoeff_tail hJ).summable
  constructor
  · exact tsum_nonneg fun h => by
      split_ifs with hh
      · exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
      · exact le_rfl
  · have H := Summable.tsum_le_tsum (f := f) (g := c) (fun h => by
      dsimp [f, c]
      by_cases hh : J < h
      · simp only [hh, if_true]
        calc
          hookCoeff h * sturmianProfileA h ≤ hookCoeff h * 1 :=
            mul_le_mul_of_nonneg_left (sturmianProfileA_le_one h) (hookCoeff_nonneg_all h)
          _ = hookCoeff h := mul_one _
      · simp [hh]) hf hc
    rw [(hasSum_hookCoeff_tail hJ).tsum_eq] at H
    exact H

/-- The accepted log ratio is bounded by `1/J`. -/
theorem arcsineLogRatio_le_inv {J : ℕ} (hJ : 1 ≤ J) :
    ExactEvaluations.arcsineLogRatio J ≤ 1 / (J : ℝ) := by
  rw [ExactEvaluations.arcsineLogRatio_eq_log_div (by omega : 0 < J)]
  have hpos : (0 : ℝ) < ((J : ℝ) + 1) / (J : ℝ) := by positivity
  have H := Real.log_le_sub_one_of_pos hpos
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  convert H using 1 <;> field_simp [hJ0] <;> ring

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The truncated weighted reference error, with `4*(J+1)` as an explicit
upper bound. -/
theorem abs_weighted_arcsineWindowMean_sub_truncatedProfile_le
    {t : ℝ} (ht : 0 < t) (J : ℕ) :
    |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
      t * (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h)| ≤
      4 * ((J : ℝ) + 1) := by
  let F : ℕ → ℝ := fun h => (∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) -
    t * sturmianProfileA h
  have hF (h : ℕ) : |F h| ≤ (h : ℝ) ^ 2 + (h : ℝ) :=
    abs_tsum_roundingQ_arcsineWindowMean_sub_mul_profileA_le ht h
  have hpoint (h : ℕ) : |hookCoeff h * F h| ≤ 4 := by
    by_cases hh : 2 ≤ h
    · have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
      have hc : hookCoeff h * ((h : ℝ) ^ 2 + (h : ℝ)) ≤ 3 := by
        calc
          hookCoeff h * ((h : ℝ) ^ 2 + (h : ℝ)) ≤
              (2 / (h : ℝ) ^ 2) * ((h : ℝ) ^ 2 + (h : ℝ)) := by
            apply mul_le_mul_of_nonneg_right (hookCoeff_le_two_div_sq h)
            positivity
          _ ≤ 3 := by
            have hfield : (2 / (h : ℝ) ^ 2) * ((h : ℝ) ^ 2 + (h : ℝ)) =
                2 + 2 / (h : ℝ) := by field_simp
            rw [hfield]
            have hi : 2 / (h : ℝ) ≤ 1 := by
              rw [div_le_one hhpos]
              linarith
            linarith
      rw [abs_mul, abs_of_nonneg (hookCoeff_nonneg_all h)]
      calc
        hookCoeff h * |F h| ≤ hookCoeff h * ((h : ℝ) ^ 2 + (h : ℝ)) :=
          mul_le_mul_of_nonneg_left (hF h) (hookCoeff_nonneg_all h)
        _ ≤ 3 := hc
        _ ≤ 4 := by norm_num
    · have hh' : h = 0 ∨ h = 1 := by omega
      rcases hh' with rfl | rfl <;> simp [hookCoeff]
  calc
    |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
      t * (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h)| =
        |∑ h ∈ Finset.range (J + 1), hookCoeff h * F h| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      dsimp [F]
      ring
    _ ≤ ∑ h ∈ Finset.range (J + 1), |hookCoeff h * F h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ Finset.range (J + 1), (4 : ℝ) := by
      exact Finset.sum_le_sum fun h _ => hpoint h
    _ = 4 * ((J : ℝ) + 1) := by simp; ring

/-- Every weighted profile tail is summable. -/
theorem summable_sturmianWeightedProfile_tail (J : ℕ) :
    Summable (fun h : ℕ => if J < h then hookCoeff h * sturmianProfileA h else 0) := by
  apply Summable.of_nonneg_of_le
    (f := fun h : ℕ => hookCoeff h * sturmianProfileA h)
  · intro h
    split_ifs with hh
    · exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
    · exact le_rfl
  · intro h
    split_ifs with hh
    · exact le_rfl
    · exact mul_nonneg (hookCoeff_nonneg_all h) (sturmianProfileA_nonneg h)
  · exact summable_hookCoeff_mul_sturmianProfileA

/-- Split the complete weighted profile series into the terms at most `J`
and its strict tail. -/
theorem sturmianWeightedProfileEnergy_eq_range_add_tail (J : ℕ) :
    sturmianWeightedProfileEnergy =
      (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h) +
        ∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0 := by
  let f : ℕ → ℝ := fun h => hookCoeff h * sturmianProfileA h
  let head : ℕ → ℝ := fun h => if h ≤ J then f h else 0
  let tail : ℕ → ℝ := fun h => if J < h then f h else 0
  have hhead : Summable head := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Finset.range (J + 1)).finite_toSet
    intro h hh
    by_cases hmem : h ∈ Finset.range (J + 1)
    · exact hmem
    · exfalso
      apply hh
      dsimp [head]
      rw [if_neg (by simp only [Finset.mem_range, not_lt] at hmem; omega)]
  have htail : Summable tail := summable_sturmianWeightedProfile_tail J
  have hdecomp : f = fun h => head h + tail h := by
    funext h
    by_cases hh : J < h
    · have hn : ¬h ≤ J := by omega
      simp [head, tail, hh, hn]
    · have hn : h ≤ J := by omega
      simp [head, tail, hh, hn]
  calc
    sturmianWeightedProfileEnergy = ∑' h : ℕ, (head h + tail h) := by
      unfold sturmianWeightedProfileEnergy
      apply tsum_congr
      intro h
      exact congrFun hdecomp h
    _ = (∑' h : ℕ, head h) + ∑' h : ℕ, tail h := hhead.tsum_add htail
    _ = (∑ h ∈ Finset.range (J + 1), f h) + ∑' h : ℕ, tail h := by
      congr 1
      rw [tsum_eq_sum (s := Finset.range (J + 1)) (fun h hh => by
        dsimp [head]
        rw [if_neg (by simp only [Finset.mem_range, not_lt] at hh; omega)])]
      apply Finset.sum_congr rfl
      intro h hh
      dsimp [head]
      rw [if_pos (by simp only [Finset.mem_range] at hh; omega)]
    _ = _ := rfl

/-- **Weighted reference and threshold-rounding estimate.**  The truncated
actual window sum differs from the complete Sturmian profile energy by at
most `4*(J+1) + t/J`.  The second term is the rigorously evaluated omitted
profile tail. -/
theorem abs_weighted_arcsineWindowMean_sub_fullProfile_le
    {t : ℝ} (ht : 0 < t) {J : ℕ} (hJ : 1 ≤ J) :
    |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
      t * sturmianWeightedProfileEnergy| ≤
      4 * ((J : ℝ) + 1) + t / (J : ℝ) := by
  have htail := sturmianWeightedProfile_tail_bounds hJ
  have htailInv : (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0) ≤
      1 / (J : ℝ) := htail.2.trans (arcsineLogRatio_le_inv hJ)
  have hsplit := sturmianWeightedProfileEnergy_eq_range_add_tail J
  have hfinite := abs_weighted_arcsineWindowMean_sub_truncatedProfile_le ht J
  have ht0 : 0 ≤ t := ht.le
  have htailAbs : |t * (∑' h : ℕ,
      if J < h then hookCoeff h * sturmianProfileA h else 0)| ≤ t / (J : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht0, abs_of_nonneg htail.1]
    calc
      t * (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0) ≤
          t * (1 / (J : ℝ)) := mul_le_mul_of_nonneg_left htailInv ht0
      _ = t / (J : ℝ) := by ring
  rw [hsplit, mul_add]
  calc
    |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
      (t * (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h) +
        t * (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0))| =
        |((∑ h ∈ Finset.range (J + 1), hookCoeff h *
          (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
          t * (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h)) -
          t * (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0)| := by
      congr 1 <;> ring
    _ ≤ |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
          (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
          t * (∑ h ∈ Finset.range (J + 1), hookCoeff h * sturmianProfileA h)| +
        |t * (∑' h : ℕ, if J < h then hookCoeff h * sturmianProfileA h else 0)| :=
      abs_sub _ _
    _ ≤ 4 * ((J : ℝ) + 1) + t / (J : ℝ) := add_le_add hfinite htailAbs

end LargestTypicalDegrees
