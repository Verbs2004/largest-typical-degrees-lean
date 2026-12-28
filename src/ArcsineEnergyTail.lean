import ArcsineRoundedEnergy

/-!
# Support tails and full rounded interval energy

Bounded interval discrepancies have at most twice as many nonzero starts as
the cumulative support box.  This bounds the lag tail by the explicit hook
coefficient telescope and completes the full quadratic rounded-energy error.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- At each fixed lag, bounded interval discrepancies give an energy bound
proportional to the support-box size, independently of the lag. -/
theorem intervalEnergy_le_two_support_mul_sq
    {N : ℕ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (h : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ a, |intervalSum x a h| ≤ B) :
    intervalEnergy N h x ≤ 2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2 := by
  classical
  let u : ℤ → ℝ := cumulativeDiscrepancy x N
  let S : Finset ℤ := supportBox N ∪ (supportBox N).image (fun j => j - (h : ℤ))
  have hu : ∀ j ∉ supportBox N, u j = 0 :=
    fun j hj => cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum hj
  have hz : ∀ a ∉ S, (u (a + (h : ℤ)) - u a) ^ 2 = 0 := by
    intro a ha
    have ha0 : a ∉ supportBox N := by
      intro hmem
      exact ha (Finset.mem_union_left _ hmem)
    have hah0 : a + (h : ℤ) ∉ supportBox N := by
      intro hmem
      apply ha
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨a + (h : ℤ), hmem, by omega⟩
    rw [hu a ha0, hu (a + (h : ℤ)) hah0, sub_self, zero_pow]
    norm_num
  have hcardS : (S.card : ℝ) ≤ 2 * ((2 * N + 1 : ℕ) : ℝ) := by
    have hc : S.card ≤ 2 * (2 * N + 1) := by
      calc
        S.card ≤ (supportBox N).card + ((supportBox N).image (fun j => j - (h : ℤ))).card := by
          exact Finset.card_union_le _ _
        _ ≤ (supportBox N).card + (supportBox N).card :=
          Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * (2 * N + 1) := by
          have hcard : (supportBox N).card = 2 * N + 1 := by
            simp [supportBox, Int.card_Icc]
            omega
          rw [hcard]
          omega
    exact_mod_cast hc
  rw [← tsum_intervalSum_sq_eq_intervalEnergy hx h]
  have hrewrite : (fun a => intervalSum x a h ^ 2) =
      (fun a => (u (a + (h : ℤ)) - u a) ^ 2) := by
    funext a
    rw [intervalSum_eq_cumulativeDiscrepancy_diff]
  rw [hrewrite, tsum_eq_sum (s := S) hz]
  calc
    (∑ a ∈ S, (u (a + (h : ℤ)) - u a) ^ 2) ≤ S.card • B ^ 2 := by
      apply Finset.sum_le_card_nsmul
      intro a ha
      have habs := hX a
      rw [intervalSum_eq_cumulativeDiscrepancy_diff] at habs
      exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    _ = (S.card : ℝ) * B ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ (2 * ((2 * N + 1 : ℕ) : ℝ)) * B ^ 2 := by
      exact mul_le_mul_of_nonneg_right hcardS (sq_nonneg _)
    _ = 2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2 := rfl

/-- Split any summable real sequence into its terms through `J` and its
strict tail. -/
theorem tsum_eq_range_add_tail_of_summable (f : ℕ → ℝ) (hf : Summable f) (J : ℕ) :
    (∑' h : ℕ, f h) = (∑ h ∈ Finset.range (J + 1), f h) +
      ∑' h : ℕ, if J < h then f h else 0 := by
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
  have htail : Summable tail := by
    apply (hf.sub hhead).congr
    intro h
    by_cases hh : J < h
    · have hn : ¬h ≤ J := by omega
      simp [head, tail, hh, hn]
    · have hn : h ≤ J := by omega
      simp [head, tail, hh, hn]
  have hdecomp : f = fun h => head h + tail h := by
    funext h
    by_cases hh : J < h
    · have hn : ¬h ≤ J := by omega
      simp [head, tail, hh, hn]
    · have hn : h ≤ J := by omega
      simp [head, tail, hh, hn]
  calc
    (∑' h : ℕ, f h) = ∑' h : ℕ, (head h + tail h) := by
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

/-- **Support bound for the lag tail.** -/
theorem intervalEnergy_tail_le
    {N J : ℕ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (hJ : 1 ≤ J) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ h a, |intervalSum x a h| ≤ B) :
    (∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0) ≤
      (2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2) / (J : ℝ) := by
  let C : ℝ := 2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2
  let f : ℕ → ℝ := fun h => if J < h then hookCoeff h * intervalEnergy N h x else 0
  let g : ℕ → ℝ := fun h => if J < h then hookCoeff h * C else 0
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le (f := fun h : ℕ => hookCoeff h * intervalEnergy N h x)
    · intro h
      dsimp [f]
      split_ifs with hh
      · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg _ _ _)
      · exact le_rfl
    · intro h
      dsimp [f]
      split_ifs with hh
      · exact le_rfl
      · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg _ _ _)
    · exact summable_hookCoeff_mul_intervalEnergy hx hsum
  have hg : Summable g := by
    have H := (hasSum_hookCoeff_tail hJ).summable.mul_right C
    apply H.congr
    intro h
    dsimp [g]
    split_ifs <;> ring
  have hpoint (h : ℕ) : f h ≤ g h := by
    dsimp [f, g]
    by_cases hh : J < h
    · rw [if_pos hh, if_pos hh]
      exact mul_le_mul_of_nonneg_left
        (intervalEnergy_le_two_support_mul_sq hx hsum h hB (hX h))
        (hookCoeff_nonneg_all h)
    · rw [if_neg hh, if_neg hh]
  have H := Summable.tsum_le_tsum hpoint hf hg
  have hgt : (∑' h : ℕ, g h) = C * ExactEvaluations.arcsineLogRatio J := by
    dsimp [g]
    rw [show (fun h : ℕ => if J < h then hookCoeff h * C else 0) =
      (fun h : ℕ => (if J < h then hookCoeff h else 0) * C) by
        funext h; split_ifs <;> ring]
    rw [tsum_mul_right, (hasSum_hookCoeff_tail hJ).tsum_eq]
    ring
  rw [hgt] at H
  exact H.trans (by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      C * ExactEvaluations.arcsineLogRatio J ≤ C * (1 / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (arcsineLogRatio_le_inv hJ) hC
      _ = C / (J : ℝ) := by ring)

/-- Full total interval energy splits into the hook-weighted truncation and
its strict lag tail. -/
theorem totalIntervalEnergy_eq_truncated_add_tail
    {N : ℕ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) (J : ℕ) :
    totalIntervalEnergy N x =
      (∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy N h x) +
        ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0 := by
  have hf := summable_hookCoeff_mul_intervalEnergy hx hsum
  have H := tsum_eq_range_add_tail_of_summable
    (fun h : ℕ => hookCoeff h * intervalEnergy N h x) hf J
  rw [← sum_Icc_two_hookCoeff_eq_sum_range] at H
  unfold totalIntervalEnergy
  calc
    (∑' h : ℕ, bulkEnergyTerm N x h) =
        ∑' h : ℕ, hookCoeff h * intervalEnergy N h x := by
      apply tsum_congr
      intro h
      by_cases hh : 2 ≤ h
      · simp [bulkEnergyTerm, hh]
      · have h01 : h = 0 ∨ h = 1 := by omega
        rcases h01 with rfl | rfl <;> simp [bulkEnergyTerm, hookCoeff]
    _ = _ := H

/-- **Full rounded interval-energy estimate**, including the lag tail. -/
theorem abs_arcsine_full_roundedEnergy_sub_fullProfile_le
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(K h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (K h a) (arcsineWindowMean t h a) = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ B)
    (hX : ∀ h a, |intervalSum x a h| ≤ B) :
    |totalIntervalEnergy N x - t * sturmianWeightedProfileEnergy| ≤
      ((4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * B * (J : ℝ) +
        4 * (1 + Real.log (J : ℝ))) +
      (2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2) / (J : ℝ) := by
  have hsplit := totalIntervalEnergy_eq_truncated_add_tail hx hsum J
  have htrunc := abs_arcsine_truncated_roundedEnergy_sub_fullProfile_le
    ht hJ x hx hsum K hXN hunit hvac B hB hU
  have htail := intervalEnergy_tail_le hx hsum hJ hB hX
  have hident : (∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy N h x) =
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [← tsum_intervalSum_sq_eq_intervalEnergy hx h]
    congr 1
    apply tsum_congr
    intro a
    rw [hXN h a]
  rw [hsplit, hident]
  calc
    |(∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2)) +
        (∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0) -
        t * sturmianWeightedProfileEnergy| =
        |((∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2)) -
          t * sturmianWeightedProfileEnergy) +
          ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0| := by
      congr 1 <;> ring
    _ ≤ |(∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2)) -
          t * sturmianWeightedProfileEnergy| +
        |∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0| :=
      abs_add_le _ _
    _ ≤ ((4 * ((J : ℝ) + 1) + t / (J : ℝ)) + 8 * B * (J : ℝ) +
          4 * (1 + Real.log (J : ℝ))) +
        (2 * ((2 * N + 1 : ℕ) : ℝ) * B ^ 2) / (J : ℝ) := by
      have htail0 : 0 ≤ ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0 :=
        tsum_nonneg fun h => by
          split_ifs with hh
          · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg _ _ _)
          · exact le_rfl
      rw [abs_of_nonneg htail0]
      exact add_le_add htrunc htail

end LargestTypicalDegrees
