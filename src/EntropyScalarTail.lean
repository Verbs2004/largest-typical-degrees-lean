/-
A quantitative tail bound for the scalar logarithmic series in the discrete
sine entropy constant.  The rate `K^(-1/2)` is deliberately weaker than the
sharp logarithmic rate, but is sufficient for polynomial cutoff choices.
-/
import BesselCorrelationStep2
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set Asymptotics

namespace LargestTypicalDegrees

/-- The positive-index scalar entropy coefficient, without its factor two. -/
noncomputable def entropyScalarTerm (h : ℕ) : ℝ :=
  Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)

/-- The elementary majorant used for the scalar entropy tail. -/
noncomputable def inverseThreeHalf (n : ℕ) : ℝ := (n : ℝ) ^ (-3 / 2 : ℝ)

lemma summable_inverseThreeHalf : Summable inverseThreeHalf := by
  exact Real.summable_nat_rpow.mpr (by norm_num)

lemma entropyScalarTerm_nonneg (h : ℕ) : 0 ≤ entropyScalarTerm h := by
  have hx : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le h))
  have hden : 0 < 4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((h + 1 : ℕ) : ℝ)]
  exact div_nonneg (Real.log_nonneg hx) hden.le

lemma abs_tsum_sub_sum_range_le_of_le {f g : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ n, 0 ≤ f n)
    (hfg : ∀ n, f n ≤ g n) (K : ℕ) :
    |(∑' n, f n) - ∑ n ∈ Finset.range K, f n| ≤
      (∑' n, g n) - ∑ n ∈ Finset.range K, g n := by
  have hfK : Summable (fun n => f (n + K)) := (summable_nat_add_iff K).2 hf
  have hgK : Summable (fun n => g (n + K)) := (summable_nat_add_iff K).2 hg
  rw [← hf.sum_add_tsum_nat_add K, ← hg.sum_add_tsum_nat_add K]
  simp only [add_sub_cancel_left]
  rw [abs_of_nonneg (tsum_nonneg (fun n => hf0 (n + K)))]
  exact Summable.tsum_le_tsum (fun n => hfg (n + K)) hfK hgK

lemma abs_inverseThreeHalf_tsum_sub_sum_range_le {N : ℕ} (hN : 2 ≤ N) :
    |(∑' n, inverseThreeHalf n) - ∑ n ∈ Finset.range N, inverseThreeHalf n| ≤
      2 * ((N : ℝ) - 1) ^ (-1 / 2 : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hc : 0 < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Ici ((N : ℝ) - 1)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
      (Set.Ici_subset_Ioi.mpr hc)
  have hInt : IntegrableOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Ioi ((N : ℝ) - 1)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have h := hanti.abs_tsum_sub_sum_range_le_integral hN1 hInt
    (fun x hx => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc] at h
  unfold inverseThreeHalf
  calc
    |(∑' n : ℕ, (n : ℝ) ^ (-3 / 2 : ℝ)) -
        ∑ n ∈ Finset.range N, (n : ℝ) ^ (-3 / 2 : ℝ)| ≤
        -((N : ℝ) - 1) ^ (-3 / 2 + 1) / (-3 / 2 + 1) := h
    _ = 2 * ((N : ℝ) - 1) ^ (-1 / 2 : ℝ) := by
      norm_num
      ring

lemma entropyScalarTerm_le_two_inverseThreeHalf (h : ℕ) :
    entropyScalarTerm h ≤ 2 * inverseThreeHalf (h + 1) := by
  let x : ℝ := ((h + 1 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le h))
  have hden : x ^ 2 ≤ 4 * x ^ 2 - 1 := by nlinarith [sq_nonneg x]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    calc
      Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
        Real.log_natCast_le_rpow_div (h + 1) (by norm_num)
      _ = 2 * x ^ (1 / 2 : ℝ) := by ring
  change Real.log x / (4 * x ^ 2 - 1) ≤ 2 * x ^ (-3 / 2 : ℝ)
  calc
    Real.log x / (4 * x ^ 2 - 1) ≤ Real.log x / x ^ 2 :=
      div_le_div_of_nonneg_left hlog0 (sq_pos_of_pos hx) hden
    _ ≤ (2 * x ^ (1 / 2 : ℝ)) / x ^ 2 :=
      div_le_div_of_nonneg_right hlog (sq_nonneg x)
    _ = 2 * x ^ (-3 / 2 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_two x, ← Real.rpow_sub hx]
      congr 2
      norm_num

lemma summable_inverseThreeHalf_add_one : Summable (fun h : ℕ => inverseThreeHalf (h + 1)) :=
  (summable_nat_add_iff 1).2 summable_inverseThreeHalf

lemma summable_entropyScalarTerm : Summable entropyScalarTerm := by
  exact Summable.of_nonneg_of_le entropyScalarTerm_nonneg
    entropyScalarTerm_le_two_inverseThreeHalf (summable_inverseThreeHalf_add_one.mul_left 2)

/-- Explicit scalar tail bound; the absolute value is in fact unnecessary since
all terms are nonnegative. -/
theorem abs_entropyScalarTerm_tsum_sub_sum_range_le {K : ℕ} (hK : 1 ≤ K) :
    |(∑' h, entropyScalarTerm h) - ∑ h ∈ Finset.range K, entropyScalarTerm h| ≤
      4 * (K : ℝ) ^ (-1 / 2 : ℝ) := by
  let p : ℕ → ℝ := fun h => inverseThreeHalf (h + 1)
  have hp : Summable p := summable_inverseThreeHalf_add_one
  have hgp : Summable (fun h => 2 * p h) := hp.mul_left 2
  have hcomp := abs_tsum_sub_sum_range_le_of_le summable_entropyScalarTerm hgp
    entropyScalarTerm_nonneg (fun h => entropyScalarTerm_le_two_inverseThreeHalf h) K
  have hptail : (∑' h, p h) - ∑ h ∈ Finset.range K, p h =
      (∑' n, inverseThreeHalf n) - ∑ n ∈ Finset.range (K + 1), inverseThreeHalf n := by
    rw [← hp.sum_add_tsum_nat_add K, ← summable_inverseThreeHalf.sum_add_tsum_nat_add (K + 1)]
    simp only [add_sub_cancel_left]
    apply tsum_congr
    intro n
    dsimp [p]
    congr 1
  have hpbound := abs_inverseThreeHalf_tsum_sub_sum_range_le (N := K + 1) (by omega)
  have hKreal : ((K + 1 : ℕ) : ℝ) - 1 = (K : ℝ) := by push_cast; ring
  rw [hKreal] at hpbound
  calc
    |(∑' h, entropyScalarTerm h) - ∑ h ∈ Finset.range K, entropyScalarTerm h| ≤
        (∑' h, 2 * p h) - ∑ h ∈ Finset.range K, 2 * p h := hcomp
    _ = 2 * ((∑' h, p h) - ∑ h ∈ Finset.range K, p h) := by
      rw [tsum_mul_left, ← Finset.mul_sum]
      ring
    _ = 2 * ((∑' n, inverseThreeHalf n) -
        ∑ n ∈ Finset.range (K + 1), inverseThreeHalf n) := by rw [hptail]
    _ ≤ 2 * (2 * (K : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hpbound) (by norm_num)
    _ = 4 * (K : ℝ) ^ (-1 / 2 : ℝ) := by ring

lemma summable_entropyLogTerm_local : Summable entropyLogTerm := by
  rw [← summable_nat_add_iff 1]
  apply (summable_entropyScalarTerm.mul_left 2).congr
  intro h
  unfold entropyLogTerm entropyScalarTerm
  ring

theorem tsum_entropyLogTerm_eq_two_tsum_entropyScalarTerm :
    (∑' k, entropyLogTerm k) = 2 * ∑' h, entropyScalarTerm h := by
  rw [summable_entropyLogTerm_local.tsum_eq_zero_add]
  have heq : (fun h : ℕ => entropyLogTerm (h + 1)) =
      (fun h => 2 * entropyScalarTerm h) := by
    funext h
    unfold entropyLogTerm entropyScalarTerm
    ring
  rw [heq, tsum_mul_left]
  simp [entropyLogTerm]

/-- The original entropy-series tail against the same finite scalar sum used
by the finite Fourier correlation calculation. -/
theorem abs_tsum_entropyLogTerm_sub_two_sum_range_le {K : ℕ} (hK : 1 ≤ K) :
    |(∑' k, entropyLogTerm k) -
      2 * ∑ h ∈ Finset.range K, entropyScalarTerm h| ≤
      8 * (K : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [tsum_entropyLogTerm_eq_two_tsum_entropyScalarTerm]
  calc
    |2 * (∑' h, entropyScalarTerm h) -
        2 * ∑ h ∈ Finset.range K, entropyScalarTerm h| =
        2 * |(∑' h, entropyScalarTerm h) -
          ∑ h ∈ Finset.range K, entropyScalarTerm h| := by
      rw [show 2 * (∑' h, entropyScalarTerm h) -
          2 * ∑ h ∈ Finset.range K, entropyScalarTerm h =
        2 * ((∑' h, entropyScalarTerm h) -
          ∑ h ∈ Finset.range K, entropyScalarTerm h) by ring, abs_mul]
      norm_num
    _ ≤ 2 * (4 * (K : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (abs_entropyScalarTerm_tsum_sub_sum_range_le hK) (by norm_num)
    _ = 8 * (K : ℝ) ^ (-1 / 2 : ℝ) := by ring

end LargestTypicalDegrees
