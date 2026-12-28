/-
Deterministic clipping estimates and the coupling-independent Borel--Cantelli
step for the almost-sure Plancherel entropy argument.

This file does not assume the strong-Rayleigh or determinantal inputs.  Those
can be supplied separately to obtain the summable tail hypothesis used below.
-/
import Mathlib

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.Concentration

/-- Clipping to the interval `[-C, C]`. -/
def clip (C x : ℝ) : ℝ := max (-C) (min C x)

lemma clip_lipschitz (C : ℝ) : LipschitzWith 1 (clip C) := by
  exact (LipschitzWith.id.const_min C).const_max (-C)

lemma clip_mem_Icc {C x : ℝ} (hC : 0 ≤ C) : clip C x ∈ Set.Icc (-C) C := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_clip_le {C x : ℝ} (hC : 0 ≤ C) : |clip C x| ≤ C := by
  exact abs_le.mpr (clip_mem_Icc hC)

lemma abs_clip_sub_clip_le (C x y : ℝ) : |clip C x - clip C y| ≤ |x - y| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (clip_lipschitz C).dist_le_mul x y

/-- A unit change changes a clipped square by at most `2*C`. -/
lemma abs_clip_sq_sub_clip_sq_le {C x y : ℝ} (hC : 0 ≤ C)
    (hxy : |x - y| ≤ 1) : |(clip C x)^2 - (clip C y)^2| ≤ 2 * C := by
  have hd : |clip C x - clip C y| ≤ 1 :=
    (abs_clip_sub_clip_le C x y).trans hxy
  have hs : |clip C x + clip C y| ≤ 2 * C := by
    calc
      |clip C x + clip C y| ≤ |clip C x| + |clip C y| := abs_add_le _ _
      _ ≤ C + C := add_le_add (abs_clip_le hC) (abs_clip_le hC)
      _ = 2 * C := by ring
  calc
    |(clip C x)^2 - (clip C y)^2| =
        |clip C x - clip C y| * |clip C x + clip C y| := by
      rw [show (clip C x)^2 - (clip C y)^2 =
        (clip C x - clip C y) * (clip C x + clip C y) by ring, abs_mul]
    _ ≤ 1 * (2 * C) := mul_le_mul hd hs (abs_nonneg _) (by norm_num)
    _ = 2 * C := one_mul _

/-- The coarser `2*C+1` bound used in the paper's Lipschitz calculation. -/
lemma abs_clip_sq_sub_clip_sq_le_add_one {C x y : ℝ} (hC : 0 ≤ C)
    (hxy : |x - y| ≤ 1) : |(clip C x)^2 - (clip C y)^2| ≤ 2 * C + 1 := by
  exact (abs_clip_sq_sub_clip_sq_le hC hxy).trans (by linarith)

/-- Weighted clipped quadratic forms are Hamming-Lipschitz, term by term. -/
lemma abs_weighted_clip_sq_sum_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (x y : ι → ℝ)
    (hxy : ∀ i ∈ s, |x i - y i| ≤ 1) :
    |(∑ i ∈ s, w i * (clip C (x i))^2) -
      (∑ i ∈ s, w i * (clip C (y i))^2)| ≤
        (2 * C + 1) * ∑ i ∈ s, w i := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ s, (w i * (clip C (x i))^2 - w i * (clip C (y i))^2)| ≤
        ∑ i ∈ s, |w i * (clip C (x i))^2 - w i * (clip C (y i))^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, w i * |(clip C (x i))^2 - (clip C (y i))^2| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, w i * (2 * C + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (abs_clip_sq_sub_clip_sq_le_add_one hC (hxy i hi)) (hw i hi)
    _ = (2 * C + 1) * ∑ i ∈ s, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Summability of real measures of exceptional sets gives finiteness of the
corresponding extended-nonnegative-real series for a finite measure. -/
lemma tsum_measure_ne_top_of_summable_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : Summable fun n => μ.real (s n)) : (∑' n, μ (s n)) ≠ ∞ := by
  let p : ℕ → NNReal := fun n => (μ (s n)).toNNReal
  have hp : Summable fun n => (p n : ℝ) := by
    simpa only [p, Measure.real, ENNReal.coe_toNNReal_eq_toReal] using hs
  have htop := (ENNReal.tsum_coe_ne_top_iff_summable_coe).mpr hp
  simpa only [p, ENNReal.coe_toNNReal (measure_ne_top μ _)] using htop

/-- First Borel--Cantelli lemma in convergence form.  No independence and no
relation between the joint laws at different indices is required. -/
theorem ae_tendsto_zero_of_summable_measure_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbad : Summable fun n => μ.real {ω | δ n < |X n ω|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have htop : (∑' n, μ {ω | δ n < |X n ω|}) ≠ ∞ :=
    tsum_measure_ne_top_of_summable_real hbad
  filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
  have habs : Tendsto (fun n => |X n ω|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (X n ω)) _ hδ
    simpa only [Set.mem_ofPred_eq, not_lt] using hω
  exact (tendsto_zero_iff_abs_tendsto_zero (fun n => X n ω)).mpr habs

/-- Coupling-independent almost-sure convergence to a constant, from summable
real measures of shrinking deviation events. -/
theorem ae_tendsto_of_summable_measure_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ) (L : ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbad : Summable fun n => μ.real {ω | δ n < |X n ω - L|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_zero_of_summable_measure_real
    (fun n ω => X n ω - L) δ hδ hbad] with ω hω
  simpa using hω.add_const L

/-- Normalized form used for entropy: it is enough that the tail events for
`X n / r n - L` have summable real measures.  Again, the sequence may be coupled
arbitrarily across ranks. -/
theorem ae_tendsto_div_of_summable_measure_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) (L : ℝ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hbad : Summable fun n => μ.real {ω | δ n < |X n ω / r n - L|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω / r n) atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_zero_of_summable_measure_real
    (fun n ω => X n ω / r n - L) δ hδ hbad] with ω hω
  simpa using hω.add_const L

end LargestTypicalDegrees.Concentration


namespace LargestTypicalDegrees.Concentration

/-- Variant of the weighted estimate in which only a specified subset of terms
changes. -/
lemma abs_weighted_clip_sq_sum_sub_le_of_subset {ι : Type*} {t s : Finset ι}
    (hts : t ⊆ s) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C)
    (x y : ι → ℝ) (hxy : ∀ i ∈ t, |x i - y i| ≤ 1)
    (heq : ∀ i ∈ s, i ∉ t → x i = y i) :
    |(∑ i ∈ s, w i * (clip C (x i))^2) -
      (∑ i ∈ s, w i * (clip C (y i))^2)| ≤
        (2 * C + 1) * ∑ i ∈ t, w i := by
  have hd : (∑ i ∈ t, (w i * (clip C (x i))^2 - w i * (clip C (y i))^2)) =
      ∑ i ∈ s, (w i * (clip C (x i))^2 - w i * (clip C (y i))^2) := by
    apply Finset.sum_subset hts
    intro i his hit
    rw [heq i his hit]
    ring
  rw [← Finset.sum_sub_distrib, ← hd]
  have h := abs_weighted_clip_sq_sum_sub_le t w
    (fun i hi => hw i (hts hi)) hC x y hxy
  simpa only [← Finset.sum_sub_distrib] using h

/-- Sum over the integer window `[a,a+h)`. -/
noncomputable def windowSum (x : ℤ → ℝ) (a : ℤ) (h : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico a (a + (h : ℤ)), x k

lemma windowSum_update_of_notMem (x : ℤ → ℝ) (a i : ℤ) (h : ℕ) (v : ℝ)
    (hi : i ∉ Finset.Ico a (a + (h : ℤ))) :
    windowSum (Function.update x i v) a h = windowSum x a h := by
  exact Finset.sum_update_of_notMem hi x v

lemma windowSum_update_sub_of_mem (x : ℤ → ℝ) (a i : ℤ) (h : ℕ) (v : ℝ)
    (hi : i ∈ Finset.Ico a (a + (h : ℤ))) :
    windowSum (Function.update x i v) a h - windowSum x a h = v - x i := by
  rw [windowSum, windowSum, Finset.sum_update_of_mem hi]
  have hdecomp := Finset.sum_erase_add (Finset.Ico a (a + (h : ℤ))) x hi
  rw [Finset.sdiff_singleton_eq_erase]
  linarith

/-- All starts of length-`h` windows containing `i` lie in a set of cardinal
`h`. -/
lemma card_filter_window_mem_le (starts : Finset ℤ) (i : ℤ) (h : ℕ) :
    (starts.filter (fun a => i ∈ Finset.Ico a (a + (h : ℤ)))).card ≤ h := by
  let t := starts.filter (fun a => i ∈ Finset.Ico a (a + (h : ℤ)))
  have hsub : t ⊆ Finset.Icc (i - (h : ℤ) + 1) i := by
    intro a ha
    have hmem := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hmem
    omega
  calc
    t.card ≤ (Finset.Icc (i - (h : ℤ) + 1) i).card := Finset.card_le_card hsub
    _ = h := by simp [Int.card_Icc]

/-- Exact one-site estimate for the clipped energy at one lag. -/
lemma abs_clippedLagEnergy_update_sub_le (starts : Finset ℤ) (i : ℤ) (h : ℕ)
    (x : ℤ → ℝ) (v c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hv : |v - x i| ≤ 1) :
    |(∑ a ∈ starts, c * (clip C (windowSum (Function.update x i v) a h))^2) -
      (∑ a ∈ starts, c * (clip C (windowSum x a h))^2)| ≤
        (2 * C + 1) * (c * h) := by
  classical
  let t := starts.filter (fun a => i ∈ Finset.Ico a (a + (h : ℤ)))
  have hmain := abs_weighted_clip_sq_sum_sub_le_of_subset
    (t := t) (s := starts) (Finset.filter_subset _ _) (fun _ => c)
    (fun _ _ => hc) hC
    (fun a => windowSum (Function.update x i v) a h)
    (fun a => windowSum x a h) ?_ ?_
  · have hcard : (t.card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast card_filter_window_mem_le starts i h
    calc
      |(∑ a ∈ starts, c * (clip C (windowSum (Function.update x i v) a h))^2) -
        (∑ a ∈ starts, c * (clip C (windowSum x a h))^2)| ≤
          (2 * C + 1) * ∑ _a ∈ t, c := hmain
      _ = (2 * C + 1) * ((t.card : ℝ) * c) := by simp [nsmul_eq_mul]
      _ ≤ (2 * C + 1) * ((h : ℝ) * c) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right hcard hc
      _ = (2 * C + 1) * (c * h) := by ring
  · intro a ha
    have hmem := (Finset.mem_filter.mp ha).2
    rw [windowSum_update_sub_of_mem x a i h v hmem]
    exact hv
  · intro a ha hat
    have hnot : i ∉ Finset.Ico a (a + (h : ℤ)) := by
      intro hi
      exact hat (Finset.mem_filter.mpr ⟨ha, hi⟩)
    rw [windowSum_update_of_notMem x a i h v hnot]

/-- Finite clipped window energy.  The start sets may be any finite truncation;
no support or boundary hypothesis is needed for the Lipschitz estimate. -/
noncomputable def clippedWindowEnergy (C : ℝ) (c : ℕ → ℝ) (lags : Finset ℕ)
    (starts : ℕ → Finset ℤ) (x : ℤ → ℝ) : ℝ :=
  ∑ h ∈ lags, ∑ a ∈ starts h, c h * (clip C (windowSum x a h))^2

/-- The Hamming-Lipschitz bound used before applying strong-Rayleigh
concentration.  Updating one site by at most one changes the whole clipped
energy by at most `(2*C+1) * ∑ h, c_h*h`. -/
theorem abs_clippedWindowEnergy_update_sub_le (C : ℝ) (c : ℕ → ℝ)
    (lags : Finset ℕ) (starts : ℕ → Finset ℤ) (x : ℤ → ℝ) (i : ℤ) (v : ℝ)
    (hc : ∀ h ∈ lags, 0 ≤ c h) (hC : 0 ≤ C) (hv : |v - x i| ≤ 1) :
    |clippedWindowEnergy C c lags starts (Function.update x i v) -
      clippedWindowEnergy C c lags starts x| ≤
        (2 * C + 1) * ∑ h ∈ lags, c h * h := by
  unfold clippedWindowEnergy
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ h ∈ lags, ((∑ a ∈ starts h,
          c h * (clip C (windowSum (Function.update x i v) a h))^2) -
        (∑ a ∈ starts h, c h * (clip C (windowSum x a h))^2))| ≤
        ∑ h ∈ lags, |(∑ a ∈ starts h,
          c h * (clip C (windowSum (Function.update x i v) a h))^2) -
        (∑ a ∈ starts h, c h * (clip C (windowSum x a h))^2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ lags, (2 * C + 1) * (c h * h) := by
      apply Finset.sum_le_sum
      intro h hh
      exact abs_clippedLagEnergy_update_sub_le (starts h) i h x v (c h) C
        (hc h hh) hC hv
    _ = (2 * C + 1) * ∑ h ∈ lags, c h * h := by rw [Finset.mul_sum]

end LargestTypicalDegrees.Concentration


namespace LargestTypicalDegrees.Concentration

/-- Unnormalized-deviation version of the Borel--Cantelli reduction.  This is
the exact scaling step used to pass from an `O(n^(-9/2))` bound for
`|I_n-H*sqrt(n)|` to almost-sure convergence of `I_n/sqrt(n)`. -/
theorem ae_tendsto_div_of_summable_unnormalized_measure_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) (L : ℝ) (δ : ℕ → ℝ)
    (hr : ∀ n, r n ≠ 0) (hδ : Tendsto (fun n => δ n / |r n|) atTop (𝓝 0))
    (hbad : Summable fun n => μ.real {ω | δ n < |X n ω - r n * L|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω / r n) atTop (𝓝 L) := by
  have hsub (n : ℕ) (ω : Ω) :
      X n ω / r n - L = (X n ω - r n * L) / r n := by
    field_simp [hr n]
  have hevent (n : ℕ) :
      {ω | δ n / |r n| < |X n ω / r n - L|} =
        {ω | δ n < |X n ω - r n * L|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hsub, abs_div]
    exact div_lt_div_iff_of_pos_right (abs_pos.mpr (hr n))
  apply ae_tendsto_div_of_summable_measure_real X r L (fun n => δ n / |r n|) hδ
  simpa only [hevent] using hbad

end LargestTypicalDegrees.Concentration
