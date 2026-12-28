/-
Poisson mixtures of rank-conditional probability laws.  This formalizes the
rank part of Poissonization independently of the BOO determinantal theorem:
each conditional law is supported at its advertised rank, and rank statistics
integrate against the ordinary Poisson series.
-/
import PoissonMoments

open scoped BigOperators Topology NNReal Nat ENNReal
open Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- The Poisson mass as a nonnegative real, convenient for scaling measures. -/
noncomputable def poissonNNWeight (r : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (poissonWeight r n).toNNReal

lemma hasSum_poissonNNWeight (r : ℝ≥0) : HasSum (poissonNNWeight r) 1 := by
  unfold poissonNNWeight
  simpa only [Real.toNNReal_one] using
    (hasSum_poissonWeight r).toNNReal (poissonWeight_nonneg r)

@[simp] lemma coe_poissonNNWeight (r : ℝ≥0) (n : ℕ) :
    (poissonNNWeight r n : ℝ) = poissonWeight r n :=
  Real.coe_toNNReal _ (poissonWeight_nonneg r n)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Poisson randomization of a family of rank-conditional laws on one space. -/
noncomputable def poissonMixture (r : ℝ≥0) (μ : ℕ → Measure Ω) : Measure Ω :=
  Measure.sum (fun n => poissonNNWeight r n • μ n)

instance (r : ℝ≥0) (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] :
    IsProbabilityMeasure (poissonMixture r μ) where
  measure_univ := by
    simp only [poissonMixture, Measure.sum_apply_of_countable, Measure.smul_apply,
      measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact (ENNReal.hasSum_coe.2 (hasSum_poissonNNWeight r)).tsum_eq

section RankStatistics

variable (r : ℝ≥0) (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
variable (N : Ω → ℕ) (hN : ∀ n, ∀ᵐ ω ∂μ n, N ω = n)
include hN

/-- Integrability of a rank statistic under a Poisson mixture, given absolute
summability of its Poisson-weighted values. -/
lemma integrable_comp_rank_poissonMixture (F : ℕ → ℝ)
    (hF : Summable fun n => poissonWeight r n * ‖F n‖) :
    Integrable (fun ω => F (N ω)) (poissonMixture r μ) := by
  have hInt (n : ℕ) : Integrable (fun ω => F (N ω)) (μ n) := by
    have hc : Integrable (fun _ : Ω => F n) (μ n) := integrable_const _
    apply hc.congr
    filter_upwards [hN n] with ω hω
    simp [hω]
  have hEvalNorm (n : ℕ) : ∫ ω, ‖F (N ω)‖ ∂μ n = ‖F n‖ := by
    calc
      (∫ ω, ‖F (N ω)‖ ∂μ n) = ∫ _ : Ω, ‖F n‖ ∂μ n := by
        apply integral_congr_ae
        filter_upwards [hN n] with ω hω
        simp [hω]
      _ = ‖F n‖ := by simp
  apply integrable_sum_measure
  · intro n
    exact (hInt n).smul_measure ENNReal.coe_ne_top
  · apply hF.congr
    intro n
    rw [integral_smul_nnreal_measure, hEvalNorm]
    rw [NNReal.smul_def, coe_poissonNNWeight, smul_eq_mul]

/-- Integral of any absolutely Poisson-summable rank statistic. -/
theorem integral_comp_rank_poissonMixture (F : ℕ → ℝ)
    (hF : Summable fun n => poissonWeight r n * ‖F n‖) :
    (∫ ω, F (N ω) ∂poissonMixture r μ) = ∑' n, poissonWeight r n * F n := by
  have hEval (n : ℕ) : ∫ ω, F (N ω) ∂μ n = F n := by
    calc
      (∫ ω, F (N ω) ∂μ n) = ∫ _ : Ω, F n ∂μ n := by
        apply integral_congr_ae
        filter_upwards [hN n] with ω hω
        simp [hω]
      _ = F n := by simp
  have hs := hasSum_integral_measure
    (integrable_comp_rank_poissonMixture r μ N hN F hF)
  have hsum : HasSum (fun n => poissonWeight r n * F n)
      (∫ ω, F (N ω) ∂poissonMixture r μ) := by
    apply hs.congr_fun
    intro n
    rw [integral_smul_nnreal_measure, hEval]
    rw [NNReal.smul_def, coe_poissonNNWeight, smul_eq_mul]
  exact hsum.tsum_eq.symm

/-- The rank itself has exactly the Poisson mean. -/
theorem integral_rank_poissonMixture :
    (∫ ω, (N ω : ℝ) ∂poissonMixture r μ) = (r : ℝ) := by
  have hF : Summable fun n => poissonWeight r n * ‖(n : ℝ)‖ := by
    have h := (hasSum_poissonWeight_mul r).summable
    apply h.congr
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [integral_comp_rank_poissonMixture r μ N hN (fun n => (n : ℝ)) hF]
  exact (hasSum_poissonWeight_mul r).tsum_eq

/-- The squared rank has exactly the Poisson second moment. -/
theorem integral_rank_sq_poissonMixture :
    (∫ ω, (N ω : ℝ) ^ 2 ∂poissonMixture r μ) = (r : ℝ) ^ 2 + (r : ℝ) := by
  have hF : Summable fun n => poissonWeight r n * ‖(n : ℝ) ^ 2‖ := by
    have h := (hasSum_poissonWeight_sq r).summable
    apply h.congr
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have h := integral_comp_rank_poissonMixture r μ N hN
    (fun n => (n : ℝ) ^ 2) hF
  rw [(hasSum_poissonWeight_sq r).tsum_eq] at h
  calc
    (∫ ω, (N ω : ℝ) ^ 2 ∂poissonMixture r μ) = (r : ℝ) * ((r : ℝ) + 1) := h
    _ = (r : ℝ) ^ 2 + (r : ℝ) := by ring

lemma memLp_rank_poissonMixture :
    MemLp (fun ω => (N ω : ℝ)) 2 (poissonMixture r μ) := by
  apply (memLp_two_iff_integrable_sq (by
    have hInt := integrable_comp_rank_poissonMixture r μ N hN
      (fun n => (n : ℝ)) (by
        have h := (hasSum_poissonWeight_mul r).summable
        apply h.congr
        intro n
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)])
    exact hInt.aestronglyMeasurable)).2
  have hF : Summable fun n => poissonWeight r n * ‖(n : ℝ) ^ 2‖ := by
    have h := (hasSum_poissonWeight_sq r).summable
    apply h.congr
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact integrable_comp_rank_poissonMixture r μ N hN (fun n => (n : ℝ) ^ 2) hF

/-- Rank variance under the Poisson mixture is the Poisson rate. -/
theorem variance_rank_poissonMixture :
    ProbabilityTheory.variance (fun ω => (N ω : ℝ)) (poissonMixture r μ) = (r : ℝ) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_rank_poissonMixture r μ N hN)]
  change (∫ ω, (N ω : ℝ) ^ 2 ∂poissonMixture r μ) -
    (∫ ω, (N ω : ℝ) ∂poissonMixture r μ) ^ 2 = (r : ℝ)
  rw [integral_rank_sq_poissonMixture r μ N hN,
    integral_rank_poissonMixture r μ N hN]
  ring

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Conditioning a Poisson mixture on a rank recovers that rank's law. -/
theorem poissonMixture_restrict_rank (n : ℕ) :
    (poissonMixture r μ).restrict {ω | N ω = n} = poissonNNWeight r n • μ n := by
  unfold poissonMixture
  rw [Measure.restrict_sum_of_countable]
  simp_rw [Measure.restrict_smul]
  have hrank (k : ℕ) : (μ k).restrict {ω | N ω = n} =
      if k = n then μ n else 0 := by
    by_cases hk : k = n
    · subst k
      rw [if_pos rfl]
      calc
        (μ n).restrict {ω | N ω = n} = (μ n).restrict (fun x => N x = n) :=
          congrArg (fun s : Set Ω => (μ n).restrict s) (by ext ω; rfl)
        _ = μ n := Measure.restrict_eq_self_of_ae_mem (hN n)
    · rw [if_neg hk, Measure.restrict_eq_zero, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hN k] with ω hω
      simp only [hω]
      exact hk
  ext s hs
  simp only [Measure.sum_apply _ hs, hrank, Measure.smul_apply]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- On an event contained in one rank, the mixture and conditional
probabilities differ exactly by the Poisson mass. -/
theorem measureReal_poissonMixture_of_subset_rank
    (n : ℕ) {s : Set Ω} (hs : s ⊆ {ω | N ω = n}) :
    (poissonMixture r μ).real s = poissonWeight r n * (μ n).real s := by
  have heq : (poissonMixture r μ).real s =
      ((poissonMixture r μ).restrict {ω | N ω = n}).real s := by
    simp only [measureReal_def, Measure.restrict_eq_self _ hs]
  rw [heq, poissonMixture_restrict_rank r μ N hN n,
    measureReal_nnreal_smul_apply, coe_poissonNNWeight]

/-- De-Poissonization of a tail bound, with the exact inverse-Poisson-mass
normalization. -/
theorem measureReal_conditional_le_div_poissonWeight
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet s) (hr : 0 < poissonWeight r n) :
    (μ n).real s ≤ (poissonMixture r μ).real s / poissonWeight r n := by
  have hinter : poissonWeight r n * (μ n).real s =
      (poissonMixture r μ).real (s ∩ {ω | N ω = n}) := by
    have heq := congrArg (fun ν : Measure Ω => ν.real s)
      (poissonMixture_restrict_rank r μ N hN n)
    simp only [measureReal_nnreal_smul_apply, coe_poissonNNWeight,
      measureReal_restrict_apply hs] at heq
    exact heq.symm
  have hle : (poissonMixture r μ).real (s ∩ {ω | N ω = n}) ≤
      (poissonMixture r μ).real s := by
    exact measureReal_mono (Set.inter_subset_left) (measure_ne_top _ _)
  apply (le_div_iff₀ hr).2
  rw [mul_comm]
  exact hinter ▸ hle

end RankStatistics

end LargestTypicalDegrees.Poissonized
