/-
Discharge the finite termwise-integration input for the Bessel correlation
calculation.  The only remaining analytic input is the actual Fourier identity
and its logarithmic summability field.
-/
import BesselCorrelationTail

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set Asymptotics

namespace LargestTypicalDegrees

/-- The weighted lag terms have absolutely summable period integrals.  This is
a consequence of logarithmic lag summability and the finite cosine-weight L¹
bound, not an additional analytic hypothesis. -/
theorem besselCorrelationSummabilityInput_of_fourier (t : ℝ) (K : ℕ)
    (input : BesselCorrelationFourierInput t) :
    BesselCorrelationSummabilityInput t K := by
  let C : ℕ → ℝ := fun h => besselLagCorrelation t ((h + 1 : ℕ) : ℤ)
  let Q : ℝ := 1 + PoissonMean.logCeil K
  let A : ℝ := 8 * PoissonMean.dirichletLogConst * Q ^ 2
  have hC : Summable C := summable_besselLagCorrelation t input
  have hAC : Summable (fun h => A * C h) := hC.mul_left A
  constructor
  apply Summable.of_norm_bounded hAC
  intro h
  have hC0 : 0 ≤ C h := besselLagCorrelation_nonneg t _
  have hcont : Continuous (lagWeightedTerm t K h) := by
    unfold lagWeightedTerm
    exact (by fun_prop : Continuous (fun u : ℝ =>
      2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * C h)).mul
        (PoissonMean.continuous_logCosineWeight K)
  have hpoint (u : ℝ) : ‖lagWeightedTerm t K h u‖ ≤
      (4 * C h) * |PoissonMean.logCosineWeight K u| := by
    have hcos : |1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos (((h + 1 : ℕ) : ℝ) * u),
        Real.cos_le_one (((h + 1 : ℕ) : ℝ) * u)]
    unfold lagWeightedTerm
    change ‖2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * C h *
      PoissonMean.logCosineWeight K u‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hC0]
    calc
      2 * |1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)| * C h *
          |PoissonMean.logCosineWeight K u| ≤
        2 * 2 * C h * |PoissonMean.logCosineWeight K u| := by gcongr
      _ = 4 * C h * |PoissonMean.logCosineWeight K u| := by ring
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    (hcont.norm.intervalIntegrable _ _)
    ((continuous_const.mul (PoissonMean.continuous_logCosineWeight K).abs :
      Continuous (fun u : ℝ => (4 * C h) *
        |PoissonMean.logCosineWeight K u|)).intervalIntegrable _ _)
    (fun u _hu => hpoint u)
  have hnonneg : 0 ≤ ∫ u in Set.Ioc (-Real.pi) Real.pi,
      ‖lagWeightedTerm t K h u‖ := by
    apply integral_nonneg_of_ae
    filter_upwards [] with u
    exact norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  calc
    (∫ u in (-Real.pi)..Real.pi, ‖lagWeightedTerm t K h u‖) ≤
        ∫ u in (-Real.pi)..Real.pi,
          (4 * C h) * |PoissonMean.logCosineWeight K u| := hmono
    _ = (4 * C h) * ∫ u in (-Real.pi)..Real.pi,
        |PoissonMean.logCosineWeight K u| := by rw [intervalIntegral.integral_const_mul]
    _ ≤ (4 * C h) * (2 * PoissonMean.dirichletLogConst * Q ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Q] using PoissonMean.integral_abs_logCosineWeight_le K
    _ = A * C h := by dsimp [A]; ring

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The infinite logarithmic lag-correlation contribution to the mean. -/
noncomputable def besselLagCorrelationTotal (t : ℝ) : ℝ :=
  ∑' h : ℕ, besselLagCorrelation t ((h + 1 : ℕ) : ℤ) *
    Real.log ((h + 1 : ℕ) : ℝ)

/-- The scalar mean assembled from the non-correlation and lag-correlation
parts.  The actual Plancherel-energy decomposition is proved separately. -/
noncomputable def besselMeanFromCorrelation (t : ℝ) : ℝ :=
  besselNonCorrelationMean t + 2 * besselLagCorrelationTotal t

lemma summable_besselLagCorrelationTotal (t : ℝ)
    (input : BesselCorrelationFourierInput t) :
    Summable (fun h : ℕ => besselLagCorrelation t ((h + 1 : ℕ) : ℤ) *
      Real.log ((h + 1 : ℕ) : ℝ)) := input.summable_log

/-- The cutoff tail of the logarithmic lag sum, using only the accepted
second-moment bound.  This avoids any fixed-order exponential-tail input. -/
theorem abs_besselLagCorrelationTotal_sub_sum_le {t : ℝ} (ht : 0 < t)
    (input : BesselCorrelationFourierInput t) (K : ℕ) :
    |besselLagCorrelationTotal t - besselLagCorrelationSum t K| ≤
      (2 * Real.pi ^ 2 * t ^ 2) / ((K : ℝ) + 1) := by
  let C : ℕ → ℝ := fun h => besselLagCorrelation t ((h + 1 : ℕ) : ℤ)
  let f : ℕ → ℝ := fun h => C h * Real.log ((h + 1 : ℕ) : ℝ)
  let q : ℕ → ℝ := fun h => ((h + 1 : ℕ) : ℝ) ^ 2 * C h
  let A : ℝ := ((K : ℝ) + 1)⁻¹
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hf : Summable f := input.summable_log
  have hq : Summable q := summable_sq_mul_besselLagCorrelation ht input
  have hfK : Summable (fun n => f (n + K)) := (summable_nat_add_iff K).2 hf
  have hqK : Summable (fun n => q (n + K)) := (summable_nat_add_iff K).2 hq
  have hcomp (n : ℕ) : f (n + K) ≤ A * q (n + K) := by
    let x : ℝ := ((n + K + 1 : ℕ) : ℝ)
    have hx : (K : ℝ) + 1 ≤ x := by
      dsimp [x]
      exact_mod_cast (show K + 1 ≤ n + K + 1 by omega)
    have hx0 : 0 < x := hK.trans_le hx
    have hlog : Real.log x ≤ x := by
      linarith [Real.log_le_sub_one_of_pos hx0]
    have hxq : x ≤ A * x ^ 2 := by
      rw [show A * x ^ 2 = x ^ 2 / ((K : ℝ) + 1) by
        dsimp [A]; field_simp]
      apply (le_div_iff₀ hK).2
      nlinarith [mul_le_mul_of_nonneg_right hx hx0.le]
    have hC0 : 0 ≤ C (n + K) := besselLagCorrelation_nonneg t _
    change C (n + K) * Real.log x ≤ A * (x ^ 2 * C (n + K))
    calc
      C (n + K) * Real.log x ≤ C (n + K) * x :=
        mul_le_mul_of_nonneg_left hlog hC0
      _ ≤ C (n + K) * (A * x ^ 2) := mul_le_mul_of_nonneg_left hxq hC0
      _ = A * (x ^ 2 * C (n + K)) := by ring
  have htail := Summable.tsum_le_tsum hcomp hfK (hqK.mul_left A)
  have hqsum : (∑' n, A * q (n + K)) =
      A * ((∑' h, q h) - ∑ h ∈ Finset.range K, q h) := by
    rw [tsum_mul_left, ← hq.sum_add_tsum_nat_add K]
    ring
  have hqnonneg (h : ℕ) : 0 ≤ q h :=
    mul_nonneg (sq_nonneg _) (besselLagCorrelation_nonneg t _)
  have hqtail : (∑' h, q h) - ∑ h ∈ Finset.range K, q h ≤ ∑' h, q h := by
    exact sub_le_self _ (Finset.sum_nonneg (fun h _ => hqnonneg h))
  have hQ := tsum_sq_mul_besselLagCorrelation_le ht input
  change |(∑' h, f h) - ∑ h ∈ Finset.range K, f h| ≤ _
  rw [← hf.sum_add_tsum_nat_add K]
  simp only [add_sub_cancel_left]
  calc
    |∑' n, f (n + K)| = ∑' n, f (n + K) := by
      rw [abs_of_nonneg]
      exact tsum_nonneg (fun n => mul_nonneg (besselLagCorrelation_nonneg t _)
        (Real.log_natCast_nonneg _))
    _ ≤ ∑' n, A * q (n + K) := htail
    _ = A * ((∑' h, q h) - ∑ h ∈ Finset.range K, q h) := hqsum
    _ ≤ A * ∑' h, q h := mul_le_mul_of_nonneg_left hqtail (by positivity)
    _ ≤ A * (2 * Real.pi ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (2 * Real.pi ^ 2 * t ^ 2) / ((K : ℝ) + 1) := by
      dsimp [A]
      field_simp

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Uniform-in-`t,K` form of the finite Fourier estimate.  The constant comes
only from the accepted global `T₀` error and logarithmic-kernel bounds. -/
theorem abs_besselLagCorrelationSum_sub_leading_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (L : ℕ) (hs : 0 < s)
      (hsinput : BesselCorrelationFourierInput s),
      |2 * besselLagCorrelationSum s L -
        16 * s / Real.pi ^ 2 * ∑ h ∈ Finset.range L, entropyScalarTerm h| ≤
      C * (1 + PoissonMean.logCeil L) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselT0_error_bound
  refine ⟨2 * C * PoissonMean.dirichletLogConst / Real.pi,
    div_pos (mul_pos (mul_pos (by norm_num) hCpos)
      PoissonMean.dirichletLogConst_pos) Real.pi_pos, ?_⟩
  intro s L hs hsinput
  have hsum := besselCorrelationSummabilityInput_of_fourier s L hsinput
  rw [show (fun h => entropyScalarTerm h) = (fun h =>
      Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)) by rfl]
  rw [besselLagCorrelationSum_eq s L hsinput hsum hs]
  have hbound : |periodIntegral (fun u =>
      (besselT0 |PoissonMean.poissonArgument s u| -
        |PoissonMean.poissonArgument s u| / Real.pi) *
        PoissonMean.logCosineWeight L u)| ≤
      C * PoissonMean.dirichletLogConst / Real.pi *
        (1 + PoissonMean.logCeil L) ^ 2 := by
    have hInt : IntegrableOn (fun u =>
        (besselT0 |PoissonMean.poissonArgument s u| -
          |PoissonMean.poissonArgument s u| / Real.pi) *
          PoissonMean.logCosineWeight L u) (Set.Ioc (-Real.pi) Real.pi) := by
      have hcc : IntegrableOn (fun u =>
          (besselT0 |PoissonMean.poissonArgument s u| -
            |PoissonMean.poissonArgument s u| / Real.pi) *
            PoissonMean.logCosineWeight L u) (Set.Icc (-Real.pi) Real.pi) := by
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        apply Continuous.continuousOn
        apply Continuous.mul
        · exact (continuous_besselT0.comp (by
            unfold PoissonMean.poissonArgument
            fun_prop)).sub (by
              unfold PoissonMean.poissonArgument
              fun_prop)
        · exact PoissonMean.continuous_logCosineWeight L
      exact hcc.mono_set Set.Ioc_subset_Icc_self
    have hW : IntegrableOn (fun u => |PoissonMean.logCosineWeight L u|)
        (Set.Ioc (-Real.pi) Real.pi) := by
      have hcc : IntegrableOn (fun u => |PoissonMean.logCosineWeight L u|)
          (Set.Icc (-Real.pi) Real.pi) :=
        (PoissonMean.continuous_logCosineWeight L).abs.continuousOn.integrableOn_compact
          isCompact_Icc
      exact hcc.mono_set Set.Ioc_subset_Icc_self
    have hmain := periodIntegral_norm_mul_le hCpos.le hInt hW (fun u hu => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (hC |PoissonMean.poissonArgument s u| (abs_nonneg _)) (abs_nonneg _))
    apply hmain.trans
    have hL := PoissonMean.integral_abs_logCosineWeight_le L
    rw [intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hL
    calc
      C * ((2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi,
          |PoissonMean.logCosineWeight L u|) =
          (C / (2 * Real.pi)) * ∫ u in Set.Ioc (-Real.pi) Real.pi,
            |PoissonMean.logCosineWeight L u| := by ring
      _ ≤ (C / (2 * Real.pi)) * (2 * PoissonMean.dirichletLogConst *
          (1 + PoissonMean.logCeil L) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hL
      _ = C * PoissonMean.dirichletLogConst / Real.pi *
          (1 + PoissonMean.logCeil L) ^ 2 := by
        field_simp [Real.pi_ne_zero] <;> ring
  have habs : |(16 * s / Real.pi ^ 2 * ∑ h ∈ Finset.range L,
      Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) -
      2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument s u| -
          |PoissonMean.poissonArgument s u| / Real.pi) *
          PoissonMean.logCosineWeight L u) -
      16 * s / Real.pi ^ 2 * ∑ h ∈ Finset.range L,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1))| =
      2 * |periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument s u| -
          |PoissonMean.poissonArgument s u| / Real.pi) *
          PoissonMean.logCosineWeight L u)| := by
    rw [show (16 * s / Real.pi ^ 2 * ∑ h ∈ Finset.range L,
      Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) -
      2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument s u| -
          |PoissonMean.poissonArgument s u| / Real.pi) *
          PoissonMean.logCosineWeight L u) -
      16 * s / Real.pi ^ 2 * ∑ h ∈ Finset.range L,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)) =
      -2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument s u| -
          |PoissonMean.poissonArgument s u| / Real.pi) *
          PoissonMean.logCosineWeight L u) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [habs]
  calc
    2 * |periodIntegral (fun u =>
      (besselT0 |PoissonMean.poissonArgument s u| -
        |PoissonMean.poissonArgument s u| / Real.pi) *
        PoissonMean.logCosineWeight L u)| ≤
        2 * (C * PoissonMean.dirichletLogConst / Real.pi *
          (1 + PoissonMean.logCeil L) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (2 * C * PoissonMean.dirichletLogConst / Real.pi) *
        (1 + PoissonMean.logCeil L) ^ 2 := by ring

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The assembled Bessel mean has the paper's logarithm-squared error, with a
single constant valid for every actual Fourier input and every `t ≥ 1`. -/
theorem exists_besselMeanFromCorrelation_sub_entropy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 1 ≤ t)
      (input : BesselCorrelationFourierInput t),
      |besselMeanFromCorrelation t - sineEntropyConstant * t| ≤
        C * (1 + Real.log t) ^ 2 := by
  obtain ⟨A, hApos, hfinite⟩ := abs_besselLagCorrelationSum_sub_leading_uniform
  refine ⟨1545 + 4 * Real.pi ^ 2 + 64 / Real.pi ^ 2 + 16 * A, by positivity, ?_⟩
  intro t ht input
  let K : ℕ := ⌈t ^ 2⌉₊
  let L : ℝ := Real.log t
  let Q : ℝ := 1 + PoissonMean.logCeil K
  let N : ℝ := besselNonCorrelationMean t -
    8 * t * Real.log (2 * Real.pi) / Real.pi ^ 2
  let F : ℝ := 2 * besselLagCorrelationSum t K -
    16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K, entropyScalarTerm h
  let R : ℝ := 2 * (besselLagCorrelationTotal t - besselLagCorrelationSum t K)
  let E : ℝ := -8 * t / Real.pi ^ 2 *
    ((∑' k, entropyLogTerm k) - 2 * ∑ h ∈ Finset.range K, entropyScalarTerm h)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hL0 : 0 ≤ L := Real.log_nonneg ht
  have hKreal : t ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      linarith
    exact_mod_cast h1
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  have hN : |N| ≤ 1288 + 257 * L := by
    exact abs_besselNonCorrelationMean_sub_reference_main_le ht
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    positivity [PoissonMean.logCeil_nonneg K]
  have hKupper : (K : ℝ) < t ^ 2 + 1 := by
    exact Nat.ceil_lt_add_one (sq_nonneg t)
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlogarg : PoissonMean.logCeil K ≤ Real.log 4 + 2 * L := by
    dsimp [PoissonMean.logCeil]
    have harg : (K : ℝ) + 1 ≤ 4 * t ^ 2 := by nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < (K : ℝ) + 1) harg
    have hrewrite : Real.log (4 * t ^ 2) = Real.log 4 + 2 * L := by
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 ht0.ne'),
        Real.log_pow]
      dsimp [L]
    rw [hrewrite] at hlog
    exact hlog
  have hQ : Q ≤ 4 * (1 + L) := by
    dsimp [Q]
    linarith
  have hQsq : Q ^ 2 ≤ 16 * (1 + L) ^ 2 := by
    calc
      Q ^ 2 ≤ (4 * (1 + L)) ^ 2 := by gcongr
      _ = 16 * (1 + L) ^ 2 := by ring
  have hF : |F| ≤ 16 * A * (1 + L) ^ 2 := by
    have h := hfinite t K ht0 input
    change |F| ≤ A * Q ^ 2 at h
    apply h.trans
    calc
      A * Q ^ 2 ≤ A * (16 * (1 + L) ^ 2) :=
        mul_le_mul_of_nonneg_left hQsq hApos.le
      _ = 16 * A * (1 + L) ^ 2 := by ring
  have htail : |besselLagCorrelationTotal t - besselLagCorrelationSum t K| ≤
      2 * Real.pi ^ 2 := by
    have h := abs_besselLagCorrelationTotal_sub_sum_le ht0 input K
    apply h.trans
    apply (div_le_iff₀ hKpos).2
    have htK : t ^ 2 ≤ (K : ℝ) + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left htK
      (by positivity : 0 ≤ 2 * Real.pi ^ 2)]
  have hR : |R| ≤ 4 * Real.pi ^ 2 := by
    dsimp [R]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hrpow : (K : ℝ) ^ (-1 / 2 : ℝ) ≤ t⁻¹ := by
    have hdec := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) hKreal (by norm_num :
      (-1 / 2 : ℝ) ≤ 0)
    apply hdec.trans
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (sq_nonneg t), ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
  have hent : |(∑' k, entropyLogTerm k) -
      2 * ∑ h ∈ Finset.range K, entropyScalarTerm h| ≤ 8 * t⁻¹ := by
    have h := abs_tsum_entropyLogTerm_sub_two_sum_range_le hK1
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 8)]
  have hE : |E| ≤ 64 / Real.pi ^ 2 := by
    dsimp [E]
    have hcoef : 0 ≤ 8 * t / Real.pi ^ 2 := by positivity
    rw [abs_mul, show |-8 * t / Real.pi ^ 2| = 8 * t / Real.pi ^ 2 by
      rw [show -8 * t / Real.pi ^ 2 = -(8 * t / Real.pi ^ 2) by ring,
        abs_neg, abs_of_nonneg hcoef]]
    calc
      8 * t / Real.pi ^ 2 * |(∑' k, entropyLogTerm k) -
          2 * ∑ h ∈ Finset.range K, entropyScalarTerm h| ≤
        8 * t / Real.pi ^ 2 * (8 * t⁻¹) :=
        mul_le_mul_of_nonneg_left hent hcoef
      _ = 64 / Real.pi ^ 2 := by
        field_simp [ht0.ne', Real.pi_ne_zero] <;> ring
  have hid : besselMeanFromCorrelation t - sineEntropyConstant * t =
      N + F + R + E := by
    have hnc := besselNonCorrelationMean_sub_sineEntropyConstant t
    dsimp [N, F, R, E, besselMeanFromCorrelation]
    linear_combination hnc
  have hB1 : 1 ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
  have hBL : L ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
  have hconst : 4 * Real.pi ^ 2 + 64 / Real.pi ^ 2 ≤
      (4 * Real.pi ^ 2 + 64 / Real.pi ^ 2) * (1 + L) ^ 2 := by
    have hnonneg : 0 ≤ 4 * Real.pi ^ 2 + 64 / Real.pi ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hB1 hnonneg]
  rw [hid]
  calc
    |N + F + R + E| ≤ (|N| + |F| + |R|) + |E| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
    _ ≤ (1288 + 257 * L) + 16 * A * (1 + L) ^ 2 +
        4 * Real.pi ^ 2 + 64 / Real.pi ^ 2 := by
      exact add_le_add (add_le_add (add_le_add hN hF) hR) hE
    _ ≤ (1545 + 4 * Real.pi ^ 2 + 64 / Real.pi ^ 2 + 16 * A) *
        (1 + L) ^ 2 := by nlinarith

/-- Faithful asymptotic form of the assembled scalar mean estimate on the
filter `atTop`. -/
theorem besselMeanFromCorrelation_sub_entropy_isBigO
    (input : ∀ t : ℝ, BesselCorrelationFourierInput t) :
    (fun t : ℝ => besselMeanFromCorrelation t - sineEntropyConstant * t) =O[atTop]
      (fun t => Real.log t ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselMeanFromCorrelation_sub_entropy_bound
  refine IsBigO.of_bound (C * 9) ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hL1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlog
  have hbound := hC t ht1 (input t)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply hbound.trans
  have hlog0 : 0 ≤ Real.log t := by linarith
  have hid : 1 + Real.log t ≤ 3 * Real.log t := by linarith
  calc
    C * (1 + Real.log t) ^ 2 ≤ C * (3 * Real.log t) ^ 2 := by gcongr
    _ = (C * 9) * Real.log t ^ 2 := by ring

end LargestTypicalDegrees
