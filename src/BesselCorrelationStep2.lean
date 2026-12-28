/-
Finite Fourier integration for the Bessel lag-correlation sum.

Cosine orthogonality and the scalar `T₀` integration are proved explicitly.
Only the actual lag-correlation Fourier identity and its log-summability are
part of the input interface.
-/
import BesselNonCorrelationMean
import BesselLeadingComplete
import BesselDerivative
import AbsSineFourier
import LogCosineWeightL1

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Integral on one full period, with the standard `1/(2π)` normalization. -/
noncomputable def periodIntegral (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi, f u

lemma periodIntegral_eq_interval (f : ℝ → ℝ) :
    periodIntegral f = (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, f u := by
  unfold periodIntegral
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

lemma integral_cos_linear_of_ne_zero (c a b : ℝ) (hc : c ≠ 0) :
    (∫ u in a..b, Real.cos (c * u)) =
      (Real.sin (c * b) - Real.sin (c * a)) / c := by
  have h := intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x)
    (a := a) (b := b) (c := c) hc
  rw [integral_cos] at h
  simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using h

lemma sin_int_mul_neg_pi (m : ℤ) : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
  rw [show (m : ℝ) * (-Real.pi) = ((-m : ℤ) : ℝ) * Real.pi by
    push_cast
    ring]
  exact Real.sin_int_mul_pi _

lemma integral_cos_int_mul_cos_int_mul_of_ne (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) (hplus : m + n ≠ 0) :
    (∫ u in (-Real.pi)..Real.pi,
      Real.cos ((m : ℝ) * u) * Real.cos ((n : ℝ) * u)) = 0 := by
  have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
  have hsubR : (m : ℝ) - (n : ℝ) ≠ 0 := by exact_mod_cast hsub
  have hplusR : (m : ℝ) + (n : ℝ) ≠ 0 := by exact_mod_cast hplus
  have hprod : (fun u : ℝ => Real.cos ((m : ℝ) * u) * Real.cos ((n : ℝ) * u)) =
      (fun u => (Real.cos (((m : ℝ) - (n : ℝ)) * u) +
        Real.cos (((m : ℝ) + (n : ℝ)) * u)) / 2) := by
    funext u
    rw [show ((m : ℝ) - (n : ℝ)) * u = (m : ℝ) * u - (n : ℝ) * u by ring,
      show ((m : ℝ) + (n : ℝ)) * u = (m : ℝ) * u + (n : ℝ) * u by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hfi : IntervalIntegrable (fun u : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * u))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (fun u : ℝ => Real.cos (((m : ℝ) - (n : ℝ)) * u))).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun u : ℝ => Real.cos (((m : ℝ) + (n : ℝ)) * u))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (fun u : ℝ => Real.cos (((m : ℝ) + (n : ℝ)) * u))).intervalIntegrable _ _
  rw [hprod, intervalIntegral.integral_div,
    intervalIntegral.integral_add hfi hgi,
    integral_cos_linear_of_ne_zero _ _ _ hsubR,
    integral_cos_linear_of_ne_zero _ _ _ hplusR]
  have hsin1a : Real.sin (((m : ℝ) - (n : ℝ)) * Real.pi) = 0 := by
    convert Real.sin_int_mul_pi (m - n) using 1 <;> push_cast <;> ring
  have hsin1b : Real.sin (((m : ℝ) - (n : ℝ)) * (-Real.pi)) = 0 := by
    convert sin_int_mul_neg_pi (m - n) using 1 <;> push_cast <;> ring
  have hsin2a : Real.sin (((m : ℝ) + (n : ℝ)) * Real.pi) = 0 := by
    convert Real.sin_int_mul_pi (m + n) using 1 <;> push_cast <;> ring
  have hsin2b : Real.sin (((m : ℝ) + (n : ℝ)) * (-Real.pi)) = 0 := by
    convert sin_int_mul_neg_pi (m + n) using 1 <;> push_cast <;> ring
  rw [hsin1a, hsin1b, hsin2a, hsin2b]
  ring

lemma integral_cos_int_mul_sq (m : ℤ) (hm : m ≠ 0) :
    (∫ u in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * u) ^ 2) = Real.pi := by
  have hm2R : (2 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hm)
  have hprod : (fun u : ℝ => Real.cos ((m : ℝ) * u) ^ 2) =
      (fun u => (1 / 2 : ℝ) + Real.cos ((2 * (m : ℝ)) * u) / 2) := by
    funext u
    rw [Real.cos_sq]
    congr 2
    ring
  have hconst : IntervalIntegrable (fun _u : ℝ => (1 / 2 : ℝ)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (fun _u : ℝ => (1 / 2 : ℝ))).intervalIntegrable _ _
  have hosc : IntervalIntegrable (fun u : ℝ => Real.cos ((2 * (m : ℝ)) * u) / 2)
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (fun u : ℝ => Real.cos ((2 * (m : ℝ)) * u) / 2)).intervalIntegrable _ _
  rw [hprod, intervalIntegral.integral_add hconst hosc,
    intervalIntegral.integral_const, intervalIntegral.integral_div,
    integral_cos_linear_of_ne_zero _ _ _ hm2R]
  have hsin1 : Real.sin ((2 * (m : ℝ)) * Real.pi) = 0 := by
    convert Real.sin_int_mul_pi (2 * m) using 1 <;> push_cast <;> ring
  have hsin2 : Real.sin ((2 * (m : ℝ)) * (-Real.pi)) = 0 := by
    convert sin_int_mul_neg_pi (2 * m) using 1 <;> push_cast <;> ring
  rw [hsin1, hsin2]
  ring

lemma periodIntegral_cos_int_mul_cos_int_mul_of_ne (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) (hplus : m + n ≠ 0) :
    periodIntegral (fun u => Real.cos ((m : ℝ) * u) * Real.cos ((n : ℝ) * u)) = 0 := by
  rw [periodIntegral_eq_interval, integral_cos_int_mul_cos_int_mul_of_ne m n hm hn hmn hplus,
    mul_zero]

lemma periodIntegral_cos_int_mul_sq (m : ℤ) (hm : m ≠ 0) :
    periodIntegral (fun u => Real.cos ((m : ℝ) * u) ^ 2) = 1 / 2 := by
  rw [periodIntegral_eq_interval, integral_cos_int_mul_sq m hm]
  field_simp [Real.pi_ne_zero]

lemma periodIntegral_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi))
    (hg : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi)) :
    periodIntegral (fun u => f u + g u) = periodIntegral f + periodIntegral g := by
  unfold periodIntegral
  rw [integral_add hf hg]
  ring

lemma periodIntegral_sub {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi))
    (hg : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi)) :
    periodIntegral (fun u => f u - g u) = periodIntegral f - periodIntegral g := by
  unfold periodIntegral
  rw [integral_sub hf hg]
  ring

lemma periodIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) :
    periodIntegral (fun u => c * f u) = c * periodIntegral f := by
  unfold periodIntegral
  rw [integral_const_mul]
  ring

lemma periodIntegral_sum {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ)
    (hInt : ∀ i ∈ s, IntegrableOn (G i) (Set.Ioc (-Real.pi) Real.pi)) :
    periodIntegral (fun u => ∑ i ∈ s, G i u) = ∑ i ∈ s, periodIntegral (G i) := by
  unfold periodIntegral
  rw [MeasureTheory.integral_finsetSum s (fun i hi => hInt i hi), Finset.mul_sum]

lemma periodIntegral_cos_int_mul (m : ℤ) (hm : m ≠ 0) :
    periodIntegral (fun u => Real.cos ((m : ℝ) * u)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [periodIntegral_eq_interval, integral_cos_linear_of_ne_zero _ _ _ hmR]
  have hsin1 : Real.sin ((m : ℝ) * Real.pi) = 0 := by
    convert Real.sin_int_mul_pi m using 1 <;> push_cast <;> ring
  have hsin2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
    convert sin_int_mul_neg_pi m using 1 <;> push_cast <;> ring
  rw [hsin1, hsin2]
  ring

/-- The actual lag-correlation coefficients. -/
noncomputable def besselLagCorrelation (t : ℝ) (h : ℤ) : ℝ :=
  ∑' i : ℤ, besselProjection (i + h) i t ^ 2

/-- Exact analytic input still required from the projection-kernel analysis. -/
structure BesselCorrelationFourierInput (t : ℝ) : Prop where
  fourier : ∀ u : ℝ,
    2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) =
      besselT0 |PoissonMean.poissonArgument t u|
  summable_log : Summable (fun h : ℕ =>
    besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * Real.log ((h + 1 : ℕ) : ℝ))

/-- A single weighted lag term. -/
noncomputable def lagWeightedTerm (t : ℝ) (K : ℕ) (h : ℕ) (u : ℝ) : ℝ :=
  2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
    besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * PoissonMean.logCosineWeight K u

lemma periodIntegral_lagWeightedTerm (t : ℝ) (K : ℕ) (h : ℕ) :
    periodIntegral (lagWeightedTerm t K h) =
      if h < K then -besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * Real.log ((h + 1 : ℕ) : ℝ) else 0 := by
  let m : ℤ := (h + 1 : ℕ)
  have hm : m ≠ 0 := by
    dsimp [m]
    positivity
  by_cases hK : h < K
  all_goals
  have hfun : lagWeightedTerm t K h = fun u =>
      2 * besselLagCorrelation t m * PoissonMean.logCosineWeight K u -
        2 * besselLagCorrelation t m *
          ∑ j ∈ Finset.range K, Real.log ((j + 1 : ℕ) : ℝ) *
            (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u)) := by
    funext u
    unfold lagWeightedTerm PoissonMean.logCosineWeight
    simp only [m, Int.cast_natCast, Finset.mul_sum]
    ring_nf
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hfirstInt : IntegrableOn (fun u =>
      2 * besselLagCorrelation t m * PoissonMean.logCosineWeight K u)
      (Set.Ioc (-Real.pi) Real.pi) := by
    have hcc : IntegrableOn (fun u =>
        2 * besselLagCorrelation t m * PoissonMean.logCosineWeight K u) (Set.Icc (-Real.pi) Real.pi) :=
      (continuous_const.mul (PoissonMean.continuous_logCosineWeight K)).continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
    exact hcc.mono_set Set.Ioc_subset_Icc_self
  have hsecondInt : IntegrableOn (fun u =>
      2 * besselLagCorrelation t m *
        ∑ j ∈ Finset.range K, Real.log ((j + 1 : ℕ) : ℝ) *
          (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))
      (Set.Ioc (-Real.pi) Real.pi) := by
    have hcc : IntegrableOn (fun u =>
        2 * besselLagCorrelation t m *
          ∑ j ∈ Finset.range K, Real.log ((j + 1 : ℕ) : ℝ) *
            (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))
        (Set.Icc (-Real.pi) Real.pi) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      apply continuous_const.mul
      apply continuous_finsetSum
      intro j hj
      fun_prop
    exact hcc.mono_set Set.Ioc_subset_Icc_self
  rw [hfun, periodIntegral_sub hfirstInt hsecondInt]
  have hfirst : periodIntegral (fun u =>
      2 * besselLagCorrelation t m * PoissonMean.logCosineWeight K u) = 0 := by
    rw [periodIntegral_const_mul]
    unfold PoissonMean.logCosineWeight
    rw [periodIntegral_sum]
    · apply mul_eq_zero.mpr
      right
      apply Finset.sum_eq_zero
      intro j hj
      let n : ℤ := (j + 1 : ℕ)
      have hn : n ≠ 0 := by dsimp [n]; positivity
      rw [periodIntegral_const_mul]
      have hz := periodIntegral_cos_int_mul n hn
      simp only [n, Int.cast_natCast] at hz ⊢
      rw [hz]
      ring
    · intro j hj
      have hcc : IntegrableOn (fun u => Real.log ((j + 1 : ℕ) : ℝ) *
          Real.cos (((j + 1 : ℕ) : ℝ) * u)) (Set.Icc (-Real.pi) Real.pi) :=
        (by fun_prop : Continuous (fun u : ℝ => Real.log ((j + 1 : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * u))).continuousOn.integrableOn_compact
          (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
      exact hcc.mono_set Set.Ioc_subset_Icc_self
  have hsecond : periodIntegral (fun u =>
      2 * besselLagCorrelation t m *
        ∑ j ∈ Finset.range K, Real.log ((j + 1 : ℕ) : ℝ) *
          (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u))) =
      if h < K then besselLagCorrelation t m * Real.log ((h + 1 : ℕ) : ℝ) else 0 := by
    rw [periodIntegral_const_mul, periodIntegral_sum]
    · have heval (j : ℕ) : periodIntegral (fun u =>
          Real.log ((j + 1 : ℕ) : ℝ) *
            (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u))) =
          if j = h then Real.log ((h + 1 : ℕ) : ℝ) / 2 else 0 := by
        rw [periodIntegral_const_mul]
        by_cases hj : j = h
        · subst j
          simp only [if_pos rfl]
          have hs := periodIntegral_cos_int_mul_sq m hm
          simp only [m, Int.cast_natCast, pow_two] at hs ⊢
          rw [hs]
          simp only [ite_true, ite_false]
          ring
        · have hn : ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
          have hne : m ≠ ((j + 1 : ℕ) : ℤ) := by
            intro heq
            apply hj
            have heq' : m = ((j + 1 : ℕ) : ℤ) := heq
            dsimp [m] at heq'
            have heqNat : (h + 1 : ℕ) = (j + 1 : ℕ) := by exact_mod_cast heq'
            omega
          have hplus : m + ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
          have hz := periodIntegral_cos_int_mul_cos_int_mul_of_ne m ((j + 1 : ℕ) : ℤ)
            hm hn hne hplus
          simp only [m, Int.cast_natCast] at hz ⊢
          rw [hz]
          simp [hj]
      simp_rw [heval]
      rw [Finset.sum_ite_eq' (Finset.range K) h (fun _ => Real.log ((h + 1 : ℕ) : ℝ) / 2)]
      simp [Finset.mem_range, Nat.lt_succ_self]
      ring
    · intro j hj
      have hcc : IntegrableOn (fun u => Real.log ((j + 1 : ℕ) : ℝ) *
          (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))
          (Set.Icc (-Real.pi) Real.pi) :=
        (by fun_prop : Continuous (fun u : ℝ => Real.log ((j + 1 : ℕ) : ℝ) *
          (Real.cos ((m : ℝ) * u) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))).continuousOn.integrableOn_compact
          (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
      exact hcc.mono_set Set.Ioc_subset_Icc_self
  rw [hfirst, hsecond]
  simp only [hK, if_pos, if_neg, zero_sub, sub_zero, m, ite_true, ite_false] <;> ring



lemma continuous_besselT0 : Continuous besselT0 := by
  have hJ0 : Continuous (besselJ 0) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_besselJ_zero x).continuousAt
  have hJ1 : Continuous (besselJ 1) := by
    change Continuous (besselJZ (1 : ℤ))
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_besselJZ (1 : ℤ) x).continuousAt
  apply Continuous.sub
  · exact (by fun_prop : Continuous (fun a : ℝ => a ^ 2 / 2)).mul (hJ0.pow 2 |>.add (hJ1.pow 2))
  · exact ((by fun_prop : Continuous (fun a : ℝ => a / 2)).mul (hJ0.mul hJ1)).congr
      (fun a => by simp only [Pi.mul_apply]; ring)

lemma exists_besselT0_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → |besselT0 a - a / Real.pi| ≤ C := by
  obtain ⟨C, hC, h⟩ := besselT0_sub_pi_leading
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1)
    (continuous_besselT0.sub (by fun_prop : Continuous (fun a : ℝ => a / Real.pi))).continuousOn
  refine ⟨max C B + 1, by positivity, ?_⟩
  intro a ha0
  by_cases ha : 1 ≤ a
  · exact (h a ha).trans (by
      have hle : C ≤ max C B + 1 := by linarith [le_max_left C B]
      exact hle)
  · have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, le_of_not_ge ha⟩
    exact (hB a haI).trans (by
      have hle : B ≤ max C B + 1 := by linarith [le_max_right C B]
      exact hle)

lemma absSineFourierCoeff_eq_periodIntegral (h : ℕ) :
    PoissonMean.absSineFourierCoeff h =
      periodIntegral (fun u => |Real.sin (u / 2)| * Real.cos ((h : ℝ) * u)) := by
  unfold PoissonMean.absSineFourierCoeff periodIntegral
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

lemma periodIntegral_absSine_leading {t : ℝ} (ht : 0 < t) (K : ℕ) :
    periodIntegral (fun u => |PoissonMean.poissonArgument t u| * PoissonMean.logCosineWeight K u) =
      -8 * t / Real.pi * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  have harg : (fun u => |PoissonMean.poissonArgument t u|) =
      (fun u => 4 * t * |Real.sin (u / 2)|) := by
    funext u
    unfold PoissonMean.poissonArgument
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * t)]
  have hfun : (fun u => |PoissonMean.poissonArgument t u| * PoissonMean.logCosineWeight K u) =
      (fun u => 4 * t * |Real.sin (u / 2)| * PoissonMean.logCosineWeight K u) := by
    funext u
    rw [congrFun harg u] <;> ring
  rw [hfun]
  have hfactor : (fun u => 4 * t * |Real.sin (u / 2)| * PoissonMean.logCosineWeight K u) =
      (fun u => (4 * t) * (|Real.sin (u / 2)| * PoissonMean.logCosineWeight K u)) := by
    funext u
    ring
  rw [hfactor, periodIntegral_const_mul]
  unfold PoissonMean.logCosineWeight
  simp_rw [Finset.mul_sum]
  rw [periodIntegral_sum]
  · have heval (h : ℕ) : periodIntegral (fun u =>
        |Real.sin (u / 2)| * (Real.log ((h + 1 : ℕ) : ℝ) *
          Real.cos (((h + 1 : ℕ) : ℝ) * u))) =
        -2 * Real.log ((h + 1 : ℕ) : ℝ) /
          (Real.pi * (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      calc
        _ = Real.log ((h + 1 : ℕ) : ℝ) *
            periodIntegral (fun u => |Real.sin (u / 2)| * Real.cos (((h + 1 : ℕ) : ℝ) * u)) := by
          rw [← periodIntegral_const_mul]
          congr 1
          funext u
          ring
        _ = _ := by
          rw [← absSineFourierCoeff_eq_periodIntegral (h + 1),
            PoissonMean.absSineFourierCoeff_eval]
          ring
    simp_rw [heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    field_simp [Real.pi_ne_zero] <;> ring
  · intro j hj
    have hcc : IntegrableOn (fun u => |Real.sin (u / 2)| *
        (Real.log ((j + 1 : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))
        (Set.Icc (-Real.pi) Real.pi) :=
      (by fun_prop : Continuous (fun u => |Real.sin (u / 2)| *
        (Real.log ((j + 1 : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * u)))).continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
    exact hcc.mono_set Set.Ioc_subset_Icc_self


lemma periodIntegral_add_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    periodIntegral (fun u => f u + g u) = periodIntegral f + periodIntegral g := by
  apply periodIntegral_add
  · exact hf.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  · exact hg.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self

lemma periodIntegral_norm_mul_le {C : ℝ} (hC : 0 ≤ C) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi))
    (hg : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi))
    (hbound : ∀ u ∈ Set.Ioc (-Real.pi) Real.pi, ‖f u‖ ≤ C * g u) :
    |periodIntegral f| ≤ C * ((2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi, g u) := by
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) f
  have hcomp' := integral_mono_ae hf.norm (hg.const_mul C) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hbound u hu)
  have hcomp : (∫ u in Set.Ioc (-Real.pi) Real.pi, ‖f u‖) ≤
      C * ∫ u in Set.Ioc (-Real.pi) Real.pi, g u := by
    simpa only [integral_const_mul] using hcomp' 
  have hmain : (2 * Real.pi)⁻¹ * (∫ u in Set.Ioc (-Real.pi) Real.pi, ‖f u‖) ≤
      (2 * Real.pi)⁻¹ * (C * ∫ u in Set.Ioc (-Real.pi) Real.pi, g u) :=
    mul_le_mul_of_nonneg_left hcomp (by positivity)
  unfold periodIntegral
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ u in Set.Ioc (-Real.pi) Real.pi, f u‖ ≤
        (2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi, ‖f u‖ :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (C * ∫ u in Set.Ioc (-Real.pi) Real.pi, g u) := hmain
    _ = C * ((2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi, g u) := by ring


lemma periodIntegral_t0Leading {t : ℝ} (ht : 0 < t) (K : ℕ) :
    periodIntegral (fun u => besselT0 |PoissonMean.poissonArgument t u| *
      PoissonMean.logCosineWeight K u) =
      -8 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) +
      periodIntegral (fun u => (besselT0 |PoissonMean.poissonArgument t u| -
        |PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) := by
  have hdecomp : (fun u => besselT0 |PoissonMean.poissonArgument t u| *
      PoissonMean.logCosineWeight K u) = (fun u =>
        (|PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u +
        (besselT0 |PoissonMean.poissonArgument t u| -
          |PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) := by
    funext u
    ring
  rw [hdecomp]
  have hargcont : Continuous (fun u => |PoissonMean.poissonArgument t u|) := by
    unfold PoissonMean.poissonArgument
    fun_prop
  have h1 : Continuous (fun u =>
      (|PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) := by
    exact (hargcont.div_const Real.pi).mul (PoissonMean.continuous_logCosineWeight K)
  have h2 : Continuous (fun u =>
      (besselT0 |PoissonMean.poissonArgument t u| -
        |PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) := by
    exact ((continuous_besselT0.comp hargcont).sub (hargcont.div_const Real.pi)).mul
      (PoissonMean.continuous_logCosineWeight K)
  rw [periodIntegral_add_continuous h1 h2]
  have hlead : periodIntegral (fun u =>
      (|PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) =
      (1 / Real.pi) * periodIntegral (fun u =>
        |PoissonMean.poissonArgument t u| * PoissonMean.logCosineWeight K u) := by
    calc
      _ = periodIntegral (fun u => (1 / Real.pi) *
          (|PoissonMean.poissonArgument t u| * PoissonMean.logCosineWeight K u)) := by
        congr 1
        funext u
        ring
      _ = _ := periodIntegral_const_mul _ _
  rw [hlead, periodIntegral_absSine_leading ht K]
  ring_nf


/-- The finite hook-correlation sum at cutoff `K`. -/
noncomputable def besselLagCorrelationSum (t : ℝ) (K : ℕ) : ℝ :=
  ∑ h ∈ Finset.range K, besselLagCorrelation t ((h + 1 : ℕ) : ℤ) *
    Real.log ((h + 1 : ℕ) : ℝ)

lemma periodIntegral_tsum_of_summable_integral_norm {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℝ)
    (hInt : ∀ i, IntegrableOn (F i) (Set.Ioc (-Real.pi) Real.pi))
    (hSum : Summable (fun i => ∫ u in Set.Ioc (-Real.pi) Real.pi, ‖F i u‖)) :
    periodIntegral (fun u => ∑' i, F i u) = ∑' i, periodIntegral (F i) := by
  unfold periodIntegral
  rw [← integral_tsum_of_summable_integral_norm hInt hSum, ← tsum_mul_left]

/-- Exact summability input for the termwise weighted integration. -/
structure BesselCorrelationSummabilityInput (t : ℝ) (K : ℕ) : Prop where
  norm_sum : Summable (fun h : ℕ =>
    ∫ u in Set.Ioc (-Real.pi) Real.pi, ‖lagWeightedTerm t K h u‖)

lemma periodIntegral_lagWeightedSum (t : ℝ) (K : ℕ)
    (input : BesselCorrelationFourierInput t) (hsum : BesselCorrelationSummabilityInput t K) :
    periodIntegral (fun u => (2 * (∑' h : ℕ,
      (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * besselLagCorrelation t ((h + 1 : ℕ) : ℤ))) *
      PoissonMean.logCosineWeight K u) = -besselLagCorrelationSum t K := by
  have hfun : (fun u => (2 * (∑' h : ℕ,
      (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * besselLagCorrelation t ((h + 1 : ℕ) : ℤ))) *
      PoissonMean.logCosineWeight K u) = (fun u => ∑' h : ℕ, lagWeightedTerm t K h u) := by
    funext u
    calc
      (2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
          besselLagCorrelation t ((h + 1 : ℕ) : ℤ))) * PoissonMean.logCosineWeight K u =
          2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
            besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * PoissonMean.logCosineWeight K u) := by
        rw [tsum_mul_right]
        ring
      _ = ∑' h : ℕ, 2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
          besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * PoissonMean.logCosineWeight K u := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro h
        ring
      _ = ∑' h : ℕ, lagWeightedTerm t K h u := by
        apply tsum_congr
        intro h
        unfold lagWeightedTerm
        ring
  rw [hfun, periodIntegral_tsum_of_summable_integral_norm]
  · simp_rw [periodIntegral_lagWeightedTerm]
    rw [tsum_eq_sum (s := Finset.range K) (fun h hh => by
      have hK : K ≤ h := by simpa [Finset.mem_range] using hh
      simp [hK])]
    unfold besselLagCorrelationSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    have hK : h < K := by simpa only [Finset.mem_range] using hh
    simp only [hK, if_pos, neg_mul]
  · intro h
    have hcc : IntegrableOn (lagWeightedTerm t K h) (Set.Icc (-Real.pi) Real.pi) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      unfold lagWeightedTerm
      apply Continuous.continuousOn
      exact (by fun_prop : Continuous (fun u =>
        2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * besselLagCorrelation t ((h + 1 : ℕ) : ℤ))).mul
        (PoissonMean.continuous_logCosineWeight K)
    exact hcc.mono_set Set.Ioc_subset_Icc_self
  · exact hsum.norm_sum

lemma besselLagCorrelationSum_eq (t : ℝ) (K : ℕ)
    (input : BesselCorrelationFourierInput t) (hsum : BesselCorrelationSummabilityInput t K) (ht : 0 < t) :
    2 * besselLagCorrelationSum t K =
      16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) -
      2 * periodIntegral (fun u => (besselT0 |PoissonMean.poissonArgument t u| -
        |PoissonMean.poissonArgument t u| / Real.pi) * PoissonMean.logCosineWeight K u) := by
  have ht : 0 < t := by positivity
  have hleft := periodIntegral_lagWeightedSum t K input hsum
  have hright := periodIntegral_t0Leading ht K
  have hid : periodIntegral (fun u =>
      (2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
        besselLagCorrelation t ((h + 1 : ℕ) : ℤ))) * PoissonMean.logCosineWeight K u) =
      periodIntegral (fun u => besselT0 |PoissonMean.poissonArgument t u| *
        PoissonMean.logCosineWeight K u) := by
    apply congrArg periodIntegral
    funext u
    exact congrArg (fun x => x * PoissonMean.logCosineWeight K u) (input.fourier u)
  rw [hleft, hright] at hid
  field_simp [Real.pi_ne_zero] at hid ⊢
  linarith

lemma abs_besselLagCorrelationSum_sub_leading_le (t : ℝ) (K : ℕ)
    (input : BesselCorrelationFourierInput t) (hsum : BesselCorrelationSummabilityInput t K) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ |2 * besselLagCorrelationSum t K -
      16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)| ≤
      C * (1 + PoissonMean.logCeil K) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselT0_error_bound
  rw [besselLagCorrelationSum_eq t K input hsum ht]
  have hbound : |periodIntegral (fun u =>
      (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
        PoissonMean.logCosineWeight K u)| ≤
      C * PoissonMean.dirichletLogConst / Real.pi * (1 + PoissonMean.logCeil K) ^ 2 := by
    have hInt : IntegrableOn (fun u =>
        (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
          PoissonMean.logCosineWeight K u) (Set.Ioc (-Real.pi) Real.pi) := by
      have hcc : IntegrableOn (fun u =>
          (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
            PoissonMean.logCosineWeight K u) (Set.Icc (-Real.pi) Real.pi) := by
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        apply Continuous.continuousOn
        apply Continuous.mul
        · exact (continuous_besselT0.comp (by unfold PoissonMean.poissonArgument; fun_prop)).sub
            (by unfold PoissonMean.poissonArgument; fun_prop)
        · exact PoissonMean.continuous_logCosineWeight K
      exact hcc.mono_set Set.Ioc_subset_Icc_self
    have hW : IntegrableOn (fun u => |PoissonMean.logCosineWeight K u|)
        (Set.Ioc (-Real.pi) Real.pi) := by
      have hcc : IntegrableOn (fun u => |PoissonMean.logCosineWeight K u|) (Set.Icc (-Real.pi) Real.pi) :=
        (PoissonMean.continuous_logCosineWeight K).abs.continuousOn.integrableOn_compact isCompact_Icc
      exact hcc.mono_set Set.Ioc_subset_Icc_self
    have hmain := periodIntegral_norm_mul_le hCpos.le hInt hW (fun u hu => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC |PoissonMean.poissonArgument t u| (abs_nonneg _))
        (abs_nonneg _))
    apply hmain.trans
    have hL := PoissonMean.integral_abs_logCosineWeight_le K
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hL
    calc
      C * ((2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (-Real.pi) Real.pi, |PoissonMean.logCosineWeight K u|) =
          (C / (2 * Real.pi)) * ∫ u in Set.Ioc (-Real.pi) Real.pi, |PoissonMean.logCosineWeight K u| := by ring
      _ ≤ (C / (2 * Real.pi)) * (2 * PoissonMean.dirichletLogConst *
          (1 + PoissonMean.logCeil K) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hL
      _ = C * PoissonMean.dirichletLogConst / Real.pi * (1 + PoissonMean.logCeil K) ^ 2 := by
        field_simp [Real.pi_ne_zero] <;> ring
  have habs : |(16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
      Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) -
      2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
          PoissonMean.logCosineWeight K u) -
      16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1))| =
      2 * |periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
          PoissonMean.logCosineWeight K u)| := by
    rw [show (16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
      Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1) -
      2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
          PoissonMean.logCosineWeight K u) -
      16 * t / Real.pi ^ 2 * ∑ h ∈ Finset.range K,
        Real.log ((h + 1 : ℕ) : ℝ) / (4 * ((h + 1 : ℕ) : ℝ) ^ 2 - 1)) =
      -2 * periodIntegral (fun u =>
        (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
          PoissonMean.logCosineWeight K u) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [habs]
  have hD : 0 < PoissonMean.dirichletLogConst := PoissonMean.dirichletLogConst_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨2 * C * PoissonMean.dirichletLogConst / Real.pi,
    div_pos (mul_pos (mul_pos (by norm_num) hCpos) hD) hpi, ?_⟩
  calc
    2 * |periodIntegral (fun u =>
      (besselT0 |PoissonMean.poissonArgument t u| - |PoissonMean.poissonArgument t u| / Real.pi) *
        PoissonMean.logCosineWeight K u)| ≤
        2 * (C * PoissonMean.dirichletLogConst / Real.pi *
          (1 + PoissonMean.logCeil K) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
    _ = 2 * C * PoissonMean.dirichletLogConst / Real.pi *
        (1 + PoissonMean.logCeil K) ^ 2 := by ring

end LargestTypicalDegrees
