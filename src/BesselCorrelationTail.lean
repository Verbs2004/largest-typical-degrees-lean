/-
Second-moment and logarithmic-tail bounds for the Bessel lag correlations.
The only analytic input is the same exact Fourier identity used in the finite
Fourier calculation; no additional lag-tail hypothesis is introduced.
-/
import EntropyScalarTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set Asymptotics

namespace LargestTypicalDegrees

lemma besselLagCorrelation_nonneg (t : ℝ) (h : ℤ) : 0 ≤ besselLagCorrelation t h := by
  unfold besselLagCorrelation
  exact tsum_nonneg (fun i => sq_nonneg _)

lemma norm_besselJ_zero_le_one (x : ℝ) : ‖besselJ 0 x‖ ≤ 1 := by
  have h := norm_besselJZ_le_one (Int.ofNat 0) x
  rwa [besselJZ_ofNat] at h

lemma norm_besselJ_one_le_one (x : ℝ) : ‖besselJ 1 x‖ ≤ 1 := by
  have h := norm_besselJZ_le_one (Int.ofNat 1) x
  rwa [besselJZ_ofNat] at h

lemma norm_besselJ_one_le_two_abs {a : ℝ} (ha : |a| ≤ 1) : ‖besselJ 1 a‖ ≤ 2 * |a| := by
  have h := norm_besselJ_le_exp_div_add_one 1 a
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hexpArg : (|a| / 2) ^ 2 / (2 : ℝ) ≤ 1 := by
    nlinarith [sq_nonneg |a|]
  have hexp : Real.exp ((|a| / 2) ^ 2 / (2 : ℝ)) ≤ 3 := by
    calc
      Real.exp ((|a| / 2) ^ 2 / (2 : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexpArg
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [Real.norm_eq_abs] at h ⊢
  norm_num [Real.norm_eq_abs] at h
  calc
    |besselJ 1 a| ≤ |a| / 2 * Real.exp ((|a| / 2) ^ 2 / (2 : ℝ)) := h
    _ ≤ |a| / 2 * 3 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 2 * |a| := by linarith

/-- A crude quadratic bound for `T₀` on the unit interval. -/
lemma abs_besselT0_le_two_sq {a : ℝ} (ha : |a| ≤ 1) : |besselT0 a| ≤ 2 * a ^ 2 := by
  have hJ0 := norm_besselJ_zero_le_one a
  have hJ1 := norm_besselJ_one_le_one a
  have hJ1lin := norm_besselJ_one_le_two_abs ha
  have hJ0sq : besselJ 0 a ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hJ0
    rwa [Real.norm_eq_abs, sq_abs, one_pow] at h
  have hJ1sq : besselJ 1 a ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hJ1
    rwa [Real.norm_eq_abs, sq_abs, one_pow] at h
  rw [Real.norm_eq_abs] at hJ0 hJ1lin
  have hfirst : |a ^ 2 / 2 * (besselJ 0 a ^ 2 + besselJ 1 a ^ 2)| ≤ a ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg a]
  have hcross : |a / 2 * besselJ 0 a * besselJ 1 a| ≤ a ^ 2 := by
    rw [abs_mul, abs_mul, abs_div]
    norm_num
    calc
      |a| / 2 * |besselJ 0 a| * |besselJ 1 a| ≤
          |a| / 2 * 1 * (2 * |a|) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hJ0 (by positivity)
        · exact hJ1lin
        · exact abs_nonneg _
        · positivity
      _ = a ^ 2 := by rw [← sq_abs]; ring
  calc
    |besselT0 a| = |a ^ 2 / 2 * (besselJ 0 a ^ 2 + besselJ 1 a ^ 2) -
        a / 2 * besselJ 0 a * besselJ 1 a| := rfl
    _ ≤ |a ^ 2 / 2 * (besselJ 0 a ^ 2 + besselJ 1 a ^ 2)| +
        |a / 2 * besselJ 0 a * besselJ 1 a| := abs_sub _ _
    _ ≤ a ^ 2 + a ^ 2 := add_le_add hfirst hcross
    _ = 2 * a ^ 2 := by ring

lemma summable_besselLagCorrelation (t : ℝ) (input : BesselCorrelationFourierInput t) :
    Summable (fun h : ℕ => besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
  rw [← summable_nat_add_iff 2]
  apply Summable.of_nonneg_of_le (fun h => besselLagCorrelation_nonneg t _)
    (f := fun h : ℕ => besselLagCorrelation t ((h + 2 + 1 : ℕ) : ℤ) *
      Real.log ((h + 2 + 1 : ℕ) : ℝ))
    (g := fun h : ℕ => besselLagCorrelation t ((h + 2 + 1 : ℕ) : ℤ))
  · intro h
    have hn : (3 : ℝ) ≤ ((h + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ h + 2 + 1 by omega)
    have he : Real.exp 1 ≤ ((h + 2 + 1 : ℕ) : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hlog : 1 ≤ Real.log ((h + 2 + 1 : ℕ) : ℝ) := by
      have hl := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hl
    have hc := besselLagCorrelation_nonneg t ((h + 2 + 1 : ℕ) : ℤ)
    nlinarith
  · exact (summable_nat_add_iff 2).2 input.summable_log

lemma summable_cosine_lagCorrelation (t u : ℝ) (input : BesselCorrelationFourierInput t) :
    Summable (fun h : ℕ => (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
  apply Summable.of_nonneg_of_le
    (f := fun h : ℕ => 2 * besselLagCorrelation t ((h + 1 : ℕ) : ℤ))
    (g := fun h : ℕ => (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ))
  · intro h
    exact mul_nonneg (by linarith [Real.cos_le_one (((h + 1 : ℕ) : ℝ) * u)])
      (besselLagCorrelation_nonneg t _)
  · intro h
    have hc := besselLagCorrelation_nonneg t ((h + 1 : ℕ) : ℤ)
    have hcos : 1 - Real.cos (((h + 1 : ℕ) : ℝ) * u) ≤ 2 := by
      linarith [Real.neg_one_le_cos (((h + 1 : ℕ) : ℝ) * u)]
    exact mul_le_mul_of_nonneg_right hcos hc
  · exact (summable_besselLagCorrelation t input).mul_left 2

/-- Uniform second-moment partial-sum bound obtained by testing the Fourier
identity at a sufficiently small positive frequency. -/
lemma sum_range_sq_mul_besselLagCorrelation_le {t : ℝ} (ht : 0 < t)
    (input : BesselCorrelationFourierInput t) (N : ℕ) :
    (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) ≤ 2 * Real.pi ^ 2 * t ^ 2 := by
  let Q : ℕ := N + ⌈2 * t⌉₊ + 1
  let u : ℝ := (Q : ℝ)⁻¹
  let C : ℕ → ℝ := fun h => besselLagCorrelation t ((h + 1 : ℕ) : ℤ)
  let F : ℕ → ℝ := fun h => (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) * C h
  have hQ : 0 < (Q : ℝ) := by dsimp [Q]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have htQ : 2 * t ≤ (Q : ℝ) := by
    have hc := Nat.le_ceil (2 * t)
    dsimp [Q]
    push_cast
    linarith
  have htua : 2 * t * u ≤ 1 := by
    rw [show 2 * t * u = (2 * t) / (Q : ℝ) by dsimp [u]; ring]
    exact (div_le_one hQ).2 htQ
  have harg : |PoissonMean.poissonArgument t u| ≤ 2 * t * u := by
    unfold PoissonMean.poissonArgument
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * t)]
    calc
      4 * t * |Real.sin (u / 2)| ≤ 4 * t * |u / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = 2 * t * u := by rw [abs_of_pos (by positivity : 0 < u / 2)]; ring
  have ha : |(|PoissonMean.poissonArgument t u|)| ≤ 1 := by
    rw [abs_abs]
    exact harg.trans htua
  have hpoint : ∀ h ∈ Finset.range N,
      (4 / Real.pi ^ 2) * u ^ 2 * (((h + 1 : ℕ) : ℝ) ^ 2 * C h) ≤ 2 * F h := by
    intro h hh
    have hn : ((h + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      have hnN : h + 1 ≤ N := Finset.mem_range.mp hh
      have hnQ : h + 1 ≤ Q := by dsimp [Q]; omega
      exact_mod_cast hnQ
    have hx0 : 0 ≤ ((h + 1 : ℕ) : ℝ) * u := by positivity
    have hx1 : ((h + 1 : ℕ) : ℝ) * u ≤ 1 := by
      rw [show ((h + 1 : ℕ) : ℝ) * u = ((h + 1 : ℕ) : ℝ) / (Q : ℝ) by dsimp [u]; ring]
      exact (div_le_one hQ).2 hn
    have hxpi : |((h + 1 : ℕ) : ℝ) * u| ≤ Real.pi := by
      rw [abs_of_nonneg hx0]
      linarith [Real.pi_gt_three]
    have hcos := Real.cos_le_one_sub_mul_cos_sq hxpi
    have hc : 0 ≤ C h := besselLagCorrelation_nonneg t _
    have hm := mul_le_mul_of_nonneg_right (show 2 / Real.pi ^ 2 *
        (((h + 1 : ℕ) : ℝ) * u) ^ 2 ≤ 1 - Real.cos (((h + 1 : ℕ) : ℝ) * u) by linarith) hc
    have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [F]
    calc
      (4 / Real.pi ^ 2) * u ^ 2 * (((h + 1 : ℕ) : ℝ) ^ 2 * C h) =
          2 * (2 / Real.pi ^ 2 * (((h + 1 : ℕ) : ℝ) * u) ^ 2 * C h) := by
        field_simp [Real.pi_ne_zero]
        ring
      _ ≤ _ := hm2
  have hF : Summable F := summable_cosine_lagCorrelation t u input
  have hmain : (4 / Real.pi ^ 2) * u ^ 2 *
      (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h) ≤ 8 * t ^ 2 * u ^ 2 := by
    calc
      (4 / Real.pi ^ 2) * u ^ 2 * (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h) =
          ∑ h ∈ Finset.range N, (4 / Real.pi ^ 2) * u ^ 2 *
            (((h + 1 : ℕ) : ℝ) ^ 2 * C h) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ h ∈ Finset.range N, 2 * F h := Finset.sum_le_sum hpoint
      _ = 2 * ∑ h ∈ Finset.range N, F h := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑' h, F h := mul_le_mul_of_nonneg_left
        (hF.sum_le_tsum (Finset.range N) (fun h _ => by
          dsimp [F]
          exact mul_nonneg (by linarith [Real.cos_le_one (((h + 1 : ℕ) : ℝ) * u)])
            (besselLagCorrelation_nonneg t _))) (by norm_num)
      _ = besselT0 (|PoissonMean.poissonArgument t u|) := input.fourier u
      _ ≤ |besselT0 (|PoissonMean.poissonArgument t u|)| := le_abs_self _
      _ ≤ 2 * (|PoissonMean.poissonArgument t u|) ^ 2 := abs_besselT0_le_two_sq ha
      _ ≤ 2 * (2 * t * u) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 harg
      _ = 8 * t ^ 2 * u ^ 2 := by ring
  have hmain' : u ^ 2 * ((4 / Real.pi ^ 2) *
      (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h)) ≤ u ^ 2 * (8 * t ^ 2) := by
    convert hmain using 1 <;> ring
  have hc : (4 / Real.pi ^ 2) * (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h) ≤
      8 * t ^ 2 := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hu)).mp hmain'
  have hf := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Real.pi ^ 2 / 4)
  change (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h) ≤ 2 * Real.pi ^ 2 * t ^ 2
  calc
    (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h) =
        (Real.pi ^ 2 / 4) * ((4 / Real.pi ^ 2) *
          (∑ h ∈ Finset.range N, ((h + 1 : ℕ) : ℝ) ^ 2 * C h)) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi ^ 2 / 4) * (8 * t ^ 2) := hf
    _ = 2 * Real.pi ^ 2 * t ^ 2 := by ring

lemma summable_sq_mul_besselLagCorrelation {t : ℝ} (ht : 0 < t)
    (input : BesselCorrelationFourierInput t) :
    Summable (fun h : ℕ => ((h + 1 : ℕ) : ℝ) ^ 2 *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
  apply summable_of_sum_range_le (c := 2 * Real.pi ^ 2 * t ^ 2)
  · intro h
    exact mul_nonneg (sq_nonneg _) (besselLagCorrelation_nonneg t _)
  · exact sum_range_sq_mul_besselLagCorrelation_le ht input

lemma tsum_sq_mul_besselLagCorrelation_le {t : ℝ} (ht : 0 < t)
    (input : BesselCorrelationFourierInput t) :
    (∑' h : ℕ, ((h + 1 : ℕ) : ℝ) ^ 2 * besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) ≤
      2 * Real.pi ^ 2 * t ^ 2 :=
  (summable_sq_mul_besselLagCorrelation ht input).tsum_le_of_sum_range_le
    (sum_range_sq_mul_besselLagCorrelation_le ht input)

end LargestTypicalDegrees
