/-
A fully explicit polynomial-times-exponential-log-cube bound.

No asymptotic library statement is needed: a finite threshold handles the
small parameters, and beyond the threshold the cube of the logarithm
majorizes any fixed linear logarithmic exponent.
-/
import GoodEventCutoffBounds

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.Concentration

lemma exists_mul_pow_mul_exp_neg_log_cube_le_inv_ten
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 27 ≤ t →
      A * t ^ p * Real.exp (-c * (Real.log t) ^ 3) ≤ D / t ^ 10 := by
  let Y : ℝ := max 1 (((p : ℝ) + 11) / c)
  let T : ℝ := Real.exp Y
  let D : ℝ := A * T ^ (p + 10)
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hYc : ((p : ℝ) + 11) / c ≤ Y := le_max_right _ _
  have hT1 : 1 ≤ T := by
    dsimp [T]
    exact Real.one_le_exp (by linarith)
  have hTpos : 0 < T := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have htpow10 : 0 < t ^ 10 := by positivity
  by_cases hT : T ≤ t
  · have hlogT : Y ≤ Real.log t := by
      have h := Real.log_le_log hTpos hT
      simpa only [T, Real.log_exp] using h
    have hy0 : 0 < Real.log t := by linarith
    have hy1 : 1 ≤ Real.log t := by linarith
    have hcy : (p : ℝ) + 11 ≤ c * Real.log t := by
      have hmul := mul_le_mul_of_nonneg_left hYc hc.le
      have hcancel : c * (((p : ℝ) + 11) / c) = (p : ℝ) + 11 := by
        field_simp [hc.ne']
      have hmono := mul_le_mul_of_nonneg_left hlogT hc.le
      rw [hcancel] at hmul
      exact hmul.trans hmono
    have hcy2 : (p : ℝ) + 11 ≤ c * (Real.log t) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcy hy0.le
      nlinarith
    have hcube : ((p : ℝ) + 11) * Real.log t ≤ c * (Real.log t) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hcy2 hy0.le
      nlinarith
    have hexp : Real.exp (-c * (Real.log t) ^ 3) ≤ 1 / t ^ (p + 11) := by
      have he : Real.exp (-c * (Real.log t) ^ 3) ≤
          Real.exp (-((p + 11 : ℕ) : ℝ) * Real.log t) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      apply he.trans_eq
      rw [show -((p + 11 : ℕ) : ℝ) * Real.log t =
        -((((p + 11 : ℕ) : ℝ) * Real.log t)) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht0]
      simp [one_div]
    have hmain : A * t ^ p * Real.exp (-c * (Real.log t) ^ 3) ≤ A / t ^ 11 := by
      calc
        A * t ^ p * Real.exp (-c * (Real.log t) ^ 3) ≤
            A * t ^ p * (1 / t ^ (p + 11)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = A / t ^ 11 := by
          field_simp
          ring
    apply hmain.trans
    have h11 : t ^ 10 ≤ t ^ 11 := pow_le_pow_right₀ ht1 (by omega)
    have hD1 : A ≤ D := by
      dsimp [D]
      have hTpow : 1 ≤ T ^ (p + 10) := one_le_pow₀ hT1
      simpa using mul_le_mul_of_nonneg_left hTpow hA
    have hpos11 : 0 < t ^ 11 := by positivity
    apply (div_le_div_iff₀ hpos11 htpow10).2
    have hmulA := mul_le_mul_of_nonneg_left h11 hA
    have hmulD := mul_le_mul_of_nonneg_right hD1 (by positivity : 0 ≤ t ^ 11)
    exact hmulA.trans hmulD
  · have htT : t < T := lt_of_not_ge hT
    have hsmall : A * t ^ p * Real.exp (-c * (Real.log t) ^ 3) ≤ A * t ^ p := by
      have he : Real.exp (-c * (Real.log t) ^ 3) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
        have hnonneg : 0 ≤ c * (Real.log t) ^ 3 :=
          mul_nonneg hc.le (pow_nonneg hlog 3)
        linarith
      have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A * t ^ p)
      simpa using hmul
    apply hsmall.trans
    apply (le_div_iff₀ htpow10).2
    have hpow : t ^ (p + 10) ≤ T ^ (p + 10) :=
      pow_le_pow_left₀ (by positivity) htT.le (p + 10)
    have hmul := mul_le_mul_of_nonneg_left hpow hA
    dsimp [D]
    convert hmul using 1 <;> ring

end LargestTypicalDegrees.Concentration
