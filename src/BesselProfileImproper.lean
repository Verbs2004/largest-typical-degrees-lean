/-
Improper-integral completion of the Poissonized profile comparison.

The accepted finite truncations have a uniform bound.  Monotonicity of the
nonnegative profile integrand turns that bound into integrability on `(0,∞)`;
the general improper-integral API then identifies the limit of the truncated
integrals.  No probabilistic profile identity is assumed in this file.
-/
import BesselProfileIntegral

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees.PoissonMean

/-- The natural cutoff sequence used for the improper profile integral. -/
noncomputable def profileCutoff (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

lemma one_le_profileCutoff (n : ℕ) : 1 ≤ profileCutoff n := by
  unfold profileCutoff
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

lemma profileCutoff_pos (n : ℕ) : 0 < profileCutoff n :=
  zero_lt_one.trans_le (one_le_profileCutoff n)

lemma tendsto_profileCutoff : Tendsto profileCutoff atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop
  exact h

/-- Every finite initial segment of the nonnegative profile integrand is
integrable, including its singularity in the formula at zero. -/
lemma intervalIntegrable_profileIntegrand_zero_cutoff {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntervalIntegrable (profileIntegrand t) volume 0 (profileCutoff n) := by
  have h01 : IntervalIntegrable (profileIntegrand t) volume 0 1 :=
    intervalIntegrable_profileIntegrand_zero_one le_rfl zero_le_one le_rfl ht
  have htail : IntervalIntegrable (profileIntegrand t) volume 1 (profileCutoff n) :=
    intervalIntegrable_profileIntegrand_tail_aux le_rfl (one_le_profileCutoff n)
  exact h01.trans htail

/-- **Improper integrability of the actual profile-comparison integrand.**
The uniform finite bound `152/3` is precisely the hypothesis of the monotone
improper-integrability theorem, so no additional domination hypothesis is
needed. -/
theorem integrableOn_profileIntegrand_Ioi {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (profileIntegrand t) (Set.Ioi 0) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (l := (atTop : Filter ℕ)) (b := profileCutoff) (152 / 3 : ℝ) 0
  · intro n
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (profileCutoff_pos n).le]
    exact intervalIntegrable_profileIntegrand_zero_cutoff ht0 n
  · exact tendsto_profileCutoff
  · filter_upwards [] with n
    have hnorm : (fun u => ‖profileIntegrand t u‖) = profileIntegrand t := by
      funext u
      exact Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))
    rw [hnorm]
    exact integral_profileIntegrand_le ht (one_le_profileCutoff n)

/-- The finite profile integrals converge to the genuine Bochner integral on
`(0,∞)`. -/
theorem tendsto_integral_profileIntegrand_cutoff {t : ℝ} (ht : 1 ≤ t) :
    Tendsto (fun n => ∫ u in 0..profileCutoff n, profileIntegrand t u) atTop
      (𝓝 (∫ u in Set.Ioi 0, profileIntegrand t u)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_profileIntegrand_Ioi ht)
    tendsto_profileCutoff

/-- **Uniform improper profile-integral estimate.**  This removes the finite
truncation from `integral_profileIntegrand_le`, with the same explicit
constant. -/
theorem integral_profileIntegrand_Ioi_le {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in Set.Ioi 0, profileIntegrand t u) ≤ 152 / 3 := by
  apply le_of_tendsto' (tendsto_integral_profileIntegrand_cutoff ht)
  intro n
  exact integral_profileIntegrand_le ht (one_le_profileCutoff n)

/-- Nonnegativity of the improper integral, recorded for downstream absolute
value estimates. -/
theorem integral_profileIntegrand_Ioi_nonneg {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ ∫ u in Set.Ioi 0, profileIntegrand t u := by
  apply integral_nonneg
  intro u
  exact div_nonneg (norm_nonneg _) (sq_nonneg _)

/-- Two-sided form convenient for the cumulative mean-profile estimate. -/
theorem abs_integral_profileIntegrand_Ioi_le {t : ℝ} (ht : 1 ≤ t) :
    |∫ u in Set.Ioi 0, profileIntegrand t u| ≤ 152 / 3 := by
  rw [abs_of_nonneg (integral_profileIntegrand_Ioi_nonneg ht)]
  exact integral_profileIntegrand_Ioi_le ht

end LargestTypicalDegrees.PoissonMean
