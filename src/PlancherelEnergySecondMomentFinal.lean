/-
The actual Poissonized Plancherel Maya energy has second moment
`O(t^4 * log(t)^2)`.  This is the model-specific input needed by Cauchy--Schwarz
mean transfer; it does not use the BOO theorem.
-/
import PlancherelEnergyMomentBound

noncomputable section

set_option maxHeartbeats 400000

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instAllYoungDiagramsMeasurableSpaceFinal :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instAllYoungDiagramsDiscreteMeasurableSpaceFinal :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

lemma integrable_paperEnergySecondMomentMajorant (t : ℝ≥0) :
    Integrable (paperEnergySecondMomentMajorant (t : ℝ))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure := by
  have h2 := integrable_rank_sq_poissonizedPlancherel (t ^ 2)
  have h4 := integrable_rank_pow_four_poissonizedPlancherel (t ^ 2)
  exact (((integrable_const ((t : ℝ) ^ 4)).add
    (h2.const_mul (4 * (|Real.log (t : ℝ)| +
      Real.log (2 * ((t : ℝ) ^ 2 + 1))) ^ 2))).add
    (h4.const_mul (4 / ((t : ℝ) ^ 2 + 1) ^ 2))).const_mul 3

lemma integral_rankPolynomial (r : ℝ≥0) (c a b d : ℝ) :
    (∫ Λ, c * (a + b * (Λ.1 : ℝ) ^ 2 + d * (Λ.1 : ℝ) ^ 4)
      ∂(poissonizedPlancherelPMF r).toMeasure) =
      c * (a + b * ((r : ℝ) ^ 2 + (r : ℝ)) +
        d * ((r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ))) := by
  have h2 := integrable_rank_sq_poissonizedPlancherel r
  have h4 := integrable_rank_pow_four_poissonizedPlancherel r
  have hadd : (∫ Λ : AllYoungDiagrams,
      (a + b * (Λ.1 : ℝ) ^ 2) + d * (Λ.1 : ℝ) ^ 4
      ∂(poissonizedPlancherelPMF r).toMeasure) =
      (∫ Λ : AllYoungDiagrams, a + b * (Λ.1 : ℝ) ^ 2
        ∂(poissonizedPlancherelPMF r).toMeasure) +
      (∫ Λ : AllYoungDiagrams, d * (Λ.1 : ℝ) ^ 4
        ∂(poissonizedPlancherelPMF r).toMeasure) :=
    integral_add ((integrable_const a).add (h2.const_mul b)) (h4.const_mul d)
  have hadd0 : (∫ Λ : AllYoungDiagrams, a + b * (Λ.1 : ℝ) ^ 2
      ∂(poissonizedPlancherelPMF r).toMeasure) =
      (∫ _Λ : AllYoungDiagrams, a ∂(poissonizedPlancherelPMF r).toMeasure) +
      (∫ Λ : AllYoungDiagrams, b * (Λ.1 : ℝ) ^ 2
        ∂(poissonizedPlancherelPMF r).toMeasure) :=
    integral_add (integrable_const a) (h2.const_mul b)
  calc
    (∫ Λ, c * (a + b * (Λ.1 : ℝ) ^ 2 + d * (Λ.1 : ℝ) ^ 4)
        ∂(poissonizedPlancherelPMF r).toMeasure) =
        c * (∫ Λ, a + b * (Λ.1 : ℝ) ^ 2 + d * (Λ.1 : ℝ) ^ 4
          ∂(poissonizedPlancherelPMF r).toMeasure) := integral_const_mul c _
    _ = c * ((∫ Λ : AllYoungDiagrams, a + b * (Λ.1 : ℝ) ^ 2
          ∂(poissonizedPlancherelPMF r).toMeasure) +
        (∫ Λ : AllYoungDiagrams, d * (Λ.1 : ℝ) ^ 4
          ∂(poissonizedPlancherelPMF r).toMeasure)) := congrArg (c * ·) hadd
    _ = c * (((∫ _Λ : AllYoungDiagrams, a
          ∂(poissonizedPlancherelPMF r).toMeasure) +
        (∫ Λ : AllYoungDiagrams, b * (Λ.1 : ℝ) ^ 2
          ∂(poissonizedPlancherelPMF r).toMeasure)) +
        (∫ Λ : AllYoungDiagrams, d * (Λ.1 : ℝ) ^ 4
          ∂(poissonizedPlancherelPMF r).toMeasure)) := by rw [hadd0]
    _ = c * (a + b * ((r : ℝ) ^ 2 + (r : ℝ)) +
        d * ((r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ))) := by
      rw [integral_const_mul, integral_const_mul,
        integral_rank_sq_poissonizedPlancherel,
        integral_rank_pow_four_poissonizedPlancherel]
      simp

/-- Exact evaluation of the polynomial majorant. -/
theorem integral_paperEnergySecondMomentMajorant (t : ℝ≥0) :
    (∫ Λ, paperEnergySecondMomentMajorant (t : ℝ) Λ
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
    3 * ((t : ℝ) ^ 4 +
      4 * (|Real.log (t : ℝ)| + Real.log (2 * ((t : ℝ) ^ 2 + 1))) ^ 2 *
        ((t : ℝ) ^ 4 + (t : ℝ) ^ 2) +
      (4 / ((t : ℝ) ^ 2 + 1) ^ 2) *
        ((t : ℝ) ^ 8 + 6 * (t : ℝ) ^ 6 + 7 * (t : ℝ) ^ 4 + (t : ℝ) ^ 2)) := by
  have h := integral_rankPolynomial (t ^ 2) 3 ((t : ℝ) ^ 4)
    (4 * (|Real.log (t : ℝ)| + Real.log (2 * ((t : ℝ) ^ 2 + 1))) ^ 2)
    (4 / ((t : ℝ) ^ 2 + 1) ^ 2)
  unfold paperEnergySecondMomentMajorant
  convert h using 1
  push_cast
  ring

lemma integrable_rankedPaperMayaEnergy_sq (t : ℝ≥0) :
    Integrable (fun Λ => (rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2)
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure := by
  apply (integrable_paperEnergySecondMomentMajorant t).mono'
    AEStronglyMeasurable.of_discrete
  filter_upwards with Λ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact rankedPaperMayaEnergy_sq_le_majorant (t : ℝ) Λ

/-- The actual energy is square integrable under Poissonized Plancherel
measure. -/
theorem memLp_rankedPaperMayaEnergy (t : ℝ≥0) :
    MemLp (rankedPaperMayaEnergy (t : ℝ)) 2
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
  (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).2
    (integrable_rankedPaperMayaEnergy_sq t)

/-- Second moment dominated by its evaluated rank-polynomial majorant. -/
theorem integral_rankedPaperMayaEnergy_sq_le_evaluated_majorant (t : ℝ≥0) :
    (∫ Λ, (rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) ≤
    3 * ((t : ℝ) ^ 4 +
      4 * (|Real.log (t : ℝ)| + Real.log (2 * ((t : ℝ) ^ 2 + 1))) ^ 2 *
        ((t : ℝ) ^ 4 + (t : ℝ) ^ 2) +
      (4 / ((t : ℝ) ^ 2 + 1) ^ 2) *
        ((t : ℝ) ^ 8 + 6 * (t : ℝ) ^ 6 + 7 * (t : ℝ) ^ 4 + (t : ℝ) ^ 2)) := by
  rw [← integral_paperEnergySecondMomentMajorant t]
  apply integral_mono_of_nonneg
  · filter_upwards with Λ
    positivity
  · exact integrable_paperEnergySecondMomentMajorant t
  · filter_upwards with Λ
    exact rankedPaperMayaEnergy_sq_le_majorant (t : ℝ) Λ


lemma one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ht)
  simpa using h

lemma log_two_mul_sq_add_one_le {t : ℝ} (ht : 3 ≤ t) :
    Real.log (2 * (t ^ 2 + 1)) ≤ 3 + 2 * Real.log t := by
  have ht0 : 0 < t := by linarith
  have hx2 : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have harg : 2 * (t ^ 2 + 1) ≤ 4 * t ^ 2 := by nlinarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    norm_num at h ⊢
    exact h
  calc
    Real.log (2 * (t ^ 2 + 1)) ≤ Real.log (4 * t ^ 2) :=
      Real.log_le_log (by positivity) harg
    _ = Real.log 4 + Real.log (t ^ 2) :=
      Real.log_mul (by norm_num) (pow_ne_zero _ ht0.ne')
    _ = Real.log 4 + 2 * Real.log t := by rw [Real.log_pow]; norm_num
    _ ≤ 3 + 2 * Real.log t := by linarith

/-- **Actual model-specific energy second moment.**  This is the
`E_t[Y_t^2] = O(t^4 log(t)^2)` estimate used in the paper's mean-transfer
step, with an explicit (non-optimized) constant. -/
theorem integral_rankedPaperMayaEnergy_sq_le_log_sq (t : ℝ≥0)
    (ht : 3 ≤ (t : ℝ)) :
    (∫ Λ, (rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) ≤
      1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 := by
  let A : ℝ := |Real.log (t : ℝ)| + Real.log (2 * ((t : ℝ) ^ 2 + 1))
  let D : ℝ := (t : ℝ) ^ 2 + 1
  let R : ℝ := (t : ℝ) ^ 8 + 6 * (t : ℝ) ^ 6 + 7 * (t : ℝ) ^ 4 + (t : ℝ) ^ 2
  have hbase := integral_rankedPaperMayaEnergy_sq_le_evaluated_majorant t
  change (∫ Λ, (rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) ≤
    3 * ((t : ℝ) ^ 4 + 4 * A ^ 2 * ((t : ℝ) ^ 4 + (t : ℝ) ^ 2) +
      (4 / D ^ 2) * R) at hbase
  have ht0 : 0 < (t : ℝ) := by linarith
  have hx1 : 1 ≤ (t : ℝ) := by linarith
  have hx2 : 1 ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (t : ℝ)]
  have hx24 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 4 := by
    have hm := mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.mpr hx2)
    nlinarith [hm]
  have hlog1 : 1 ≤ Real.log (t : ℝ) := one_le_log_of_three_le ht
  have hlog0 : 0 ≤ Real.log (t : ℝ) := by linarith
  have habs : |Real.log (t : ℝ)| = Real.log (t : ℝ) := abs_of_nonneg hlog0
  have hQ0 : 0 ≤ Real.log (2 * ((t : ℝ) ^ 2 + 1)) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg (t : ℝ)]
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : A ≤ 3 * (1 + Real.log (t : ℝ)) := by
    have hQ := log_two_mul_sq_add_one_le ht
    dsimp [A]
    rw [habs]
    linarith
  have hAsq : A ^ 2 ≤ 9 * (1 + Real.log (t : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ hA0 hA 2
    nlinarith [h]
  have hB1 : 1 ≤ (1 + Real.log (t : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (t : ℝ))]
  have hR2 : (t : ℝ) ^ 4 + (t : ℝ) ^ 2 ≤ 2 * (t : ℝ) ^ 4 := by linarith
  have hmid : 4 * A ^ 2 * ((t : ℝ) ^ 4 + (t : ℝ) ^ 2) ≤
      72 * (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 := by
    have hm := mul_le_mul hAsq hR2 (by positivity) (by positivity)
    nlinarith [hm]
  have hDpos : 0 < D ^ 2 := by dsimp [D]; positivity
  have hnum : R ≤ 15 * (t : ℝ) ^ 4 * D ^ 2 := by
    dsimp [R, D]
    nlinarith [sq_nonneg (t : ℝ), sq_nonneg ((t : ℝ) ^ 2),
      sq_nonneg ((t : ℝ) ^ 3), sq_nonneg ((t : ℝ) ^ 4), hx24]
  have hR4 : R / D ^ 2 ≤ 15 * (t : ℝ) ^ 4 := by
    apply (div_le_iff₀ hDpos).2
    exact hnum
  have hfour : (4 / D ^ 2) * R ≤ 60 * (t : ℝ) ^ 4 := by
    calc
      (4 / D ^ 2) * R = 4 * (R / D ^ 2) := by ring
      _ ≤ 4 * (15 * (t : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hR4 (by norm_num)
      _ = 60 * (t : ℝ) ^ 4 := by ring
  have hfour' : (4 / D ^ 2) * R ≤
      60 * (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 := by
    calc
      (4 / D ^ 2) * R ≤ 60 * (t : ℝ) ^ 4 := hfour
      _ = 60 * (t : ℝ) ^ 4 * 1 := by ring
      _ ≤ 60 * (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hB1 (by positivity)
  have hone : (t : ℝ) ^ 4 ≤
      (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hB1
      (show 0 ≤ (t : ℝ) ^ 4 by positivity)
  have hX0 : 0 ≤ (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 := by positivity
  have hcoarse : 3 * ((t : ℝ) ^ 4 + 4 * A ^ 2 *
      ((t : ℝ) ^ 4 + (t : ℝ) ^ 2) + (4 / D ^ 2) * R) ≤
      400 * (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 := by
    nlinarith [hmid, hfour', hone, hX0]
  have hlogscale : (1 + Real.log (t : ℝ)) ^ 2 ≤ 4 * (Real.log (t : ℝ)) ^ 2 := by
    have hm := mul_nonneg (show 0 ≤ 3 * Real.log (t : ℝ) + 1 by linarith)
      (sub_nonneg.mpr hlog1)
    nlinarith [hm]
  have hfinal : 400 * (t : ℝ) ^ 4 * (1 + Real.log (t : ℝ)) ^ 2 ≤
      1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlogscale
      (show 0 ≤ 400 * (t : ℝ) ^ 4 by positivity)
    nlinarith [hm]
  exact hbase.trans (hcoarse.trans hfinal)


/-- **Good-event mean transfer for the actual paper energy.**  A bounded
clipped functional `F` which agrees with `Y_t` up to `δ` on `good` has the same
mean, up to the displayed second-moment/bad-probability error. -/
theorem abs_integral_rankedPaperMayaEnergy_sub_le_of_good_event
    (t : ℝ≥0) (ht : 3 ≤ (t : ℝ)) (F : AllYoungDiagrams → ℝ)
    (R : ℝ) (hF : ∀ Λ, |F Λ| ≤ R)
    (good : Set AllYoungDiagrams) (hgood : MeasurableSet good)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood_bound : ∀ Λ ∈ good,
      |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ≤ δ) :
    |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) -
      (∫ Λ, F Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure)| ≤
    δ + (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 + R ^ 2)) ^
        (1 / 2 : ℝ) *
      ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real goodᶜ) ^ (1 / 2 : ℝ) := by
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  have hFsq (Λ : AllYoungDiagrams) : F Λ ^ 2 ≤ R ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (F Λ)) (hF Λ) 2
    simpa only [sq_abs] using h
  have hF2 : Integrable (fun Λ => F Λ ^ 2) μ := by
    apply Integrable.of_bound AEStronglyMeasurable.of_discrete (R ^ 2)
    filter_upwards with Λ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hFsq Λ
  have hFmem : MemLp F 2 μ :=
    (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).2 hF2
  have hY2 := integrable_rankedPaperMayaEnergy_sq t
  have hYbound := integral_rankedPaperMayaEnergy_sq_le_log_sq t ht
  have hFbound : (∫ Λ, F Λ ^ 2 ∂μ) ≤ R ^ 2 := by
    calc
      (∫ Λ, F Λ ^ 2 ∂μ) ≤ ∫ _Λ : AllYoungDiagrams, R ^ 2 ∂μ := by
        apply integral_mono_ae hF2 (integrable_const _)
        filter_upwards with Λ
        exact hFsq Λ
      _ = R ^ 2 := by simp
  have hpoint (Λ : AllYoungDiagrams) :
      |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ^ 2 ≤
        2 * ((rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2 + F Λ ^ 2) := by
    rw [sq_abs]
    nlinarith [sq_nonneg (rankedPaperMayaEnergy (t : ℝ) Λ + F Λ)]
  have hdiff : (∫ Λ, |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ^ 2 ∂μ) ≤
      2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 + R ^ 2) := by
    calc
      (∫ Λ, |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ^ 2 ∂μ) ≤
          ∫ Λ, 2 * ((rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2 + F Λ ^ 2) ∂μ := by
        apply integral_mono_of_nonneg
        · filter_upwards with Λ
          positivity
        · exact (hY2.add hF2).const_mul 2
        · filter_upwards with Λ
          exact hpoint Λ
      _ = 2 * ((∫ Λ, (rankedPaperMayaEnergy (t : ℝ) Λ) ^ 2 ∂μ) +
          ∫ Λ, F Λ ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add hY2 hF2]
      _ ≤ 2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 + R ^ 2) := by
        linarith
  have hdiff0 : 0 ≤ ∫ Λ, |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ^ 2 ∂μ := by
    apply integral_nonneg
    intro Λ
    positivity
  have hroot : (∫ Λ, |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ^ 2 ∂μ) ^
        (1 / 2 : ℝ) ≤
      (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 + R ^ 2)) ^
        (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hdiff0 hdiff (by norm_num)
  exact (LargestTypicalDegrees.Concentration.abs_integral_sub_le_of_memLp_two
    (rankedPaperMayaEnergy (t : ℝ)) F (memLp_rankedPaperMayaEnergy t) hFmem
    good hgood hδ hgood_bound).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hroot
        (Real.rpow_nonneg (measureReal_nonneg : 0 ≤ μ.real goodᶜ) (1 / 2 : ℝ))))


/-- Constant-shift form of actual-energy mean transfer, matching the paper's
comparison with `Y_t - c` (where `c = B₀ * t`). -/
theorem abs_integral_rankedPaperMayaEnergy_sub_const_sub_le_of_good_event
    (t : ℝ≥0) (ht : 3 ≤ (t : ℝ)) (F : AllYoungDiagrams → ℝ)
    (R : ℝ) (hF : ∀ Λ, |F Λ| ≤ R) (c : ℝ)
    (good : Set AllYoungDiagrams) (hgood : MeasurableSet good)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood_bound : ∀ Λ ∈ good,
      |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c)| ≤ δ) :
    |((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - c) -
      (∫ Λ, F Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure)| ≤
    δ + (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 +
        (R + |c|) ^ 2)) ^ (1 / 2 : ℝ) *
      ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real goodᶜ) ^ (1 / 2 : ℝ) := by
  let G : AllYoungDiagrams → ℝ := fun Λ => F Λ + c
  have hG : ∀ Λ, |G Λ| ≤ R + |c| := by
    intro Λ
    exact (abs_add_le (F Λ) c).trans (add_le_add (hF Λ) le_rfl)
  have hGgood : ∀ Λ ∈ good, |rankedPaperMayaEnergy (t : ℝ) Λ - G Λ| ≤ δ := by
    intro Λ hΛ
    calc
      |rankedPaperMayaEnergy (t : ℝ) Λ - G Λ| =
          |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c)| := by
        dsimp [G]
        rw [abs_sub_comm]
        congr 1
        ring
      _ ≤ δ := hgood_bound Λ hΛ
  have h := abs_integral_rankedPaperMayaEnergy_sub_le_of_good_event
    t ht G (R + |c|) hG good hgood hδ hGgood
  have hFint : Integrable F (poissonizedPlancherelPMF (t ^ 2)).toMeasure := by
    apply Integrable.of_bound AEStronglyMeasurable.of_discrete R
    filter_upwards with Λ
    simpa only [Real.norm_eq_abs] using hF Λ
  have hGint : (∫ Λ, G Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
      (∫ Λ, F Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) + c := by
    dsimp [G]
    rw [integral_add hFint (integrable_const c)]
    simp
  rw [hGint] at h
  have hleft : ((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - c) -
      (∫ Λ, F Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
      (∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) -
      ((∫ Λ, F Λ ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) + c) := by ring
  rw [hleft]
  exact h

end LargestTypicalDegrees.PlancherelMaya
