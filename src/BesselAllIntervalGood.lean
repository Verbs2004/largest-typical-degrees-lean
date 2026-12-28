/-
A common all-interval good event for the infinite Bessel law.
-/
import BesselWindowBernstein

noncomputable section

open scoped BigOperators Matrix MatrixOrder ENNReal NNReal ComplexConjugate Classical
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Concentration.Phase6

/-- Number of occupied coordinates in a finite Boolean configuration. -/
def localCount (J : Finset ℤ) (f : J → Bool) : ℕ :=
  ∑ j : J, (f j).toNat

lemma localCount_configurationToLocalBool (J : Finset ℤ) (S : Finset J) :
    localCount J (configurationToLocalBool J S) = S.card := by
  classical
  unfold localCount configurationToLocalBool
  calc
    (∑ j : J, (bif decide (j ∈ S) then 1 else 0)) =
        ∑ j : J, if j ∈ S then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j ∈ S <;> simp [h]
    _ = S.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_univ S)]
      simp

lemma measurable_localCount (J : Finset ℤ) : Measurable (localCount J) := by
  exact measurable_of_finite _

/-- The local Boolean count has exactly the total-count PMF of the Bessel
window. -/
theorem measurePreserving_localCount (x : ℝ) (J : Finset ℤ) :
    MeasurePreserving (localCount J) (besselFiniteDimensionalLaws x J)
      (totalCountPMF (besselWindowPMF J x)).toMeasure := by
  let F := configurationToLocalBool J
  let G := localCount J
  have hF : Measurable F := measurable_configurationToLocalBool J
  have hG : Measurable G := measurable_localCount J
  have hcomp : G ∘ F = (fun S : Finset J => S.card) := by
    funext S
    exact localCount_configurationToLocalBool J S
  refine ⟨hG, ?_⟩
  change Measure.map G ((besselWindowPMF J x).map F).toMeasure = _
  rw [← PMF.toMeasure_map F _ hF, Measure.map_map hG hF, hcomp]
  exact (measurePreserving_totalCount (besselWindowPMF J x)).map_eq

/-- The infinite Bessel law pushed forward to a window's total count. -/
theorem measurePreserving_besselCount (x : ℝ) (J : Finset ℤ) :
    MeasurePreserving (localCount J ∘ restrictBool J)
      (besselInfiniteVolumeMeasure x).toMeasure
      (totalCountPMF (besselWindowPMF J x)).toMeasure := by
  refine (measurePreserving_localCount x J).comp
    ⟨measurable_restrictBool J, ?_⟩
  have hmap := isProjectiveLimit_besselInfiniteVolumeMeasure x J
  change Measure.map (restrictBool J) (besselInfiniteVolumeMeasure x).toMeasure =
    besselFiniteDimensionalLaws x J at hmap
  exact hmap

/-- Centered particle count in one finite integer interval. -/
noncomputable def besselIntervalDeviation (x : ℝ) (J : Finset ℤ)
    (η : ℤ → Bool) : ℝ :=
  (localCount J (restrictBool J η) : ℝ) - ∑ j ∈ J, besselProjectionX j j x

/-- A common event bounding every interval in the finite family with starts in
`Ico A (A+L)` and lengths at most `L`. -/
def BesselAllIntervalGoodEvent (A : ℤ) (L : ℕ) (x : ℝ) (R : ℝ) :
    Set (ℤ → Bool) :=
  {η | ∀ a ∈ Finset.Ico A (A + (L : ℤ)), ∀ h : ℕ, h ≤ L →
    |besselIntervalDeviation x (Finset.Ico a (a + (h : ℤ))) η| ≤ R}

lemma besselAllIntervalGoodEvent_bad_eq (A : ℤ) (L : ℕ) (x : ℝ) (R : ℝ) :
    (BesselAllIntervalGoodEvent A L x R)ᶜ =
      ⋃ a ∈ Finset.Ico A (A + (L : ℤ)), ⋃ h ∈ Finset.range (L + 1),
        {η | R < |besselIntervalDeviation x (Finset.Ico a (a + (h : ℤ))) η|} := by
  ext η
  simp only [BesselAllIntervalGoodEvent, Set.mem_compl_iff, Set.mem_setOf_eq,
    Set.mem_iUnion, exists_prop, Finset.mem_range]
  constructor
  · intro h
    push_neg at h
    rcases h with ⟨a, ha, h, hh, hR⟩
    exact ⟨a, ha, h, by omega, hR⟩
  · intro h
    push_neg
    rcases h with ⟨a, ha, h, hh, hR⟩
    exact ⟨a, ha, h, by omega, hR⟩

/-- Global infinite-law measure of one centered interval deviation, with the
uniform crossing bound at the maximum length. -/
theorem measureReal_besselIntervalDeviation_lt_le_log
    {t : ℝ} (ht : 27 ≤ t) (a : ℤ) {h L : ℕ} (hh : 1 ≤ h) (hL : h ≤ L)
    {R : ℝ} (hR : 0 ≤ R) :
    (besselInfiniteVolumeMeasure (2 * t)).toMeasure.real
      {η | R < |besselIntervalDeviation (2 * t)
        (Finset.Ico a (a + (h : ℤ))) η|} ≤
      2 * Real.exp (-R ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst *
          (1 + Real.log ((L : ℝ) + 1)) + R))) := by
  let J := Finset.Ico a (a + (h : ℤ))
  let K := besselWindowKernel J (2 * t)
  have htrace : K.trace = ∑ j ∈ J, besselProjectionX j j (2 * t) := by
    unfold K besselWindowKernel Matrix.trace
    exact Finset.sum_coe_sort J (fun j => besselProjectionX j j (2 * t))
  have hset : {η | R < |besselIntervalDeviation (2 * t) J η|} =
      (localCount J ∘ restrictBool J) ⁻¹'
        {n : ℕ | R < |(n : ℝ) - K.trace|} := by
    ext η
    simp only [besselIntervalDeviation, Function.comp_def, Set.mem_setOf_eq,
      Set.mem_preimage]
    rw [htrace]
  have hmeas : MeasurableSet {n : ℕ | R < |(n : ℝ) - K.trace|} :=
    measurableSet_lt measurable_const
      (measurable_natCast_real.sub measurable_const).abs
  have hmp := measurePreserving_besselCount (2 * t) J
  have hC : 0 ≤ besselArbitraryCrossingConst := by
    have hiC : 0 ≤ besselIntervalCrossingConst := by
      dsimp [besselIntervalCrossingConst, besselKernelDiagonalConst,
        besselKernelCrossConst]
      positivity
    have hg : 0 < farTailGeom := farTailGeom_pos
    dsimp [besselArbitraryCrossingConst, besselArbitraryExteriorConst]
    positivity
  have hlog : Real.log ((h : ℝ) + 1) ≤ Real.log ((L : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.add_le_add_right hL 1)
  have hW : besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) ≤
      besselArbitraryCrossingConst * (1 + Real.log ((L : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hC
  have hW0 : 0 ≤ besselArbitraryCrossingConst *
      (1 + Real.log ((h : ℝ) + 1)) := by
    apply mul_nonneg hC
    have hlog0 : 0 ≤ Real.log ((h : ℝ) + 1) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ h + 1 by omega)
    linarith
  rw [hset, hmp.measureReal_preimage hmeas.nullMeasurableSet]
  calc
    (totalCountPMF (besselWindowPMF J (2 * t))).toMeasure.real
        {n | R < |(n : ℝ) - K.trace|} ≤
      (totalCountPMF (besselWindowPMF J (2 * t))).toMeasure.real
        {n | R ≤ |(n : ℝ) - K.trace|} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro n hn
      exact le_of_lt (show R < |(n : ℝ) - K.trace| from hn)
    _ ≤ 2 * Real.exp (-R ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst *
          (1 + Real.log ((h : ℝ) + 1)) + R))) := by
      exact measureReal_abs_totalCountPMF_besselWindow_le_two_mul_log_bernstein
        ht a h hh hR
    _ ≤ 2 * Real.exp (-R ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst *
          (1 + Real.log ((L : ℝ) + 1)) + R))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (bernstein_exponent_mono hR hW0 hW)) (by norm_num)

/-- **Finite-family all-interval bad-probability bound.**  The family has
`L*(L+1)` intervals and the bad event is exactly its union. -/
theorem measureReal_besselAllIntervalGoodEvent_compl_le
    {t : ℝ} (ht : 27 ≤ t) (A : ℤ) {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) :
    (besselInfiniteVolumeMeasure (2 * t)).toMeasure.real
      (BesselAllIntervalGoodEvent A L (2 * t) R)ᶜ ≤
      ((L * (L + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-R ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log ((L : ℝ) + 1)) + R)))) := by
  let μ := (besselInfiniteVolumeMeasure (2 * t)).toMeasure
  have hper (a : ℤ) (h : ℕ) (hh : 1 ≤ h) (hle : h ≤ L) :
      μ.real {η | R < |besselIntervalDeviation (2 * t)
        (Finset.Ico a (a + (h : ℤ))) η|} ≤
        2 * Real.exp (-R ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log ((L : ℝ) + 1)) + R))) :=
    measureReal_besselIntervalDeviation_lt_le_log ht a hh hle hR
  rw [besselAllIntervalGoodEvent_bad_eq]
  calc
    μ.real (⋃ a ∈ Finset.Ico A (A + (L : ℤ)), ⋃ h ∈ Finset.range (L + 1),
        {η | R < |besselIntervalDeviation (2 * t)
          (Finset.Ico a (a + (h : ℤ))) η|}) ≤
      ∑ a ∈ Finset.Ico A (A + (L : ℤ)),
        μ.real (⋃ h ∈ Finset.range (L + 1),
          {η | R < |besselIntervalDeviation (2 * t)
            (Finset.Ico a (a + (h : ℤ))) η|}) := by
      apply measureReal_biUnion_finset_le
    _ ≤ ∑ a ∈ Finset.Ico A (A + (L : ℤ)), ∑ h ∈ Finset.range (L + 1),
        μ.real {η | R < |besselIntervalDeviation (2 * t)
          (Finset.Ico a (a + (h : ℤ))) η|} := by
      apply Finset.sum_le_sum
      intro a ha
      apply measureReal_biUnion_finset_le
    _ ≤ ∑ a ∈ Finset.Ico A (A + (L : ℤ)), ∑ h ∈ Finset.range (L + 1),
        (2 * Real.exp (-R ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log ((L : ℝ) + 1)) + R)))) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro h hh
      by_cases h0 : h = 0
      · subst h
        have hdev (η : ℤ → Bool) :
            besselIntervalDeviation (2 * t)
              (Finset.Ico a (a + ((0 : ℕ) : ℤ))) η = 0 := by
          have hJ : (Finset.Ico a (a + ((0 : ℕ) : ℤ))) = ∅ := by simp
          rw [hJ]
          simp [besselIntervalDeviation, localCount]
        have hset : {η | R < |besselIntervalDeviation (2 * t)
            (Finset.Ico a (a + ((0 : ℕ) : ℤ))) η|} = ∅ := by
          ext η
          have hdev0 : besselIntervalDeviation (2 * t) (∅ : Finset ℤ) η = 0 := by
            simp [besselIntervalDeviation, localCount]
          simp [hdev0, hR]
        rw [hset, measureReal_empty]
        exact mul_nonneg (by norm_num) (Real.exp_pos _).le
      · exact hper a h (by omega) (by simpa using hh)
    _ = ((L * (L + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-R ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log ((L : ℝ) + 1)) + R)))) := by
      simp [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

end LargestTypicalDegrees.Concentration
