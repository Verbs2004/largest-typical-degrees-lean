/-
Final ranked good-event probability bounds and diagonal summability.

The three bad-event components are now unconditional: the Bessel interval
union bound, the near/far exterior estimate, and the Poisson rank lower tail.
-/
import GoodEventWindowScale
import GoodEventExteriorScale
import PlancherelRankLowerTail
import PlancherelClippedTailAssembly

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

local instance instGoodFinalAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instGoodFinalAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- **Full ranked-good-event complement bound at the proved logarithmic
height.** -/
theorem exists_rankedGoodEvent_compl_le_inv_ten :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 48 ≤ (t : ℝ) →
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (RankedGoodEvent (t : ℝ)
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
      C / (t : ℝ) ^ 10 := by
  obtain ⟨D, hD, hE⟩ := exists_paperExteriorDefect_goodEvent_le_inv_ten
  refine ⟨2 + D + (10 : ℝ) ^ 10, by positivity, fun t ht => ?_⟩
  have ht27 : 27 ≤ (t : ℝ) := by linarith
  have ht10 : 10 ≤ (t : ℝ) := by linarith
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  let W := MayaWindowBadAt (t : ℝ) (goodEventRadius (t : ℝ))
    (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)
  let E := allMaya ⁻¹' (PaperExteriorGood (goodEventRadius (t : ℝ)))ᶜ
  let Q := RankedLowRankAt (t : ℝ)
  have hW : μ.real W ≤ 2 / (t : ℝ) ^ 10 :=
    measureReal_mayaWindowBadAt_goodHeight_le_ten t ht27
  have hR : μ.real Q ≤ (10 : ℝ) ^ 10 / (t : ℝ) ^ 10 :=
    measureReal_rankedLowRankAt_le_ten_pow t ht10
      (goodEventRadius_le_sq_div_four (by linarith))
  have hE0 : μ.real E ≤ ∑' i : ℤ,
      paperExteriorDefect (goodEventRadius (t : ℝ)) (2 * (t : ℝ)) i := by
    rw [measureReal_allMaya_preimage t _
      (measurableSet_paperExteriorGood _).compl]
    exact measureReal_paperExteriorGood_compl_le _ _
  have hE' := hE (t : ℝ) ht27
  calc
    μ.real (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
        μ.real (W ∪ E ∪ Q) := measureReal_mono (rankedGoodEvent_compl_subset _ _)
          (measure_ne_top _ _)
    _ ≤ μ.real W + μ.real E + μ.real Q :=
      (measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ 2 / (t : ℝ) ^ 10 + D / (t : ℝ) ^ 10 + (10 : ℝ) ^ 10 / (t : ℝ) ^ 10 :=
      add_le_add (add_le_add hW (hE0.trans hE')) hR
    _ = (2 + D + (10 : ℝ) ^ 10) / (t : ℝ) ^ 10 := by
      field_simp

/-- A single explicit constant works at every diagonal scale, including the
finite initial segment below the asymptotic threshold. -/
theorem exists_rankedGoodEvent_compl_diagonal_le_inv_ten :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (poissonizedPlancherelPMF (diagonalScale n ^ 2)).toMeasure.real
        (RankedGoodEvent (diagonalScale n : ℝ)
          (goodEventBernsteinHeight (diagonalScale n : ℝ) +
            besselArcsineCenteringAllowance))ᶜ ≤
      D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 := by
  obtain ⟨C, hC, hbound⟩ := exists_rankedGoodEvent_compl_le_inv_ten
  let D : ℝ := max C ((48 : ℝ) ^ 10)
  have hD : 0 ≤ D := le_trans hC (le_max_left _ _)
  have hCD : C ≤ D := le_max_left _ _
  have h48D : (48 : ℝ) ^ 10 ≤ D := le_max_right _ _
  refine ⟨D, hD, fun n => ?_⟩
  have hcoe := coe_diagonalScale n
  have ht0 : 0 < (diagonalScale n : ℝ) := by
    rw [hcoe]
    positivity
  have ht1 : 1 ≤ (diagonalScale n : ℝ) := by
    rw [hcoe]
    have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    have h := Real.sqrt_le_sqrt hm
    simpa using h
  by_cases ht : 48 ≤ (diagonalScale n : ℝ)
  · have h := (hbound (diagonalScale n) ht).trans
      (div_le_div_of_nonneg_right hCD (by positivity))
    simpa only [hcoe] using h
  · have htlt : (diagonalScale n : ℝ) < 48 := lt_of_not_ge ht
    have hprob : (poissonizedPlancherelPMF (diagonalScale n ^ 2)).toMeasure.real
        (RankedGoodEvent (diagonalScale n : ℝ)
          (goodEventBernsteinHeight (diagonalScale n : ℝ) +
            besselArcsineCenteringAllowance))ᶜ ≤ 1 := by
      exact measureReal_le_one
    apply hprob.trans
    have hpow : (diagonalScale n : ℝ) ^ 10 ≤ (48 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) htlt.le 10
    have hnum : (diagonalScale n : ℝ) ^ 10 ≤ D := hpow.trans h48D
    have hden : 0 < (diagonalScale n : ℝ) ^ 10 := by positivity
    rw [← hcoe]
    apply (le_div_iff₀ hden).2
    simpa using hnum

/-- **Summability of the ranked good-event complement at the diagonal
scales.** -/
theorem summable_rankedGoodEvent_compl_diagonal :
    ∃ D : ℝ, 0 ≤ D ∧
      Summable (fun n : ℕ =>
        (poissonizedPlancherelPMF (diagonalScale n ^ 2)).toMeasure.real
          (RankedGoodEvent (diagonalScale n : ℝ)
            (goodEventBernsteinHeight (diagonalScale n : ℝ) +
              besselArcsineCenteringAllowance))ᶜ) := by
  obtain ⟨D, hD, hbound⟩ := exists_rankedGoodEvent_compl_diagonal_le_inv_ten
  refine ⟨D, hD, ?_⟩
  have hsum : Summable (fun n : ℕ => (8 * D) / (((n + 2 : ℕ) : ℝ) ^ 3)) := by
    apply (summable_nat_add_iff
      (f := fun n : ℕ => (8 * D) / ((n : ℝ) ^ 3)) 2).2
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)).mul_left (8 * D)
  apply Summable.of_nonneg_of_le (g := fun n : ℕ =>
    (poissonizedPlancherelPMF (diagonalScale n ^ 2)).toMeasure.real
      (RankedGoodEvent (diagonalScale n : ℝ)
        (goodEventBernsteinHeight (diagonalScale n : ℝ) +
          besselArcsineCenteringAllowance))ᶜ)
  · intro n
    exact measureReal_nonneg
  · intro n
    exact (hbound n).trans (diagonal_inv_ten_le hD n)
  · exact hsum

/-- The mean-transfer theorem with the ranked bad mass explicitly majorized by
the proved inverse-tenth-power bound. -/
theorem abs_integral_rankedPaperMayaEnergy_sub_clippedReference_le_final
    (t : ℝ≥0) (ht : 48 ≤ (t : ℝ)) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
          ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) -
        (∫ Λ, clippedReferenceFunctional (t : ℝ) J
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) Λ
          ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure)| ≤
      goodEventLogError (t : ℝ) J
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) +
      (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 +
        (clippedReferenceBound (t : ℝ) J
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) ^ 2)) ^
          (1 / 2 : ℝ) *
        (C / (t : ℝ) ^ 10) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbad⟩ := exists_rankedGoodEvent_compl_le_inv_ten
  refine ⟨C, hC, ?_⟩
  have ht27 : 27 ≤ (t : ℝ) := by linarith
  have ht3 : 3 ≤ (t : ℝ) := by linarith
  have hr := goodEventBernsteinHeight_nonneg (by linarith : (3 : ℝ) ≤ (t : ℝ))
  have hR : 0 ≤ goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance :=
    add_nonneg hr besselArcsineCenteringAllowance_pos.le
  have htransfer := abs_integral_rankedPaperMayaEnergy_sub_clippedReference_le
    t ht3 hJ hR
  apply htransfer.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply Real.rpow_le_rpow (by positivity) (hbad t ht) (by norm_num)

/-- **Literal paper-shaped energy-tail interface with the proved ranked good
event.**  Only the leading-mean, clipped-concentration, and numerical
half-window hypotheses remain. -/
theorem measureReal_paperEnergyBadAt_le_of_clipped_concentration_final
    (t : ℝ≥0) (ht : 48 ≤ (t : ℝ)) (H M p : ℝ) {J : ℕ} (hJ : 1 ≤ J)
    (hmean : |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - H * (t : ℝ)| ≤ M)
    (hconcentration :
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (clippedConcentrationBad t (clippedReferenceFunctional (t : ℝ) J
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))) ≤ p)
    (hscale : M + 2 * goodEventLogError (t : ℝ) J
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) +
      energyMeanTransferError t (clippedReferenceBound (t : ℝ) J
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) 0
        ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
          (RankedGoodEvent (t : ℝ)
            (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ) ≤
      Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (paperEnergyBadAt H (t : ℝ)) ≤ p + C / (t : ℝ) ^ 10 := by
  obtain ⟨C, hC, hbad⟩ := exists_rankedGoodEvent_compl_le_inv_ten
  refine ⟨C, hC, ?_⟩
  let R := goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance
  let F := clippedReferenceFunctional (t : ℝ) J R
  let B := clippedReferenceBound (t : ℝ) J R
  let good := RankedGoodEvent (t : ℝ) R
  have ht3 : 3 ≤ (t : ℝ) := by linarith
  have hr : 0 ≤ goodEventBernsteinHeight (t : ℝ) :=
    goodEventBernsteinHeight_nonneg (by linarith)
  have hR : 0 ≤ R := add_nonneg hr besselArcsineCenteringAllowance_pos.le
  have hF : ∀ Λ, |F Λ| ≤ B := by
    intro Λ
    exact abs_clippedReferenceFunctional_le hR hJ Λ
  have hgood : MeasurableSet good := MeasurableSet.of_discrete
  have hδ : 0 ≤ goodEventLogError (t : ℝ) J R :=
    goodEventLogError_nonneg ht3 hR hJ
  have hgood_bound : ∀ Λ ∈ good,
      |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - 0)| ≤
        goodEventLogError (t : ℝ) J R := by
    intro Λ hΛ
    rcases hΛ with ⟨hrow, hcol, hNc, hwin⟩
    have h := abs_paperMayaEnergy_sub_reference_clipped_le_log
      ht3 Λ.2.1 hrow hcol (arcsineRoundedLaw_radius_le_goodEventRadius ht3)
        hNc hJ hwin
    rw [sub_zero, abs_sub_comm]
    exact h
  exact measureReal_paperEnergyBadAt_le_of_clipped_concentration
    t ht3 H 0 M p (C / (t : ℝ) ^ 10) B F hF good hgood hδ hgood_bound
      hmean hconcentration (hbad t ht) hscale

end LargestTypicalDegrees.Concentration
