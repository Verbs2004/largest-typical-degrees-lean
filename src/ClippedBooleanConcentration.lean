/-
Actual clipped-reference concentration by finite-window BOO transport.

The clipped functional is local in an explicit integer box.  Its Boolean lift
has the same global bound and logarithmic one-jump sensitivity as the ranked
Maya functional.  Finite-dimensional BOO transport identifies both the law of
the functional and its mean with the actual finite Bessel-window versions.
-/
import PlancherelGoodEventFinal
import BesselTwoSidedConcentration
import BesselTraceNondegenerate

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

local instance instClippedBoolAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instClippedBoolAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The clipped quadratic functional with an arbitrary real perturbation. -/
noncomputable def clippedPerturbationFunctional (t : ℝ) (J : ℕ) (R : ℝ)
    (x : ℤ → ℝ) : ℝ :=
  profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) +
    clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
      (startBox (goodEventRadius t)) x -
    Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)

/-- The same global bound as for the actual ranked clipped functional. -/
theorem abs_clippedPerturbationFunctional_le
    {t R : ℝ} {J : ℕ} (hR : 0 ≤ R) (hJ : 1 ≤ J) (x : ℤ → ℝ) :
    |clippedPerturbationFunctional t J R x| ≤ clippedReferenceBound t J R := by
  let Ref := profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t)
  let Q := clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
    (startBox (goodEventRadius t)) x
  let D := Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)
  have hQ : |Q| ≤ 2 * R ^ 2 * ((2 * goodEventRadius t + J : ℕ) : ℝ) *
      (1 + Real.log (J : ℝ)) := abs_clippedWindowEnergy_startBox_le hR hJ x
  change |Ref + Q - D| ≤ |Ref| +
    2 * R ^ 2 * ((2 * goodEventRadius t + J : ℕ) : ℝ) *
      (1 + Real.log (J : ℝ)) + |D|
  have htri : |Ref + Q - D| ≤ |Ref| + |Q| + |D| := by
    have h1 := abs_add_le (Ref + Q) (-D)
    have h2 := abs_add_le Ref Q
    rw [abs_neg] at h1
    simp only [sub_eq_add_neg] at h1 ⊢
    linarith
  exact htri.trans (add_le_add (add_le_add le_rfl hQ) le_rfl)

/-- A finite box containing all sites read by the clipped functional. -/
def clippedSiteWindow (N J : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ) - (J : ℤ)) ((N : ℤ) + (J : ℤ))

/-- Perturbation associated with local Boolean coordinates; values outside the
finite box are irrelevant to the clipped functional. -/
noncomputable def localMayaPerturbation (I : Finset ℤ) (t : ℝ)
    (η : I → Bool) : ℤ → ℝ :=
  fun i => if h : i ∈ I then ((η ⟨i, h⟩).toNat : ℝ) - smoothedArcsine t i
    else -smoothedArcsine t i

/-- Boolean-local clipped functional. -/
noncomputable def localClippedFunctional (t : ℝ) (J : ℕ) (R : ℝ)
    (I : Finset ℤ) (η : I → Bool) : ℝ :=
  clippedPerturbationFunctional t J R (localMayaPerturbation I t η)

/-- The same functional on an actual finite-window configuration. -/
noncomputable def finiteClippedFunctional (t : ℝ) (J : ℕ) (R : ℝ)
    (I : Finset ℤ) (S : Finset I) : ℝ :=
  localClippedFunctional t J R I (configurationToLocalBool I S)

/-- One-site changes commute with restriction and insertion. -/
theorem localMayaPerturbation_insert (I : Finset ℤ) (t : ℝ)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    localMayaPerturbation I t (configurationToLocalBool I (insert i S)) =
      Function.update (localMayaPerturbation I t (configurationToLocalBool I S))
        i.1 (1 - smoothedArcsine t i.1) := by
  funext j
  by_cases hji : j = i.1
  · subst j
    simp [localMayaPerturbation, configurationToLocalBool, Function.update, i.2]
  · by_cases hjI : j ∈ I
    · have hne : (⟨j, hjI⟩ : I) ≠ i := by
        intro h
        exact hji (congrArg Subtype.val h)
      simp [localMayaPerturbation, configurationToLocalBool, Function.update,
        hji, hjI, hne]
    · simp [localMayaPerturbation, Function.update, hji, hjI]

/-- Global boundedness of the finite-window clipped functional. -/
theorem abs_finiteClippedFunctional_le
    {t R : ℝ} {J : ℕ} (hR : 0 ≤ R) (hJ : 1 ≤ J)
    (I : Finset ℤ) (S : Finset I) :
    |finiteClippedFunctional t J R I S| ≤ clippedReferenceBound t J R := by
  exact abs_clippedPerturbationFunctional_le hR hJ _

/-- Logarithmic one-jump sensitivity of the finite-window clipped functional. -/
theorem abs_finiteClippedFunctional_sub_le
    {t R : ℝ} {J : ℕ} (hR : 0 ≤ R) (hJ : 1 ≤ J)
    (I : Finset ℤ) (S T : Finset I) (hST : CoversByOne S T) :
    |finiteClippedFunctional t J R I S - finiteClippedFunctional t J R I T| ≤
      2 * (2 * R + 1) * (1 + Real.log (J : ℝ)) := by
  rcases hST with ⟨i, hi, rfl⟩
  let x := localMayaPerturbation I t (configurationToLocalBool I T)
  have hv : |1 - smoothedArcsine t i.1 - x i.1| ≤ 1 := by
    simp [x, localMayaPerturbation, configurationToLocalBool, i.2, hi]
  have h := abs_clippedWindowEnergy_update_sub_le_log (N := goodEventRadius t)
    hR hJ x i.1 (1 - smoothedArcsine t i.1) hv
  rw [← localMayaPerturbation_insert I t T i hi] at h
  change |(profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) +
      clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox (goodEventRadius t))
        (localMayaPerturbation I t (configurationToLocalBool I (insert i T))) -
      Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)) -
    (profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) +
      clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox (goodEventRadius t)) x -
      Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t))| ≤ _
  convert h using 1 <;> ring

/-- Congruence of clipped energies under agreement on a site box. -/
theorem clippedWindowEnergy_congr_of_mem
    (lags : Finset ℕ) (starts : ℕ → Finset ℤ) (I : Finset ℤ)
    (x y : ℤ → ℝ) (hxy : ∀ i ∈ I, x i = y i)
    (hmem : ∀ h ∈ lags, ∀ a ∈ starts h,
      ∀ i ∈ Finset.Ico a (a + (h : ℤ)), i ∈ I) :
    clippedWindowEnergy R hookCoeff lags starts x =
      clippedWindowEnergy R hookCoeff lags starts y := by
  unfold clippedWindowEnergy
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro a ha
  congr 2
  congr 1
  unfold windowSum
  apply Finset.sum_congr rfl
  intro i hi
  exact hxy i (hmem h hh a ha i hi)

/-- The explicit site box contains every summation window used by the energy. -/
theorem clippedSiteWindow_mem (N J : ℕ) {h : ℕ} (hh : h ∈ Finset.Icc 2 J)
    {a : ℤ} (ha : a ∈ startBox N h) {i : ℤ}
    (hi : i ∈ Finset.Ico a (a + (h : ℤ))) : i ∈ clippedSiteWindow N J := by
  have hhJ : h ≤ J := (Finset.mem_Icc.mp hh).2
  have ha' := Finset.mem_Icc.mp ha
  have hi' := Finset.mem_Ico.mp hi
  simp only [clippedSiteWindow, Finset.mem_Icc]
  omega

/-- Restriction of the actual Maya configuration gives exactly its clipped
reference functional after the irrelevant outside-box values are discarded. -/
theorem localClippedFunctional_restrict_allMaya
    (t : ℝ) (J : ℕ) (R : ℝ) (Λ : AllYoungDiagrams) :
    localClippedFunctional t J R (clippedSiteWindow (goodEventRadius t) J)
      (restrictBool (clippedSiteWindow (goodEventRadius t) J) (allMaya Λ)) =
      clippedReferenceFunctional t J R Λ := by
  let I := clippedSiteWindow (goodEventRadius t) J
  have hpert : ∀ i ∈ I,
      localMayaPerturbation I t (restrictBool I (allMaya Λ)) i =
        mayaPerturbation Λ.2.1 (smoothedArcsine t) i := by
    intro i hi
    simp [localMayaPerturbation, restrictBool, hi, mayaPerturbation, allMaya]
  have henergy : clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
      (startBox (goodEventRadius t))
        (localMayaPerturbation I t (restrictBool I (allMaya Λ))) =
      clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
        (startBox (goodEventRadius t)) (mayaPerturbation Λ.2.1 (smoothedArcsine t)) := by
    apply clippedWindowEnergy_congr_of_mem _ _ I _ _ hpert
    intro h hh a ha i hi
    exact clippedSiteWindow_mem (goodEventRadius t) J hh ha hi
  unfold localClippedFunctional clippedPerturbationFunctional clippedReferenceFunctional
  rw [henergy]

/-- The chosen site box contains `-1` whenever at least one lag is present. -/
theorem neg_one_mem_clippedSiteWindow {N J : ℕ} (hJ : 1 ≤ J) :
    (-1 : ℤ) ∈ clippedSiteWindow N J := by
  simp only [clippedSiteWindow, Finset.mem_Icc]
  omega

/-- Integrals of real-valued functions agree whenever their pushforward laws do. -/
theorem integral_eq_of_measure_map_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → ℝ} {G : Ξ → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hmap : Measure.map F μ = Measure.map G ν) :
    (∫ x, F x ∂μ) = ∫ y, G y ∂ν := by
  have hμ : (∫ r, r ∂Measure.map F μ) = ∫ x, F x ∂μ := by
    simpa using integral_map hF.aemeasurable measurable_id.aestronglyMeasurable
  have hν : (∫ r, r ∂Measure.map G ν) = ∫ y, G y ∂ν := by
    simpa using integral_map hG.aemeasurable measurable_id.aestronglyMeasurable
  calc
    (∫ x, F x ∂μ) = ∫ r, r ∂Measure.map F μ := hμ.symm
    _ = ∫ r, r ∂Measure.map G ν := by rw [hmap]
    _ = ∫ y, G y ∂ν := hν

/-- Centered strict-deviation events agree under equality of pushforward laws. -/
theorem measureReal_centered_deviation_eq_of_measure_map_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → ℝ} {G : Ξ → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hmap : Measure.map F μ = Measure.map G ν) (a E : ℝ) :
    μ.real {x | a < |F x - E|} = ν.real {y | a < |G y - E|} := by
  let s : Set ℝ := {r | a < |r - E|}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const ((measurable_id.sub measurable_const).abs)
  have hμ := map_measureReal_apply (μ := μ) hF hs
  have hν := map_measureReal_apply (μ := ν) hG hs
  change μ.real (F ⁻¹' s) = ν.real (G ⁻¹' s)
  rw [← hμ, ← hν, hmap]

/-- Exact finite-dimensional transport of the local Boolean coordinates. -/
theorem measureMap_restrict_allMaya (t : ℝ≥0) (I : Finset ℤ) :
    Measure.map (fun Λ => restrictBool I (allMaya Λ))
        (poissonizedPlancherelPMF (t ^ 2)).toMeasure =
      Measure.map (configurationToLocalBool I)
        (besselWindowPMF I (2 * (t : ℝ))).toMeasure := by
  calc
    Measure.map (fun Λ => restrictBool I (allMaya Λ))
        (poissonizedPlancherelPMF (t ^ 2)).toMeasure =
      Measure.map (restrictBool I)
        (Measure.map allMaya (poissonizedPlancherelPMF (t ^ 2)).toMeasure) :=
      (Measure.map_map (measurable_restrictBool I) Measurable.of_discrete).symm
    _ = Measure.map (restrictBool I) (paperPlancherelMayaPMF t).toMeasure := by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
      rfl
    _ = besselFiniteDimensionalLaws (2 * (t : ℝ)) I :=
      hasPaperBesselFiniteDimensionalLaws t I
    _ = ((besselWindowPMF I (2 * (t : ℝ))).map
        (configurationToLocalBool I)).toMeasure := rfl
    _ = Measure.map (configurationToLocalBool I)
        (besselWindowPMF I (2 * (t : ℝ))).toMeasure :=
      (PMF.toMeasure_map _ _ (measurable_configurationToLocalBool I)).symm

/-- **Actual clipped-reference concentration.**  The one-jump constant is the
proved logarithmic clipped-energy bound, and the count mean is the actual mean
in the explicit finite site box. -/
theorem measureReal_clippedConcentrationBad_le_six_mul_exp
    (t : ℝ≥0) {J : ℕ} (hJ : 1 ≤ J) {R : ℝ} (hR : 0 ≤ R) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (clippedConcentrationBad t (clippedReferenceFunctional (t : ℝ) J R)) ≤
      6 * Real.exp (-(Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 /
          (2 * (2 * R + 1) * (1 + Real.log (J : ℝ)))) ^ 2 /
        (16 * (Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 /
          (2 * (2 * R + 1) * (1 + Real.log (J : ℝ))) +
        2 * totalCountMean (besselWindowPMF
          (clippedSiteWindow (goodEventRadius (t : ℝ)) J) (2 * (t : ℝ)))))) := by
  let N := goodEventRadius (t : ℝ)
  let I := clippedSiteWindow N J
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  let ν := (besselWindowPMF I (2 * (t : ℝ))).toMeasure
  let F := clippedReferenceFunctional (t : ℝ) J R
  let f := finiteClippedFunctional (t : ℝ) J R I
  let G := localClippedFunctional (t : ℝ) J R I
  let L := 2 * (2 * R + 1) * (1 + Real.log (J : ℝ))
  let W := Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3
  have hlogJ : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hlog : 0 ≤ Real.log ((t : ℝ) + 2) := by
    apply Real.log_nonneg
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
    linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hμcount : 0 < totalCountMean (besselWindowPMF I (2 * (t : ℝ))) := by
    apply totalCountMean_besselWindow_pos
    exact neg_one_mem_clippedSiteWindow hJ
  have hconc : ν.real {S | W < |f S - (∫ T, f T ∂ν)|} ≤
      6 * Real.exp (-(W / L) ^ 2 /
        (16 * (W / L + 2 * totalCountMean (besselWindowPMF I (2 * (t : ℝ)))))) := by
    exact besselWindow_measureReal_abs_sub_integral_lt_le_six_mul_exp
      I (2 * (t : ℝ)) Measurable.of_discrete
      (abs_finiteClippedFunctional_le hR hJ I) hL
      (abs_finiteClippedFunctional_sub_le hR hJ I) hμcount hW
  have hbase := measureMap_restrict_allMaya t I
  have hmapG : Measure.map (fun Λ => G (restrictBool I (allMaya Λ))) μ =
      Measure.map (fun S => G (configurationToLocalBool I S)) ν := by
    calc
      Measure.map (fun Λ => G (restrictBool I (allMaya Λ))) μ =
          Measure.map G (Measure.map (fun Λ => restrictBool I (allMaya Λ)) μ) := by
        symm
        simpa only [Function.comp_def] using
          (Measure.map_map (μ := μ) Measurable.of_discrete Measurable.of_discrete)
      _ = Measure.map G (Measure.map (configurationToLocalBool I) ν) := by rw [hbase]
      _ = Measure.map (fun S => G (configurationToLocalBool I S)) ν := by
        simpa only [Function.comp_def] using
          (Measure.map_map (μ := ν) Measurable.of_discrete
            (measurable_configurationToLocalBool I))
  have hactual : (fun Λ => G (restrictBool I (allMaya Λ))) = F := by
    funext Λ
    exact localClippedFunctional_restrict_allMaya (t : ℝ) J R Λ
  have hmap : Measure.map F μ = Measure.map f ν := by
    rw [← hactual]
    exact hmapG
  have hF : Measurable F := Measurable.of_discrete
  have hf : Measurable f := Measurable.of_discrete
  have hint : (∫ Λ, F Λ ∂μ) = ∫ S, f S ∂ν :=
    integral_eq_of_measure_map_eq hF hf hmap
  change μ.real {Λ | W < |F Λ - (∫ x, F x ∂μ)|} ≤ _
  rw [hint]
  exact (le_of_eq (measureReal_centered_deviation_eq_of_measure_map_eq
    hF hf hmap W _)).trans hconc

end LargestTypicalDegrees.Concentration
