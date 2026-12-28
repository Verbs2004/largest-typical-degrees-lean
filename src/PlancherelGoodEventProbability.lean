/-
Probability transport and exact bad-event decomposition for ranked Maya diagrams.

The BOO full-law equality transports only events already identified
set-theoretically.  Side lengths and rank are kept as separate terms.  The
exterior event uses the paper's asymmetric box `[-N,N)`, whose vacuum support
implies exactly the two side-length bounds needed by `RankedGoodEvent`.
-/
import PlancherelGoodEventTransport

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

local instance instTransportAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instTransportAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

lemma measurable_besselIntervalDeviation (x : ℝ) (J : Finset ℤ) :
    Measurable (besselIntervalDeviation x J) := by
  apply Measurable.sub
  · exact (Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp
      ((measurable_localCount J).comp (measurable_restrictBool J))
  · exact measurable_const

lemma measurableSet_besselAllIntervalGoodEvent (A : ℤ) (L : ℕ) (x r : ℝ) :
    MeasurableSet (BesselAllIntervalGoodEvent A L x r) := by
  have hbad : MeasurableSet (BesselAllIntervalGoodEvent A L x r)ᶜ := by
    rw [besselAllIntervalGoodEvent_bad_eq]
    apply Finset.measurableSet_biUnion
    intro a ha
    apply Finset.measurableSet_biUnion
    intro h hh
    exact measurableSet_lt measurable_const (measurable_besselIntervalDeviation x _).abs
  simpa only [compl_compl] using hbad.compl

/-- Full-law transport of an arbitrary measurable Boolean-configuration event. -/
theorem measureReal_allMaya_preimage (t : ℝ≥0) (s : Set (ℤ → Bool))
    (hs : MeasurableSet s) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (allMaya ⁻¹' s) =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure.real s := by
  have hmap : Measure.map allMaya (poissonizedPlancherelPMF (t ^ 2)).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
    calc
      Measure.map allMaya (poissonizedPlancherelPMF (t ^ 2)).toMeasure =
          (paperPlancherelMayaPMF t).toMeasure := by
        rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
        rfl
      _ = (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
        paperPlancherelMaya_toMeasure t
  rw [← hmap, map_measureReal_apply Measurable.of_discrete hs]

/-- The ranked exceptional set for just the Maya-window condition. -/
def MayaWindowBadAt (t : ℝ) (N : ℕ) (R : ℝ) : Set AllYoungDiagrams :=
  {Λ | ¬ MayaWindowGood (t := t) Λ.2.1 N R}

/-- **Actual Plancherel window-bad probability from the Bessel union bound.** -/
theorem measureReal_mayaWindowBadAt_le (t : ℝ≥0) (ht : 27 ≤ (t : ℝ))
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (MayaWindowBadAt (t : ℝ) N (r + besselArcsineCenteringAllowance)) ≤
    (((2 * N + 1) * ((2 * N + 1) + 1) : ℕ) : ℝ) *
      (2 * Real.exp (-r ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst *
          (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) + 1)) + r)))) := by
  let A : ℤ := -(N : ℤ)
  let L : ℕ := 2 * N + 1
  let B := BesselAllIntervalGoodEvent A L (2 * (t : ℝ)) r
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  have hsub : MayaWindowBadAt (t : ℝ) N (r + besselArcsineCenteringAllowance) ⊆
      allMaya ⁻¹' Bᶜ := by
    intro Λ hΛ
    change ¬ MayaWindowGood (t := (t : ℝ)) Λ.2.1 N
      (r + besselArcsineCenteringAllowance) at hΛ
    change allMaya Λ ∈ Bᶜ
    intro hg
    apply hΛ
    apply ranked_mayaWindowGood_of_besselAllIntervalGood (by linarith) N Λ
    exact hg
  calc
    μ.real (MayaWindowBadAt (t : ℝ) N (r + besselArcsineCenteringAllowance)) ≤
        μ.real (allMaya ⁻¹' Bᶜ) := measureReal_mono hsub (measure_ne_top _ _)
    _ = (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure.real Bᶜ :=
      measureReal_allMaya_preimage t Bᶜ (measurableSet_besselAllIntervalGoodEvent A L _ _).compl
    _ ≤ ((L * (L + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-r ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log ((L : ℝ) + 1)) + r)))) :=
      measureReal_besselAllIntervalGoodEvent_compl_le ht A (by omega) hr
    _ = (((2 * N + 1) * ((2 * N + 1) + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-r ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) + 1)) + r)))) := by
      rfl

/-- The paper's asymmetric exterior box `[-N,N)`. -/
noncomputable def paperSupportBox (N : ℕ) : Finset ℤ :=
  Finset.Ico (-(N : ℤ)) (N : ℤ)

/-- Vacuum agrees with the configuration at every site outside the paper box. -/
def PaperExteriorGood (N : ℕ) : Set (ℤ → Bool) :=
  {η | ∀ i ∉ paperSupportBox N, η i = vacuumBool i}

lemma paperExteriorGood_bad_eq (N : ℕ) :
    (PaperExteriorGood N)ᶜ = ⋃ i : ℤ,
      (if i ∉ paperSupportBox N then {η | η i ≠ vacuumBool i} else ∅) := by
  ext η
  simp only [PaperExteriorGood, Set.mem_compl_iff, Set.mem_setOf_eq,
    Set.mem_iUnion]
  constructor
  · intro h
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact ⟨i, by simp [hi, hne]⟩
  · rintro ⟨i, hi⟩
    by_cases hbox : i ∉ paperSupportBox N
    · simp only [hbox, if_pos, Set.mem_setOf_eq] at hi
      intro hgood
      exact hi (hgood i hbox)
    · simp [hbox] at hi

lemma measurableSet_paperExteriorGood (N : ℕ) :
    MeasurableSet (PaperExteriorGood N) := by
  have hbad : MeasurableSet (PaperExteriorGood N)ᶜ := by
    rw [paperExteriorGood_bad_eq]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ∉ paperSupportBox N
    · simp only [hi, if_pos]
      have hm : MeasurableSet {η : ℤ → Bool | η i = vacuumBool i} :=
        (measurableSet_singleton (vacuumBool i)).preimage (measurable_pi_apply i)
      have heq : {η : ℤ → Bool | η i ≠ vacuumBool i} =
          {η : ℤ → Bool | η i = vacuumBool i}ᶜ := by
        ext η
        simp
      rw [heq]
      exact hm.compl
    · simp [hi]
  simpa only [compl_compl] using hbad.compl

/-- Exterior vacuum support gives the exact two side-length bounds. -/
theorem sideLengths_le_of_paperExteriorGood {N : ℕ} (μ : YoungDiagram)
    (hgood : mayaBool μ ∈ PaperExteriorGood N) :
    μ.rowLen 0 ≤ N ∧ μ.colLen 0 ≤ N := by
  constructor
  · by_contra hrow
    have hrow' : N < μ.rowLen 0 := Nat.lt_of_not_ge hrow
    let i : ℤ := (μ.rowLen 0 : ℤ) - 1
    have hp : particle μ i := ⟨0, by rfl⟩
    have hi : i ∉ paperSupportBox N := by
      simp only [paperSupportBox, Finset.mem_Ico, not_and_or, not_le]
      right
      apply not_lt.mpr
      dsimp [i]
      have hr : (N : ℤ) < (μ.rowLen 0 : ℤ) := by exact_mod_cast hrow'
      omega
    have hv := hgood i hi
    simp only [mayaBool, vacuumBool, hp, decide_true] at hv
    have hi0 : ¬ i < 0 := by
      dsimp [i]
      have : (0 : ℤ) ≤ (μ.rowLen 0 : ℤ) := by positivity
      omega
    simp [hi0] at hv
  · by_contra hcol
    have hcol' : N < μ.colLen 0 := Nat.lt_of_not_ge hcol
    let i : ℤ := -(μ.colLen 0 : ℤ)
    have hcell : (0, 0) ∈ μ := by
      rw [μ.mem_iff_lt_colLen]
      omega
    have hh : hole μ i := by
      have h := (cellPair_mem μ hcell).2.2
      simpa only [i, cellPair, gamma, Nat.cast_zero, zero_sub] using h
    have hi : i ∉ paperSupportBox N := by
      simp only [paperSupportBox, Finset.mem_Ico, not_and_or, not_le]
      left
      dsimp [i]
      have hc : (N : ℤ) < (μ.colLen 0 : ℤ) := by exact_mod_cast hcol'
      omega
    have hv := hgood i hi
    have hnp : ¬ particle μ i := hh
    simp only [mayaBool, vacuumBool, hnp, decide_false] at hv
    have hi0 : i < 0 := by
      dsimp [i]
      have : (0 : ℤ) < (μ.colLen 0 : ℤ) := by exact_mod_cast (show 0 < μ.colLen 0 by omega)
      omega
    simp [hi0] at hv

/-- The geometric part of the ranked good event, including its rank cutoff. -/
def RankedGeometryGood (t : ℝ) : Set AllYoungDiagrams :=
  {Λ | Λ.2.1.rowLen 0 ≤ goodEventRadius t ∧
    Λ.2.1.colLen 0 ≤ goodEventRadius t ∧ goodEventRadius t ≤ Λ.2.1.card}

/-- The actual low-rank exceptional set at the good-event cutoff. -/
def RankedLowRankAt (t : ℝ) : Set AllYoungDiagrams :=
  {Λ | Λ.2.1.card < goodEventRadius t}

lemma rankedGoodEvent_compl_subset (t R : ℝ) :
    (RankedGoodEvent t R)ᶜ ⊆
      MayaWindowBadAt t (goodEventRadius t) R ∪
      (allMaya ⁻¹' (PaperExteriorGood (goodEventRadius t))ᶜ) ∪
      RankedLowRankAt t := by
  intro Λ hΛ
  by_cases hrank : Λ ∈ RankedLowRankAt t
  · exact Or.inr hrank
  by_cases hext : allMaya Λ ∈ (PaperExteriorGood (goodEventRadius t))ᶜ
  · exact Or.inl (Or.inr hext)
  · apply Or.inl
    apply Or.inl
    change ¬ MayaWindowGood (t := t) Λ.2.1 (goodEventRadius t) R
    intro hwin
    apply hΛ
    have hsides : Λ.2.1.rowLen 0 ≤ goodEventRadius t ∧
        Λ.2.1.colLen 0 ≤ goodEventRadius t := by
      apply sideLengths_le_of_paperExteriorGood
      change allMaya Λ ∈ PaperExteriorGood (goodEventRadius t)
      exact of_not_not hext
    have hcard : goodEventRadius t ≤ Λ.2.1.card := by
      exact Nat.le_of_not_gt hrank
    exact ⟨hsides.1, hsides.2, hcard, hwin⟩

/-- Nonnegative one-site Bessel defect probabilities. -/
lemma besselDefectProbability_nonneg (x : ℝ) (i : ℤ) :
    0 ≤ besselDefectProbability x i := by
  unfold besselDefectProbability
  by_cases hi : i < 0
  · rw [if_pos hi]
    exact sub_nonneg.mpr (besselProjectionX_diag_mem_Icc' i x).2
  · rw [if_neg hi]
    exact (besselProjectionX_diag_mem_Icc' i x).1

/-- The restricted exterior-defect series is summable. -/
def paperExteriorDefect (N : ℕ) (x : ℝ) (i : ℤ) : ℝ :=
  if i ∉ paperSupportBox N then besselDefectProbability x i else 0

lemma summable_paperExteriorDefect (N : ℕ) (x : ℝ) :
    Summable (paperExteriorDefect N x) := by
  apply Summable.of_nonneg_of_le
    (f := besselDefectProbability x) (g := paperExteriorDefect N x)
  · intro i
    unfold paperExteriorDefect
    by_cases hi : i ∉ paperSupportBox N
    · simp [hi, besselDefectProbability_nonneg]
    · simp [hi]
  · intro i
    unfold paperExteriorDefect
    by_cases hi : i ∉ paperSupportBox N
    · simp [hi]
    · simp [hi, besselDefectProbability_nonneg]
  · exact summable_besselDefectProbability x

/-- A real-valued countable union bound, assuming real summability of the
individual masses. -/
theorem measureReal_iUnion_le_tsum_real {ι : Type*} [Countable ι]
    {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] (s : ι → Set (ℤ → Bool))
    (hreal : Summable (fun i => μ.real (s i))) :
    μ.real (⋃ i, s i) ≤ ∑' i, μ.real (s i) := by
  have heq : (∑' i, μ (s i)) = ENNReal.ofReal (∑' i, μ.real (s i)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => measureReal_nonneg) hreal]
    apply tsum_congr
    intro i
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (s i))).symm
  change (μ (⋃ i, s i)).toReal ≤ ∑' i, μ.real (s i)
  calc
    (μ (⋃ i, s i)).toReal ≤ (∑' i, μ (s i)).toReal :=
      ENNReal.toReal_mono (by rw [heq]; simp) (measure_iUnion_le s)
    _ = ∑' i, μ.real (s i) := by
      rw [heq, ENNReal.toReal_ofReal (tsum_nonneg (fun i => measureReal_nonneg))]

/-- **Exact exterior probability bound by the restricted Bessel defect series.** -/
theorem measureReal_paperExteriorGood_compl_le (N : ℕ) (x : ℝ) :
    (besselInfiniteVolumeMeasure x).toMeasure.real (PaperExteriorGood N)ᶜ ≤
      ∑' i : ℤ, paperExteriorDefect N x i := by
  let μ := (besselInfiniteVolumeMeasure x).toMeasure
  let s : ℤ → Set (ℤ → Bool) := fun i =>
    if i ∉ paperSupportBox N then {η | η i ≠ vacuumBool i} else ∅
  have hmass (i : ℤ) : μ.real (s i) = paperExteriorDefect N x i := by
    by_cases hi : i ∉ paperSupportBox N
    · simp only [s, hi, if_pos, paperExteriorDefect]
      exact besselInfinite_defect x i
    · dsimp [s, paperExteriorDefect]
      rw [if_neg hi, if_neg hi, measureReal_empty]
  have hreal : Summable (fun i => μ.real (s i)) := by
    apply (summable_paperExteriorDefect N x).congr
    intro i
    exact (hmass i).symm
  rw [paperExteriorGood_bad_eq]
  calc
    μ.real (⋃ i, s i) ≤ ∑' i, μ.real (s i) := measureReal_iUnion_le_tsum_real s hreal
    _ = ∑' i : ℤ, paperExteriorDefect N x i := by simp_rw [hmass]

/-- **Full ranked-good bad probability, with only exterior and low-rank mass
left explicit.** -/
theorem measureReal_rankedGoodEvent_compl_le (t : ℝ≥0) (ht : 27 ≤ (t : ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ) (r + besselArcsineCenteringAllowance))ᶜ ≤
    (((2 * goodEventRadius (t : ℝ) + 1) *
        ((2 * goodEventRadius (t : ℝ) + 1) + 1) : ℕ) : ℝ) *
      (2 * Real.exp (-r ^ 2 /
        (2 * (2 * besselArbitraryCrossingConst *
          (1 + Real.log (((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) + 1)) + r)))) +
    (∑' i : ℤ, paperExteriorDefect (goodEventRadius (t : ℝ)) (2 * (t : ℝ)) i) +
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (RankedLowRankAt (t : ℝ)) := by
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  let W := MayaWindowBadAt (t : ℝ) (goodEventRadius (t : ℝ))
    (r + besselArcsineCenteringAllowance)
  let E := allMaya ⁻¹' (PaperExteriorGood (goodEventRadius (t : ℝ)))ᶜ
  let Q := RankedLowRankAt (t : ℝ)
  have hW := measureReal_mayaWindowBadAt_le t ht (goodEventRadius (t : ℝ)) hr
  have hE : μ.real E ≤ ∑' i : ℤ,
      paperExteriorDefect (goodEventRadius (t : ℝ)) (2 * (t : ℝ)) i := by
    rw [measureReal_allMaya_preimage t _
      (measurableSet_paperExteriorGood _).compl]
    exact measureReal_paperExteriorGood_compl_le _ _
  calc
    μ.real (RankedGoodEvent (t : ℝ) (r + besselArcsineCenteringAllowance))ᶜ ≤
        μ.real (W ∪ E ∪ Q) := measureReal_mono (rankedGoodEvent_compl_subset _ _)
          (measure_ne_top _ _)
    _ ≤ μ.real W + μ.real E + μ.real Q := by
      exact (measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ (((2 * goodEventRadius (t : ℝ) + 1) *
          ((2 * goodEventRadius (t : ℝ) + 1) + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-r ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log (((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) + 1)) + r)))) +
      (∑' i : ℤ, paperExteriorDefect (goodEventRadius (t : ℝ)) (2 * (t : ℝ)) i) +
      μ.real Q := by
        exact add_le_add (add_le_add hW hE) le_rfl

end LargestTypicalDegrees.Concentration
