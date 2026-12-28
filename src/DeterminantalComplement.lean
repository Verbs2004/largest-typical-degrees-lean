/-
Complementation of finite determinantal configuration laws.

Flipping the membership at a fixed set of sites replaces the corresponding
kernel rows by rows of `1 - K`.  This is BOO's complementation principle,
proved here directly from the accepted mixed-correlation formula.  The final
section applies it to the actual Bessel-window law with the vacuum sites as
the flipped reference set.
-/
import BesselVacuumLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership flip at the sites of `Z`. -/
def flipConfiguration (Z S : Finset ι) : Finset ι := (S \ Z) ∪ (Z \ S)

@[simp] lemma mem_flipConfiguration {Z S : Finset ι} {i : ι} :
    i ∈ flipConfiguration Z S ↔ (i ∈ S ∧ i ∉ Z) ∨ (i ∈ Z ∧ i ∉ S) := by
  simp [flipConfiguration, or_comm]

/-- The kernel after flipping the sites of `Z`: flipped rows are rows of
`1 - K`, while all other rows are unchanged. -/
noncomputable def complementKernel (K : Matrix ι ι ℝ) (Z : Finset ι) : Matrix ι ι ℝ :=
  fun i j => if i ∈ Z then (1 - K) i j else K i j

/-- Required sites before a membership flip. -/
def flipRequired (Z A B : Finset ι) : Finset ι := (A \ Z) ∪ (B ∩ Z)

/-- Avoided sites before a membership flip. -/
def flipAvoided (Z A B : Finset ι) : Finset ι := (B \ Z) ∪ (A ∩ Z)

lemma disjoint_flipRequired_flipAvoided {Z A B : Finset ι} (hAB : Disjoint A B) :
    Disjoint (flipRequired Z A B) (flipAvoided Z A B) := by
  rw [Finset.disjoint_left]
  intro i hiR hiC
  simp only [flipRequired, flipAvoided, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter] at hiR hiC
  have hab : i ∉ A ∨ i ∉ B := by
    by_contra! h
    exact Finset.disjoint_left.mp hAB h.1 h.2
  aesop

/-- Pulling back a mixed cylinder under the membership flip exchanges the
required and avoided sites on `Z`. -/
lemma flipConfiguration_preimage_mixed (Z A B : Finset ι) :
    flipConfiguration Z ⁻¹' {T : Finset ι | A ⊆ T ∧ Disjoint T B} =
      {S : Finset ι | flipRequired Z A B ⊆ S ∧ Disjoint S (flipAvoided Z A B)} := by
  ext S
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hA, hB⟩
    constructor
    · intro i hi
      simp only [flipRequired, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter] at hi
      have hiA : i ∈ A → i ∈ flipConfiguration Z S := fun hi => hA hi
      have hiB : i ∈ flipConfiguration Z S → i ∉ B :=
        fun hi => Finset.disjoint_left.mp hB hi
      simp only [mem_flipConfiguration] at hiA hiB ⊢
      aesop
    · rw [Finset.disjoint_left]
      intro i hiS hiC
      simp only [flipAvoided, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter] at hiC
      have hiA : i ∈ A → i ∈ flipConfiguration Z S := fun hi => hA hi
      have hiB : i ∈ flipConfiguration Z S → i ∉ B :=
        fun hi => Finset.disjoint_left.mp hB hi
      simp only [mem_flipConfiguration] at hiA hiB
      aesop
  · rintro ⟨hR, hC⟩
    rw [Finset.disjoint_left] at hC
    constructor
    · intro i hiA
      by_cases hiZ : i ∈ Z
      · have hiS : i ∉ S := by
          intro hiS
          exact hC hiS (by simp [flipAvoided, hiA, hiZ])
        simp [mem_flipConfiguration, hiZ, hiS]
      · have hiS : i ∈ S := hR (by simp [flipRequired, hiA, hiZ])
        simp [mem_flipConfiguration, hiZ, hiS]
    · rw [Finset.disjoint_left]
      intro i hiT hiB
      by_cases hiZ : i ∈ Z
      · have hiS : i ∈ S := hR (by simp [flipRequired, hiB, hiZ])
        simp [mem_flipConfiguration, hiZ] at hiT
        exact hiT hiS
      · have hiS : i ∈ S := by
          simp [mem_flipConfiguration, hiZ] at hiT
          exact hiT
        exact hC hiS (by simp [flipAvoided, hiB, hiZ])

/-- The mixed-correlation matrix transforms exactly by the required/avoided
exchange on the flipped sites. -/
lemma projectionCorrelationMatrix_complementKernel (K : Matrix ι ι ℝ)
    (Z A B : Finset ι) (hAB : Disjoint A B) :
    projectionCorrelationMatrix K (flipRequired Z A B) (flipAvoided Z A B) =
      projectionCorrelationMatrix (complementKernel K Z) A B := by
  ext i j
  have hab : ¬ (i ∈ A ∧ i ∈ B) := by
    rintro ⟨hiA, hiB⟩
    exact Finset.disjoint_left.mp hAB hiA hiB
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> by_cases hiZ : i ∈ Z <;>
    simp [projectionCorrelationMatrix, complementKernel, flipRequired,
      flipAvoided, Finset.piecewise, hiA, hiB, hiZ, Matrix.one_apply] at hab ⊢

/-- **Complementation principle for finite determinantal laws.** -/
theorem pmfMeasureReal_mixed_flipConfiguration
    (p : PMF (Finset ι)) (K : Matrix ι ι ℝ)
    (hgen : HasProjectionGenerating p K) (Z : Finset ι)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {A B : Finset ι} (hAB : Disjoint A B) :
    (p.map (flipConfiguration Z)).toMeasure.real {T | A ⊆ T ∧ Disjoint T B} =
      (projectionCorrelationMatrix (complementKernel K Z) A B).det := by
  rw [measureReal_def, PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    (Set.toFinite _).measurableSet]
  change p.toMeasure.real (flipConfiguration Z ⁻¹'
    {T : Finset ι | A ⊆ T ∧ Disjoint T B}) = _
  rw [flipConfiguration_preimage_mixed, pmfMeasureReal_mixedConfigurationEvent,
    mixedConfigurationWeight_eq_det hgen _ _
      (disjoint_flipRequired_flipAvoided hAB),
    projectionCorrelationMatrix_complementKernel K Z A B hAB]

/-- Required-site form of the complementation principle. -/
theorem pmfMeasureReal_required_flipConfiguration
    (p : PMF (Finset ι)) (K : Matrix ι ι ℝ)
    (hgen : HasProjectionGenerating p K) (Z : Finset ι)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (A : Finset ι) :
    (p.map (flipConfiguration Z)).toMeasure.real {T | A ⊆ T} =
      principalMinor (complementKernel K Z) A := by
  have h := pmfMeasureReal_mixed_flipConfiguration p K hgen Z
    (A := A) (B := ∅) (Finset.disjoint_empty_right A)
  simp only [Finset.disjoint_empty_right, and_true] at h
  rw [h]
  simpa [projectionCorrelationMatrix, principalMinor] using
    Matrix.det_piecewise_one_eq_submatrix_det (complementKernel K Z) A

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees

open Concentration
open LargestTypicalDegrees.PlancherelMaya

/-- The vacuum-defect form of the actual finite Bessel-window law. -/
noncomputable def besselDefectWindowPMF (I : Finset ℤ) (x : ℝ) : PMF (Finset I) :=
  (besselWindowPMF I x).map (flipConfiguration (vacuumWindow I))

/-- The row-complemented Bessel kernel describes vacuum defects. -/
noncomputable def besselDefectKernel (I : Finset ℤ) (x : ℝ) : Matrix I I ℝ :=
  complementKernel (besselWindowKernel I x) (vacuumWindow I)

/-- Required-defect correlations of the actual Bessel law. -/
theorem pmfMeasureReal_required_besselDefect (I : Finset ℤ) (x : ℝ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    (A : Finset I) :
    (besselDefectWindowPMF I x).toMeasure.real {S | A ⊆ S} =
      principalMinor (besselDefectKernel I x) A :=
  pmfMeasureReal_required_flipConfiguration (besselWindowPMF I x)
    (besselWindowKernel I x) (hasProjectionGenerating_besselWindow I x)
    (vacuumWindow I) A

/-- Mixed required/avoided defect correlations of the actual Bessel law. -/
theorem pmfMeasureReal_mixed_besselDefect (I : Finset ℤ) (x : ℝ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    {A B : Finset I} (hAB : Disjoint A B) :
    (besselDefectWindowPMF I x).toMeasure.real {S | A ⊆ S ∧ Disjoint S B} =
      (projectionCorrelationMatrix (besselDefectKernel I x) A B).det :=
  pmfMeasureReal_mixed_flipConfiguration (besselWindowPMF I x)
    (besselWindowKernel I x) (hasProjectionGenerating_besselWindow I x)
    (vacuumWindow I) hAB

end LargestTypicalDegrees
