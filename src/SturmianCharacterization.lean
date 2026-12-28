import SturmianLaw

/-!
# Characterization of Sturmian laws (Lemma 4.4)
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Pointwise Topology ENNReal BigOperators

namespace LargestTypicalDegrees

/-- The event that one interval count takes one of the two adjacent integer
values. -/
def twoValueEvent (p : ℝ) (r : ℤ) (h : ℕ) : Set (ℤ → ℤ) :=
  {eta | (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌊(h : ℝ) * p⌋ ∨
         (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌈(h : ℝ) * p⌉}

lemma measurableSet_twoValueEvent (p : ℝ) (r : ℤ) (h : ℕ) :
    MeasurableSet (twoValueEvent p r h) := by
  have hm : Measurable (fun eta : ℤ → ℤ => ∑ i ∈ Ico r (r + (h : ℤ)), eta i) := by
    fun_prop
  exact (hm (measurableSet_singleton _)).union (hm (measurableSet_singleton _))

lemma ae_of_measure_eq_one {μ : Measure (ℤ → ℤ)} [IsProbabilityMeasure μ]
    {s : Set (ℤ → ℤ)} (hs : MeasurableSet s) (h : μ s = 1) :
    ∀ᵐ eta ∂μ, eta ∈ s :=
  (mem_ae_iff_prob_eq_one hs).2 h

/-- Countable intersection of the interval events. -/
lemma ae_twoValueBalanced_of_measure {μ : Measure (ℤ → ℤ)} [IsProbabilityMeasure μ]
    {p : ℝ}
    (hμ : ∀ (r : ℤ) (h : ℕ), 0 < h → μ (twoValueEvent p r h) = 1) :
    ∀ᵐ eta ∂μ, TwoValueBalanced eta p := by
  unfold TwoValueBalanced
  rw [ae_all_iff]
  intro r
  rw [ae_all_iff]
  intro h
  by_cases hh : 0 < h
  · filter_upwards [ae_of_measure_eq_one (measurableSet_twoValueEvent p r h) (hμ r h hh)]
      with eta heta
    exact fun _ => heta
  · filter_upwards [] with eta
    exact fun hpos => (hh hpos).elim

/-- The countable set of phases at which some cumulative-sum endpoint is an
integer. -/
def sturmExceptionalPhases (p : ℝ) : Set (AddCircle (1 : ℝ)) :=
  Set.range (fun j : ℤ => -((((j : ℝ) * p) : ℝ) : AddCircle (1 : ℝ)))

lemma countable_sturmExceptionalPhases (p : ℝ) :
    (sturmExceptionalPhases p).Countable := Set.countable_range _

lemma measurableSet_sturmExceptionalPhases (p : ℝ) :
    MeasurableSet (sturmExceptionalPhases p) :=
  (countable_sturmExceptionalPhases p).measurableSet

@[simp] lemma coe_fract_unitCircle (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  have hf := Int.fract_add_floor x
  have hz : (((⌊x⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊x⌋, by simp⟩
  apply_fun (fun y : ℝ => (y : AddCircle (1 : ℝ))) at hf
  simpa only [AddCircle.coe_add, hz, add_zero] using hf

/-- An exceptional cumulative-sum endpoint forces the phase into the countable
exceptional set. -/
lemma sturmPhase_mem_exceptionalPhases {eta : ℤ → ℤ} {p : ℝ} {j : ℤ}
    (hj : (j : ℝ) * p + sturmBeta eta p ∈ Set.range Int.cast) :
    sturmPhase p eta ∈ sturmExceptionalPhases p := by
  rcases hj with ⟨z, hz⟩
  refine ⟨j, ?_⟩
  have hβ : sturmBeta eta p = -((j : ℝ) * p) + (z : ℝ) := by
    linarith
  unfold sturmPhase sturmTheta
  rw [coe_fract_unitCircle, hβ]
  have hz0 : (((z : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨z, by simp⟩
  simp only [AddCircle.coe_add, AddCircle.coe_neg, hz0, add_zero]

/-- Away from the exceptional phases, a balanced configuration is recovered
from its phase by the mechanical-word formula. -/
lemma eq_sturmConfiguration_phase {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p)
    (hgood : sturmPhase p eta ∉ sturmExceptionalPhases p) :
    eta = sturmConfiguration p (sturmPhase p eta) := by
  simp only [sturmPhase, sturmConfiguration_coe]
  funext j
  apply balanced_eta_eq_floor_sub_floor hp hb j
  · intro hj
    exact hgood (sturmPhase_mem_exceptionalPhases hj)
  · intro hj
    exact hgood (sturmPhase_mem_exceptionalPhases hj)

/-- **Uniqueness of the Sturmian law at irrational density.**  A
shift-invariant probability measure supported on exactly balanced bilateral
configurations is the Haar pushforward of the mechanical-word map. -/
theorem eq_sturmLaw_of_measurePreserving {μ : Measure (ℤ → ℤ)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : Irrational p)
    (hshift : MeasurePreserving configurationShift μ μ)
    (hb : ∀ᵐ eta ∂μ, TwoValueBalanced eta p) :
    μ = sturmLaw p := by
  have hrot : Measurable (fun theta : AddCircle (1 : ℝ) =>
      (p : AddCircle (1 : ℝ)) + theta) := measurable_const_add _
  have heq : ((fun theta : AddCircle (1 : ℝ) => (p : AddCircle (1 : ℝ)) + theta) ∘
      sturmPhase p) =ᵐ[μ] (sturmPhase p ∘ configurationShift) := by
    filter_upwards [hb] with eta heta
    simp only [comp_apply]
    exact (sturmPhase_shift hp heta).symm
  have hmp : MeasurePreserving (fun theta : AddCircle (1 : ℝ) =>
      (p : AddCircle (1 : ℝ)) + theta)
      (Measure.map (sturmPhase p) μ) (Measure.map (sturmPhase p) μ) := by
    refine ⟨hrot, ?_⟩
    rw [Measure.map_map hrot (measurable_sturmPhase p), Measure.map_congr heq,
      ← Measure.map_map (measurable_sturmPhase p) measurable_configurationShift,
      hshift.map_eq]
  have hhaar : Measure.map (sturmPhase p) μ = AddCircle.haarAddCircle (T := (1 : ℝ)) :=
    @eq_haarAddCircle_of_measurePreserving (1 : ℝ) (by infer_instance)
      (Measure.map (sturmPhase p) μ)
      (Measure.isProbabilityMeasure_map (measurable_sturmPhase p).aemeasurable)
      (p : AddCircle (1 : ℝ)) (addOrderOf_coe_eq_zero hp) hmp
  have hgood : ∀ᵐ eta ∂μ, sturmPhase p eta ∉ sturmExceptionalPhases p := by
    rw [ae_iff]
    simp only [not_not]
    have hE : (Measure.map (sturmPhase p) μ) (sturmExceptionalPhases p) = 0 := by
      rw [hhaar]
      exact (countable_sturmExceptionalPhases p).measure_zero _
    have hpre : μ (sturmPhase p ⁻¹' sturmExceptionalPhases p) = 0 := by
      rw [← Measure.map_apply (measurable_sturmPhase p)
        (measurableSet_sturmExceptionalPhases p)]
      exact hE
    exact hpre
  have hrecover : (fun eta : ℤ → ℤ => eta) =ᵐ[μ]
      (sturmConfiguration p ∘ sturmPhase p) := by
    filter_upwards [hb, hgood] with eta heta hegood
    exact eq_sturmConfiguration_phase hp heta hegood
  calc
    μ = Measure.map (fun eta : ℤ → ℤ => eta) μ := by simp
    _ = Measure.map (sturmConfiguration p ∘ sturmPhase p) μ := Measure.map_congr hrecover
    _ = Measure.map (sturmConfiguration p) (Measure.map (sturmPhase p) μ) :=
      (Measure.map_map (measurable_sturmConfiguration p) (measurable_sturmPhase p)).symm
    _ = sturmLaw p := by rw [hhaar]; rfl

/-- Paper-facing form of Lemma 4.4: the interval events all have probability
one precisely as in equation (4.5), and the law is unique. -/
theorem eq_sturmLaw_of_twoValueEvents {μ : Measure (ℤ → ℤ)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : Irrational p)
    (hshift : MeasurePreserving configurationShift μ μ)
    (hμ : ∀ (r : ℤ) (h : ℕ), 0 < h → μ (twoValueEvent p r h) = 1) :
    μ = sturmLaw p := by
  exact eq_sturmLaw_of_measurePreserving hp hshift
    (ae_twoValueBalanced_of_measure hμ)

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Every interval event has probability one under the canonical Sturmian law. -/
theorem twoValueEvents_sturmLaw {p : ℝ} (hp : Irrational p)
    (r : ℤ) (h : ℕ) (hh : 0 < h) :
    sturmLaw p (twoValueEvent p r h) = 1 := by
  apply (mem_ae_iff_prob_eq_one (measurableSet_twoValueEvent p r h)).1
  filter_upwards [ae_twoValueBalanced_sturmLaw hp] with eta heta
  exact heta r h hh

/-- Exact characterization: shift invariance and the two-value interval events
hold precisely for the canonical Sturmian law. -/
theorem eq_sturmLaw_iff {μ : Measure (ℤ → ℤ)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : Irrational p) :
    μ = sturmLaw p ↔
      MeasurePreserving configurationShift μ μ ∧
        ∀ (r : ℤ) (h : ℕ), 0 < h → μ (twoValueEvent p r h) = 1 := by
  constructor
  · intro h
    subst μ
    exact ⟨measurePreserving_configurationShift_sturmLaw p,
      twoValueEvents_sturmLaw hp⟩
  · rintro ⟨hshift, hμ⟩
    exact eq_sturmLaw_of_twoValueEvents hp hshift hμ

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- At density strictly between zero and one, exact balancedness forces every
coordinate to be binary. -/
lemma eta_eq_zero_or_one_of_twoValueBalanced {eta : ℤ → ℤ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hb : TwoValueBalanced eta p) (j : ℤ) :
    eta j = 0 ∨ eta j = 1 := by
  have h := hb j 1 (by omega)
  norm_num only [Nat.cast_one, one_mul] at h
  have hf : ⌊p⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num [hp0.le, hp1]
  have hc : ⌈p⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    norm_num [hp0, hp1.le]
  rw [hf, hc] at h
  have hset : Finset.Ico j (j + 1) = {j} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hset] at h
  simpa using h

/-- The canonical law at density `0 < p < 1` is supported on binary
configurations, identifying it with the law on `{0,1}^ℤ` in the paper. -/
lemma ae_binary_sturmLaw {p : ℝ} (hp : Irrational p) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ eta ∂sturmLaw p, ∀ j, eta j = 0 ∨ eta j = 1 := by
  filter_upwards [ae_twoValueBalanced_sturmLaw hp] with eta heta
  exact fun j => eta_eq_zero_or_one_of_twoValueBalanced hp0 hp1 heta j

end LargestTypicalDegrees
