import SturmianDynamics
import SturmianUniqueness

/-!
# The canonical Sturmian law and its defining properties
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Pointwise Topology ENNReal BigOperators

namespace LargestTypicalDegrees

/-- A bilateral cumulative sum is determined by its value at zero and its
one-step increments. -/
lemma eq_partialSums_of_step {N eta : ℤ → ℤ}
    (h0 : N 0 = partialSums eta 0)
    (hstep : ∀ j, N (j + 1) - N j = eta j) :
    ∀ j, N j = partialSums eta j := by
  intro j
  induction j using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
      have hs := hstep (n : ℤ)
      have he := partialSums_step eta (n : ℤ)
      omega
  | pred n ih =>
      have hs := hstep (-(n : ℤ) - 1)
      have he := partialSums_step eta (-(n : ℤ) - 1)
      have hidx : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
      rw [hidx] at hs he
      omega

/-- Cumulative sums of a mechanical word are translates of the floor. -/
lemma partialSums_sturmConfiguration_coe (p theta : ℝ) (j : ℤ) :
    partialSums (sturmConfiguration p (theta : AddCircle (1 : ℝ))) j =
      ⌊(j : ℝ) * p + theta⌋ - ⌊theta⌋ := by
  rw [sturmConfiguration_coe]
  symm
  exact eq_partialSums_of_step
    (N := fun j : ℤ => ⌊(j : ℝ) * p + theta⌋ - ⌊theta⌋)
    (eta := mechanicalReal p theta) (by simp)
    (by
      intro k
      simp only [mechanicalReal]
      ring) j

/-- The difference of floors after an addition takes only the two adjacent
integer values. -/
lemma floor_add_sub_floor_dichotomy (a b : ℝ) :
    ⌊a + b⌋ - ⌊a⌋ = ⌊b⌋ ∨ ⌊a + b⌋ - ⌊a⌋ = ⌊b⌋ + 1 := by
  have hl := Int.le_floor_add a b
  have hu := Int.le_floor_add_floor a b
  omega

/-- Every mechanical word at irrational density is exactly balanced. -/
lemma twoValueBalanced_sturmConfiguration_coe {p : ℝ} (hp : Irrational p) (theta : ℝ) :
    TwoValueBalanced (sturmConfiguration p (theta : AddCircle (1 : ℝ))) p := by
  intro r h hh
  have hsum := sum_Ico_eq_partialSums_diff
    (sturmConfiguration p (theta : AddCircle (1 : ℝ))) r h
  rw [hsum, partialSums_sturmConfiguration_coe, partialSums_sturmConfiguration_coe]
  have harg : (((r + (h : ℤ) : ℤ) : ℝ) * p + theta) =
      ((r : ℝ) * p + theta) + (h : ℝ) * p := by
    push_cast
    ring
  rw [harg]
  have hd := floor_add_sub_floor_dichotomy ((r : ℝ) * p + theta) ((h : ℝ) * p)
  have hne : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hnint : (h : ℝ) * p ∉ Set.range Int.cast := by
    intro hy
    rcases hy with ⟨z, hz⟩
    exact irrational_mul_intCast_ne_intCast hp hne z hz.symm
  have hceil : ⌈(h : ℝ) * p⌉ = ⌊(h : ℝ) * p⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).2 hnint
  rcases hd with hd | hd
  · left
    omega
  · right
    omega

/-- The balanced set is measurable in the product space. -/
lemma measurableSet_twoValueBalanced (p : ℝ) :
    MeasurableSet {eta : ℤ → ℤ | TwoValueBalanced eta p} := by
  have heq : {eta : ℤ → ℤ | TwoValueBalanced eta p} =
      ⋂ (r : ℤ), ⋂ (h : ℕ), ⋂ (_ : 0 < h),
        ({eta : ℤ → ℤ | (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌊(h : ℝ) * p⌋} ∪
         {eta : ℤ → ℤ | (∑ i ∈ Ico r (r + (h : ℤ)), eta i) = ⌈(h : ℝ) * p⌉}) := by
    ext eta
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
    rfl
  rw [heq]
  refine MeasurableSet.iInter (fun r => MeasurableSet.iInter (fun h =>
    MeasurableSet.iInter (fun _ => ?_)))
  have hm : Measurable (fun eta : ℤ → ℤ => ∑ i ∈ Ico r (r + (h : ℤ)), eta i) := by
    fun_prop
  exact (hm (measurableSet_singleton _)).union (hm (measurableSet_singleton _))

/-- The canonical law is supported on balanced configurations. -/
lemma ae_twoValueBalanced_sturmLaw {p : ℝ} (hp : Irrational p) :
    ∀ᵐ eta ∂sturmLaw p, TwoValueBalanced eta p := by
  rw [sturmLaw, ae_map_iff (measurable_sturmConfiguration p).aemeasurable
    (measurableSet_twoValueBalanced p)]
  filter_upwards [] with theta
  obtain ⟨theta, rfl⟩ := QuotientAddGroup.mk_surjective theta
  exact twoValueBalanced_sturmConfiguration_coe hp theta

/-- Mechanical configurations are equivariant for the shift and circle
rotation, including at all endpoint phases. -/
lemma configurationShift_sturmConfiguration (p : ℝ) (theta : AddCircle (1 : ℝ)) :
    configurationShift (sturmConfiguration p theta) =
      sturmConfiguration p ((p : AddCircle (1 : ℝ)) + theta) := by
  obtain ⟨theta, rfl⟩ := QuotientAddGroup.mk_surjective theta
  rw [← AddCircle.coe_add]
  simp only [sturmConfiguration_coe]
  funext j
  simp only [configurationShift_apply, mechanicalReal]
  congr 1 <;> push_cast <;> ring

/-- The canonical Sturmian law is shift invariant. -/
theorem measurePreserving_configurationShift_sturmLaw (p : ℝ) :
    MeasurePreserving configurationShift (sturmLaw p) (sturmLaw p) := by
  refine ⟨measurable_configurationShift, ?_⟩
  unfold sturmLaw
  rw [Measure.map_map measurable_configurationShift (measurable_sturmConfiguration p)]
  have heq : configurationShift ∘ sturmConfiguration p =
      sturmConfiguration p ∘ (fun theta : AddCircle (1 : ℝ) =>
        (p : AddCircle (1 : ℝ)) + theta) := by
    funext theta
    exact configurationShift_sturmConfiguration p theta
  rw [heq, ← Measure.map_map (measurable_sturmConfiguration p) (measurable_const_add _),
    (measurePreserving_add_left (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (p : AddCircle (1 : ℝ))).map_eq]

lemma volume_addCircle_one_singleton (x : AddCircle (1 : ℝ)) :
    (volume : Measure (AddCircle (1 : ℝ))) {x} = 0 := by
  have h := AddCircle.closedBall_ae_eq_ball (T := (1 : ℝ)) (x := x) (ε := 0)
  rw [Metric.closedBall_zero, Metric.ball_zero] at h
  simpa using measure_congr h

lemma haarAddCircle_one_singleton (x : AddCircle (1 : ℝ)) :
    AddCircle.haarAddCircle (T := (1 : ℝ)) {x} = 0 := by
  have hv : (volume : Measure (AddCircle (1 : ℝ))) =
      AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  rw [← hv]
  exact volume_addCircle_one_singleton x

instance : NullSingletonClass (AddCircle.haarAddCircle (T := (1 : ℝ))) where
  measure_singleton := haarAddCircle_one_singleton

/-- An irrational real number induces an infinite-order rotation of the unit
circle. -/
lemma addOrderOf_coe_eq_zero {p : ℝ} (hp : Irrational p) :
    addOrderOf (p : AddCircle (1 : ℝ)) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff]
  simpa using hp

end LargestTypicalDegrees
