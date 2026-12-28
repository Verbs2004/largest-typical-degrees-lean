import SturmianDynamics

/-!
# Adjacent hole--particle probability for a mechanical Sturmian law

The canonical law `sturmLaw p` is the pushforward of normalized Haar measure by
the mechanical floor construction.  This file computes its adjacent
hole--particle event directly from that definition.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- An adjacent hole followed by a particle; under the Maya bijection these
are precisely the inversions of hook length one. -/
def adjacentHookEvent : Set (ℤ → ℤ) := {eta | eta 0 = 0 ∧ eta 1 = 1}

lemma measurableSet_adjacentHookEvent : MeasurableSet adjacentHookEvent := by
  exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)

/-- In the open unit interval of phases, the adjacent event is an explicit
half-open interval. -/
theorem mechanical_pair_event_iff {p theta : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta 1 = 1) ↔
      theta ∈ Ico (max 0 (1 - 2 * p)) (1 - p) := by
  have hp_le_one : p ≤ 1 := hp1
  have hfloor : ⌊theta⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨htheta0.le, htheta1⟩
  have hzero : mechanicalReal p theta 0 = 0 ↔ theta < 1 - p := by
    simp only [mechanicalReal, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
      zero_add, hfloor, sub_zero]
    rw [Int.floor_eq_iff]
    norm_num
    constructor
    · rintro ⟨hlo, hhi⟩
      linarith
    · intro h
      exact ⟨by linarith, by linarith⟩
  have hone : mechanicalReal p theta 0 = 0 →
      (mechanicalReal p theta 1 = 1 ↔ max 0 (1 - 2 * p) ≤ theta) := by
    intro h0
    have hptheta : ⌊p + theta⌋ = 0 := by
      have := hzero.mp h0
      simp only [mechanicalReal, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
        zero_add, hfloor, sub_zero] at h0
      exact h0
    simp only [mechanicalReal, Int.cast_one, one_mul, hptheta, sub_zero]
    norm_num only [Int.cast_add, Int.cast_one]
    rw [Int.floor_eq_iff]
    norm_num
    have hupper : 2 * p + theta < 2 := by
      have ht := hzero.mp h0
      linarith [hp_le_one]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨htheta0.le, by linarith⟩
    · rintro ⟨ht, hlo⟩
      exact ⟨by linarith, hupper⟩
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by
      have hmax := (hone h0).mp h1
      exact hmax, hzero.mp h0⟩
  · intro h
    have h0 : mechanicalReal p theta 0 = 0 := hzero.mpr h.2
    exact ⟨h0, (hone h0).mpr h.1⟩

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Lebesgue measure of the adjacent-event phases in the fundamental domain
`(0, 1]`. -/
theorem volume_realAdjacentPhaseEvent {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    volume ({theta : ℝ |
      mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta 1 = 1} ∩
        Ioc 0 1) = ENNReal.ofReal (min p (1 - p)) := by
  have hne0 : ∀ᵐ theta : ℝ ∂volume, theta ≠ 0 := by
    rw [ae_iff]
    simp
  have hne1 : ∀ᵐ theta : ℝ ∂volume, theta ≠ 1 := by
    rw [ae_iff]
    simp
  have hEq : (({theta : ℝ |
      mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta 1 = 1} ∩
        Ioc 0 1) : Set ℝ) =ᵐ[volume]
      (Ico (max 0 (1 - 2 * p)) (1 - p) : Set ℝ) := by
    filter_upwards [hne0, hne1] with theta htheta_ne0 htheta_ne1
    apply propext
    constructor
    · rintro ⟨hpair, htheta0, htheta1⟩
      have hthetalt : theta < 1 := lt_of_le_of_ne htheta1 htheta_ne1
      exact (mechanical_pair_event_iff hp0 hp1 htheta0 hthetalt).mp hpair
    · intro htheta
      have htheta0 : 0 < theta := by
        have hnonneg : 0 ≤ theta := le_trans (le_max_left _ _) htheta.1
        exact lt_of_le_of_ne hnonneg (Ne.symm htheta_ne0)
      have htheta1 : theta < 1 := by
        have hb : 1 - p ≤ 1 := by linarith
        exact lt_of_lt_of_le htheta.2 hb
      have hpair := (mechanical_pair_event_iff hp0 hp1 htheta0 htheta1).mpr htheta
      exact ⟨hpair, htheta0, htheta1.le⟩
  have hid : 1 - p - max 0 (1 - 2 * p) = min p (1 - p) := by
    by_cases h : 2 * p ≤ 1
    · have hmax : max 0 (1 - 2 * p) = 1 - 2 * p := max_eq_right (by linarith)
      have hmin : min p (1 - p) = p := min_eq_left (by linarith)
      rw [hmax, hmin]
      ring
    · have hmax : max 0 (1 - 2 * p) = 0 := max_eq_left (by linarith)
      have hmin : min p (1 - p) = 1 - p := min_eq_right (by linarith)
      rw [hmax, hmin]
      ring
  rw [measure_congr hEq, Real.volume_Ico, hid]

/-- Exact adjacent hole--particle probability under the canonical Sturmian law. -/
theorem sturmLaw_adjacentHookEvent {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sturmLaw p adjacentHookEvent = ENNReal.ofReal (min p (1 - p)) := by
  have hhaar : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  calc
    sturmLaw p adjacentHookEvent =
        AddCircle.haarAddCircle (sturmConfiguration p ⁻¹' adjacentHookEvent) :=
      Measure.map_apply (measurable_sturmConfiguration p) measurableSet_adjacentHookEvent
    _ = volume (sturmConfiguration p ⁻¹' adjacentHookEvent) := by rw [← hhaar]
    _ = volume (QuotientAddGroup.mk ⁻¹' (sturmConfiguration p ⁻¹' adjacentHookEvent) ∩
        Ioc 0 1) := by
      simpa using (AddCircle.add_projection_respects_measure (1 : ℝ) 0
        (measurableSet_adjacentHookEvent.preimage (measurable_sturmConfiguration p)))
    _ = ENNReal.ofReal (min p (1 - p)) := by
      simpa [adjacentHookEvent] using volume_realAdjacentPhaseEvent hp0 hp1

/-- Real-valued form of `sturmLaw_adjacentHookEvent`. -/
theorem sturmLaw_real_adjacentHookEvent {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sturmLaw p).real adjacentHookEvent = min p (1 - p) := by
  rw [measureReal_def, sturmLaw_adjacentHookEvent hp0 hp1,
    ENNReal.toReal_ofReal]
  exact le_min hp0 (by linarith)

end LargestTypicalDegrees
