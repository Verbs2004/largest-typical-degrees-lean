import SturmianDynamics
import Mathlib.Algebra.Order.Round

/-!
# Hole--particle probabilities of arbitrary lag for mechanical Sturmian laws

This file computes the probability of a hole at site `0` followed by a particle
at site `k`.  These are precisely the Maya inversions of hook length `k`.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Distance from a real number to the nearest integer, with ties resolved by
`Int.round`. -/
noncomputable def integerDist (x : ℝ) : ℝ := |x - round x|

/-- A hole at site zero and a particle at site `k`. -/
def hookEvent (k : ℕ) : Set (ℤ → ℤ) := {eta | eta 0 = 0 ∧ eta (k : ℤ) = 1}

lemma measurableSet_hookEvent (k : ℕ) : MeasurableSet (hookEvent k) := by
  exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply (k : ℤ)) measurable_const)

/-- The paper's local hook density, before integration over the arcsine
profile. -/
noncomputable def sturmHookDensity (p : ℝ) (k : ℕ) : ℝ :=
  min (min p (1 - p)) (integerDist ((k : ℝ) * p))

lemma mechanical_zero_eq_zero_iff {p theta : ℝ} (hp0 : 0 ≤ p)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    mechanicalReal p theta 0 = 0 ↔ theta < 1 - p := by
  have hfloor : ⌊theta⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨htheta0.le, htheta1⟩
  simp only [mechanicalReal, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
    zero_add, hfloor, sub_zero]
  rw [Int.floor_eq_iff]
  norm_num
  constructor
  · rintro ⟨hlo, hhi⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- Remove the integer part of `k*p` from the two floors occurring in a
mechanical configuration. -/
lemma mechanicalReal_cast_eq_floor_fract (p theta : ℝ) (k : ℕ) :
    mechanicalReal p theta (k : ℤ) =
      ⌊Int.fract ((k : ℝ) * p) + p + theta⌋ -
        ⌊Int.fract ((k : ℝ) * p) + theta⌋ := by
  have hkp : (k : ℝ) * p + p + theta =
      (Int.fract ((k : ℝ) * p) + p + theta) + (⌊(k : ℝ) * p⌋ : ℤ) := by
    linarith [Int.floor_add_fract ((k : ℝ) * p)]
  have hk0 : (k : ℝ) * p + theta =
      (Int.fract ((k : ℝ) * p) + theta) + (⌊(k : ℝ) * p⌋ : ℤ) := by
    linarith [Int.floor_add_fract ((k : ℝ) * p)]
  simp only [mechanicalReal, Int.cast_natCast, Int.cast_add, Int.cast_one,
    ]
  rw [show ((k : ℝ) + 1) * p + theta = (k : ℝ) * p + p + theta by ring,
    hkp, hk0, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- In the open unit interval of phases, the lag-`k` hook event is one explicit
half-open interval.  No irrationality or positivity assumption on `k*p` is
needed. -/
theorem mechanical_hookEvent_iff {p theta : ℝ} (k : ℕ) (hp0 : 0 ≤ p)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta (k : ℤ) = 1) ↔
      theta ∈ Ico (max 0 (1 - p - Int.fract ((k : ℝ) * p)))
        (min (1 - p) (1 - Int.fract ((k : ℝ) * p))) := by
  have hzero := mechanical_zero_eq_zero_iff hp0 htheta0 htheta1
  have hq0 : 0 ≤ Int.fract ((k : ℝ) * p) := Int.fract_nonneg _
  have hq1 : Int.fract ((k : ℝ) * p) < 1 := Int.fract_lt_one _
  constructor
  · rintro ⟨h0, hk⟩
    have htp : theta < 1 - p := hzero.mp h0
    rw [mechanicalReal_cast_eq_floor_fract] at hk
    have hbase : Int.fract ((k : ℝ) * p) + theta < 1 := by
      by_contra! hbase
      have hfloor1 : ⌊Int.fract ((k : ℝ) * p) + theta⌋ = 1 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨hbase, by linarith⟩
      rw [hfloor1] at hk
      have hfloor2 : ⌊Int.fract ((k : ℝ) * p) + p + theta⌋ = 2 := by omega
      have hl := (Int.floor_eq_iff.mp hfloor2).1
      norm_num at hl
      linarith
    have hfloor0 : ⌊Int.fract ((k : ℝ) * p) + theta⌋ = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, hbase⟩
    rw [hfloor0] at hk
    have hfloor1 : ⌊Int.fract ((k : ℝ) * p) + p + theta⌋ = 1 := by omega
    have hl := (Int.floor_eq_iff.mp hfloor1).1
    norm_num at hl
    exact ⟨max_le htheta0.le (by linarith), lt_min htp (by linarith)⟩
  · intro htheta
    have htp : theta < 1 - p :=
      lt_of_lt_of_le htheta.2 (min_le_left _ _)
    have hbase : Int.fract ((k : ℝ) * p) + theta < 1 := by
      have ht := lt_of_lt_of_le htheta.2 (min_le_right _ _)
      linarith
    have hl : 1 - p - Int.fract ((k : ℝ) * p) ≤ theta :=
      le_trans (le_max_right _ _) htheta.1
    refine ⟨hzero.mpr htp, ?_⟩
    rw [mechanicalReal_cast_eq_floor_fract]
    have hfloor0 : ⌊Int.fract ((k : ℝ) * p) + theta⌋ = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, hbase⟩
    have hfloor1 : ⌊Int.fract ((k : ℝ) * p) + p + theta⌋ = 1 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩
    rw [hfloor0, hfloor1]
    norm_num

/-- The exact length of the phase interval. -/
lemma hookPhaseInterval_length {p q : ℝ} :
    min (1 - p) (1 - q) - max 0 (1 - p - q) =
      min (min p (1 - p)) (min q (1 - q)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Lebesgue measure of the lag-`k` hook phases in `(0,1]`. -/
theorem volume_realHookPhaseEvent {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) :
    volume ({theta : ℝ |
      mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta (k : ℤ) = 1} ∩
        Ioc 0 1) = ENNReal.ofReal (sturmHookDensity p k) := by
  have hne0 : ∀ᵐ theta : ℝ ∂volume, theta ≠ 0 := by
    rw [ae_iff]
    simp
  have hne1 : ∀ᵐ theta : ℝ ∂volume, theta ≠ 1 := by
    rw [ae_iff]
    simp
  have hEq : (({theta : ℝ |
      mechanicalReal p theta 0 = 0 ∧ mechanicalReal p theta (k : ℤ) = 1} ∩
        Ioc 0 1) : Set ℝ) =ᵐ[volume]
      (Ico (max 0 (1 - p - Int.fract ((k : ℝ) * p)))
        (min (1 - p) (1 - Int.fract ((k : ℝ) * p))) : Set ℝ) := by
    filter_upwards [hne0, hne1] with theta htheta_ne0 htheta_ne1
    apply propext
    constructor
    · rintro ⟨hpair, htheta0, htheta1⟩
      have hthetalt : theta < 1 := lt_of_le_of_ne htheta1 htheta_ne1
      exact (mechanical_hookEvent_iff k hp0 htheta0 hthetalt).mp hpair
    · intro htheta
      have htheta0 : 0 < theta := by
        have hnonneg : 0 ≤ theta := le_trans (le_max_left _ _) htheta.1
        exact lt_of_le_of_ne hnonneg (Ne.symm htheta_ne0)
      have htheta1 : theta < 1 := by
        have hb : min (1 - p) (1 - Int.fract ((k : ℝ) * p)) ≤ 1 := by
          have hq0 := Int.fract_nonneg ((k : ℝ) * p)
          have hp : 1 - p ≤ 1 := by linarith
          exact (min_le_left _ _).trans hp
        exact lt_of_lt_of_le htheta.2 hb
      have hpair := (mechanical_hookEvent_iff k hp0 htheta0 htheta1).mpr htheta
      exact ⟨hpair, htheta0, htheta1.le⟩
  rw [measure_congr hEq, Real.volume_Ico]
  congr 1
  simp only [sturmHookDensity, integerDist, abs_sub_round_eq_min]
  exact hookPhaseInterval_length

/-- Exact lag-`k` hole--particle probability under the canonical Sturmian law. -/
theorem sturmLaw_hookEvent {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) :
    sturmLaw p (hookEvent k) = ENNReal.ofReal (sturmHookDensity p k) := by
  have hhaar : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  calc
    sturmLaw p (hookEvent k) =
        AddCircle.haarAddCircle (sturmConfiguration p ⁻¹' hookEvent k) :=
      Measure.map_apply (measurable_sturmConfiguration p) (measurableSet_hookEvent k)
    _ = volume (sturmConfiguration p ⁻¹' hookEvent k) := by rw [← hhaar]
    _ = volume (QuotientAddGroup.mk ⁻¹' (sturmConfiguration p ⁻¹' hookEvent k) ∩
        Ioc 0 1) := by
      simpa using (AddCircle.add_projection_respects_measure (1 : ℝ) 0
        ((measurableSet_hookEvent k).preimage (measurable_sturmConfiguration p)))
    _ = ENNReal.ofReal (sturmHookDensity p k) := by
      simpa [hookEvent] using volume_realHookPhaseEvent k hp0

/-- Real-valued form of `sturmLaw_hookEvent`. -/
theorem sturmLaw_real_hookEvent {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sturmLaw p).real (hookEvent k) = sturmHookDensity p k := by
  rw [measureReal_def, sturmLaw_hookEvent k hp0, ENNReal.toReal_ofReal]
  exact le_min (le_min hp0 (by linarith)) (abs_nonneg _)

end LargestTypicalDegrees
