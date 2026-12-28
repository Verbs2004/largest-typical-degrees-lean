import GeneralHookProbability
import SturmianHookProbability

/-! Compatibility of the general-lag hook law with the adjacent case. -/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees

@[simp] theorem hookEvent_one : hookEvent 1 = adjacentHookEvent := rfl

@[simp] theorem hookEvent_zero : hookEvent 0 = (∅ : Set (ℤ → ℤ)) := by
  ext eta
  simp only [hookEvent, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h0, h1⟩
  omega

/-- The general-lag density specializes to the removable-corner density. -/
theorem sturmHookDensity_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sturmHookDensity p 1 = min p (1 - p) := by
  have h := sturmLaw_real_hookEvent (p := p) 1 hp0 hp1
  rw [hookEvent_one, sturmLaw_real_adjacentHookEvent hp0 hp1] at h
  exact h.symm

/-- Lag zero has no hole--particle event and hence zero density. -/
theorem sturmHookDensity_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sturmHookDensity p 0 = 0 := by
  have h := sturmLaw_real_hookEvent (p := p) 0 hp0 hp1
  rw [hookEvent_zero] at h
  simpa using h.symm

/-- At density zero the mechanical configuration is identically zero. -/
theorem mechanicalReal_zero (theta : ℝ) : mechanicalReal 0 theta = (fun _ => 0) := by
  funext j
  simp [mechanicalReal]

/-- At density one the mechanical configuration is identically one. -/
theorem mechanicalReal_one (theta : ℝ) : mechanicalReal 1 theta = (fun _ => 1) := by
  funext j
  simp only [mechanicalReal, mul_one]
  have h : (((j + 1 : ℤ) : ℝ) + theta) = ((j : ℝ) + theta) + (1 : ℤ) := by
    push_cast
    ring
  rw [h, Int.floor_add_intCast]
  ring

/-- The density-zero Sturmian law is the point mass at the all-zero word. -/
theorem sturmLaw_zero : sturmLaw 0 = MeasureTheory.Measure.dirac (fun _ => 0) := by
  unfold sturmLaw
  have hfun : sturmConfiguration 0 = (fun _ => (fun _ => 0)) := by
    funext theta
    induction theta using QuotientAddGroup.induction_on with
    | H theta =>
      rw [sturmConfiguration_coe]
      exact mechanicalReal_zero theta
  rw [hfun, MeasureTheory.Measure.map_const]
  simp

/-- The density-one Sturmian law is the point mass at the all-one word. -/
theorem sturmLaw_one : sturmLaw 1 = MeasureTheory.Measure.dirac (fun _ => 1) := by
  unfold sturmLaw
  have hfun : sturmConfiguration 1 = (fun _ => (fun _ => 1)) := by
    funext theta
    induction theta using QuotientAddGroup.induction_on with
    | H theta =>
      rw [sturmConfiguration_coe]
      exact mechanicalReal_one theta
  rw [hfun, MeasureTheory.Measure.map_const]
  simp

end LargestTypicalDegrees
