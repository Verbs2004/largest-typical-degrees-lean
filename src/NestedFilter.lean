/- Nested finite PMF conditioning, in the exact measure-normalization form. -/
import CNACovering

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase12

variable {α : Type*} [Fintype α] [DecidableEq α]

local instance nestedFilterMeasurableSpace : MeasurableSpace α := ⊤
local instance nestedFilterMeasurableSingletonClass : MeasurableSingletonClass α :=
  ⟨fun _ => by trivial⟩

lemma pmf_filter_filter (p : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) (F : Set α)
    (hF : ∃ a ∈ F, a ∈ (p.filter E hE).support)
    (hEF : ∃ a ∈ E ∩ F, a ∈ p.support) :
    (p.filter E hE).filter F hF = p.filter (E ∩ F) hEF := by
  apply PMF.toMeasure_injective
  apply Measure.ext
  intro t _ht
  rw [Phase10.toMeasure_filter_apply, Phase10.toMeasure_filter_apply,
    Phase10.toMeasure_filter_apply, Phase10.toMeasure_filter_apply]
  have hmE0 : p.toMeasure E ≠ 0 := by
    obtain ⟨a, haE, hpa⟩ := hE
    intro hm
    have hd := (PMF.toMeasure_apply_eq_zero_iff p (by trivial)).mp hm
    exact (Set.disjoint_left.mp hd hpa) haE
  have hmEtop : p.toMeasure E ≠ ∞ := measure_ne_top _ _
  have hinv : (p.toMeasure (F ∩ E) * (p.toMeasure E)⁻¹)⁻¹ =
      p.toMeasure E * (p.toMeasure (F ∩ E))⁻¹ := by
    rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hmE0))
      (Or.inl (measure_ne_top _ _))]
    simp only [inv_inv]
    ac_rfl
  rw [hinv]
  have hcancel : (p.toMeasure E)⁻¹ * p.toMeasure E = 1 :=
    ENNReal.inv_mul_cancel hmE0 hmEtop
  have hinterF : F ∩ E = E ∩ F := Set.inter_comm _ _
  rw [hinterF]
  calc
    p.toMeasure (t ∩ F ∩ E) * (p.toMeasure E)⁻¹ *
        (p.toMeasure E * (p.toMeasure (E ∩ F))⁻¹) =
      p.toMeasure (t ∩ F ∩ E) *
        ((p.toMeasure E)⁻¹ * p.toMeasure E) * (p.toMeasure (E ∩ F))⁻¹ := by
          ac_rfl
    _ = p.toMeasure (t ∩ F ∩ E) * (p.toMeasure (E ∩ F))⁻¹ := by
      rw [hcancel, mul_one]
    _ = p.toMeasure (t ∩ (E ∩ F)) * (p.toMeasure (E ∩ F))⁻¹ := by
      congr 2
      ext a
      simp only [Set.mem_inter_iff]
      tauto

end LargestTypicalDegrees.Concentration.Phase12
