import GlobalCumulativeBridge
import Discrepancy

/-!
# Lag-one residual through exterior vacuum defects

At lag one, residuals vanish throughout the strict arcsine bulk.  Every other
nonzero residual is an exterior vacuum defect, giving an explicit bound by
twice the exterior defect count.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **Lag-one residual-window energy is at most twice the exterior defect
count.** -/
theorem residualWindowEnergy_one_le_two_exterior
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) :
    residualWindowEnergy μ.card 1 (eta μ) (smoothedArcsine t) ≤
      2 * (exteriorVacuumDefectCount μ (arcsineBoundary t) : ℝ) := by
  classical
  let R := arcsineBoundary t
  let L := leftExteriorVacuumDefects μ R
  let Q := rightExteriorVacuumDefects μ R
  let E := L ∪ Q
  have hRcast : (R : ℤ) = ⌈2 * t⌉ := cast_arcsineBoundary ht
  have hLQ : Disjoint L Q := by
    apply Finset.disjoint_left.mpr
    intro a haL haQ
    simp only [L, leftExteriorVacuumDefects, mem_filter, mem_Ico] at haL
    simp only [Q, rightExteriorVacuumDefects, mem_filter, mem_Ico] at haQ
    omega
  have hEsub : E ⊆ supportBox μ.card := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · simp only [L, leftExteriorVacuumDefects, mem_filter, mem_Ico, siteBox,
        supportBox, mem_Icc] at ha ⊢
      omega
    · simp only [Q, rightExteriorVacuumDefects, mem_filter, mem_Ico, siteBox,
        supportBox, mem_Icc] at ha ⊢
      omega
  have hpoint (a : ℤ) (ha : a ∈ supportBox μ.card) :
      roundingResidual (integerWindowCount (eta μ) a 1)
        (referenceWindowMean (smoothedArcsine t) a 1) ≤ if a ∈ E then (2 : ℝ) else 0 := by
    have hcount : integerWindowCount (eta μ) a 1 = eta μ a := by
      unfold integerWindowCount
      have hset : Finset.Ico a (a + 1) = {a} := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      norm_num only [Nat.cast_one]
      rw [hset]
      simp
    have hmean : referenceWindowMean (smoothedArcsine t) a 1 = smoothedArcsine t a := by
      unfold referenceWindowMean intervalSum
      have hset : Finset.Ico a (a + 1) = {a} := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      norm_num only [Nat.cast_one]
      rw [hset]
      simp
    rw [hcount, hmean]
    by_cases haE : a ∈ E
    · rw [if_pos haE]
      apply roundingResidual_le_two_of_abs_sub_le_one
      have heta := eta_eq_zero_or_one μ a
      have hp0 := smoothedArcsine_nonneg t a
      have hp1 := smoothedArcsine_le_one t a
      rw [abs_le]
      rcases heta with he | he <;> simp [he] <;> constructor <;> linarith
    · rw [if_neg haE]
      by_contra hr
      apply haE
      by_cases hbulk : -⌈2 * t⌉ ≤ a ∧ a < ⌈2 * t⌉
      · exfalso
        have hm := smoothedArcsine_mem_Ioo_of_bulk ht hbulk
        apply hr
        apply le_of_eq
        apply roundingResidual_eq_zero_of_mem_floor_ceil
        have hfloor : ⌊smoothedArcsine t a⌋ = 0 := by
          apply Int.floor_eq_iff.mpr
          constructor <;> norm_num [hm.1.le, hm.2]
        have hceil : ⌈smoothedArcsine t a⌉ = 1 := by
          apply Int.ceil_eq_iff.mpr
          constructor <;> norm_num [hm.1, hm.2.le]
        rcases eta_eq_zero_or_one μ a with he | he
        · exact Or.inl (by rw [he, hfloor])
        · exact Or.inr (by rw [he, hceil])
      · have hout : a < -⌈2 * t⌉ ∨ ⌈2 * t⌉ ≤ a := by omega
        rcases hout with hleft | hright
        · have hvac : vacuum a = 1 := by
            simp [vacuum, show a < 0 by omega]
          have heta0 : eta μ a = 0 := by
            rcases eta_eq_zero_or_one μ a with he | he
            · exact he
            · exfalso
              apply hr
              have hrho := smoothedArcsine_eq_one_of_lt_neg_ceil ht hleft
              norm_num [he, hrho, roundingResidual]
          apply Finset.mem_union_left
          simp only [L, leftExteriorVacuumDefects, mem_filter, mem_Ico]
          refine ⟨⟨?_, ?_⟩, heta0⟩
          · simp only [supportBox, mem_Icc] at ha
            omega
          · rw [hRcast]
            omega
        · have hvac : vacuum a = 0 := by
            simp [vacuum, show ¬a < 0 by omega]
          have heta1 : eta μ a = 1 := by
            rcases eta_eq_zero_or_one μ a with he | he
            · exfalso
              apply hr
              have hrho := smoothedArcsine_eq_zero_of_ceil_le ht hright
              norm_num [he, hrho, roundingResidual]
            · exact he
          apply Finset.mem_union_right
          simp only [Q, rightExteriorVacuumDefects, mem_filter, mem_Ico]
          refine ⟨⟨?_, ?_⟩, heta1⟩
          · rw [hRcast]
            exact hright
          · simp only [supportBox, mem_Icc] at ha
            omega
  unfold residualWindowEnergy
  have hstart : startBox μ.card 1 = supportBox μ.card := by
    ext a
    simp [startBox, supportBox]
  rw [hstart]
  change (∑ a ∈ supportBox μ.card, roundingResidual (integerWindowCount (eta μ) a 1)
      (referenceWindowMean (smoothedArcsine t) a 1)) ≤ _
  calc
    _ ≤ ∑ a ∈ supportBox μ.card, if a ∈ E then (2 : ℝ) else 0 := by
      exact Finset.sum_le_sum hpoint
    _ = 2 * (E.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hEsub]
      simp
      ring
    _ = 2 * (exteriorVacuumDefectCount μ R : ℝ) := by
      rw [Finset.card_union_of_disjoint hLQ]
      unfold exteriorVacuumDefectCount
      push_cast
      ring

end LargestTypicalDegrees
