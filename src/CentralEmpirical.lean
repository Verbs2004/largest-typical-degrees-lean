import CentralEventLimit
import EmpiricalLaw

/-!
# Concrete empirical laws on symmetric integer windows
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

/-- The integer sample `[-R,R)`. -/
def centralSample (R : ℕ) : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)

lemma centralSample_nonempty {R : ℕ} (hR : 0 < R) : (centralSample R).Nonempty := by
  refine ⟨0, ?_⟩
  simp only [centralSample, Finset.mem_Ico]
  omega

lemma centralSample_card (R : ℕ) : (centralSample R).card = 2 * R := by
  simp only [centralSample, Int.card_Ico]
  omega

/-- Position clamped to the compact observation interval. -/
noncomputable def centralPosition (C : ℝ) [Fact (0 < C)] (t : ℝ) (a : ℤ) : LocalPosition C :=
  Set.projIcc (-C) C (by linarith [Fact.out (p := (0 : ℝ) < C)]) ((a : ℝ) / t)

/-- The joint position/configuration observation at an integer site. -/
noncomputable def centralObservation (C : ℝ) [Fact (0 < C)] (t : ℝ)
    (η : ℤ → ℤ) (a : ℤ) : LocalPosition C × BinaryConfiguration :=
  (centralPosition C t a, binaryTranslate a (etaToBinary η))

/-- The empirical law on `[-R,R)`. -/
noncomputable def centralEmpiricalLaw (C : ℝ) [Fact (0 < C)]
    (η : ℤ → ℤ) (R : ℕ) (t : ℝ) (hR : 0 < R) :
    ProbabilityMeasure (LocalPosition C × BinaryConfiguration) := by
  letI : Nonempty (centralSample R) := Finset.nonempty_coe_sort.mpr (centralSample_nonempty hR)
  exact empiricalLaw (fun a : centralSample R => centralObservation C t η a)

lemma centralPosition_of_mem {C : ℝ} [Fact (0 < C)] {t : ℝ} {a : ℤ}
    (ha : |(a : ℝ) / t| ≤ C) :
    centralPosition C t a = ⟨(a : ℝ) / t, abs_le.mp ha⟩ := by
  apply Set.projIcc_of_mem

lemma centralObservation_of_mem {C : ℝ} [Fact (0 < C)] {t : ℝ} {η : ℤ → ℤ} {a : ℤ}
    (ha : |(a : ℝ) / t| ≤ C) :
    centralObservation C t η a =
      (⟨(a : ℝ) / t, abs_le.mp ha⟩, binaryTranslate a (etaToBinary η)) := by
  rw [centralObservation, centralPosition_of_mem ha]

lemma integral_centralEmpiricalLaw {C : ℝ} [Fact (0 < C)]
    (η : ℤ → ℤ) (R : ℕ) (t : ℝ) (hR : 0 < R)
    {g : LocalPosition C × BinaryConfiguration → ℝ} (hg : StronglyMeasurable g) :
    (∫ z, g z ∂(centralEmpiricalLaw C η R t hR : Measure _)) =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R, g (centralObservation C t η a) := by
  letI : Nonempty (centralSample R) := Finset.nonempty_coe_sort.mpr (centralSample_nonempty hR)
  rw [centralEmpiricalLaw, integral_empiricalLaw]
  have hcard : Nat.card (centralSample R) = 2 * R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, centralSample_card]
  rw [hcard]
  push_cast
  rw [(Finset.sum_subtype (centralSample R) (fun _ => Iff.rfl)
    (fun a => g (centralObservation C t η a))).symm]
  exact hg

/-- Reindexing the shifted sum over a symmetric interval leaves exactly two
endpoint terms. -/
lemma sum_centralSample_shift (R : ℕ) (F : ℤ → ℝ) :
    (∑ a ∈ centralSample R, F (a + 1)) =
      (∑ a ∈ centralSample R, F a) + F R - F (-(R : ℤ)) := by
  have hshift : (∑ a ∈ centralSample R, F (a + 1)) =
      ∑ a ∈ Finset.Ico (-(R : ℤ) + 1) ((R : ℤ) + 1), F a := by
    simpa only [centralSample] using Finset.sum_Ico_add' F (-(R : ℤ)) (R : ℤ) 1
  rw [hshift]
  have htop : (∑ a ∈ Finset.Ico (-(R : ℤ)) ((R : ℤ) + 1), F a) =
      (∑ a ∈ centralSample R, F a) + F R := by
    exact (Finset.sum_Ico_add_eq_sum_Ico_add_one
      (show -(R : ℤ) ≤ (R : ℤ) by omega) F).symm
  have hbot : (∑ a ∈ Finset.Ico (-(R : ℤ)) ((R : ℤ) + 1), F a) =
      F (-(R : ℤ)) + ∑ a ∈ Finset.Ico (-(R : ℤ) + 1) ((R : ℤ) + 1), F a := by
    have hset : Finset.Ico (-(R : ℤ)) ((R : ℤ) + 1) =
        insert (-(R : ℤ)) (Finset.Ico (-(R : ℤ) + 1) ((R : ℤ) + 1)) := by
      symm
      simpa only [Order.succ_eq_add_one] using
        (Finset.insert_Ico_succ_left_eq_Ico (show -(R : ℤ) < (R : ℤ) + 1 by omega))
    rw [hset, Finset.sum_insert (by simp)]
  rw [htop] at hbot
  linarith

@[simp] lemma binaryShift_binaryTranslate (a : ℤ) (ω : BinaryConfiguration) :
    binaryShift (binaryTranslate a ω) = binaryTranslate (a + 1) ω := by
  funext j
  simp only [binaryShift, binaryTranslate]
  congr 1
  ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

noncomputable instance centralBinaryPseudoMetric : PseudoMetricSpace BinaryConfiguration :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric _

lemma dist_localBinaryShift_centralObservation {C : ℝ} [Fact (0 < C)]
    {t : ℝ} {η : ℤ → ℤ} {a : ℤ}
    (ha : |(a : ℝ) / t| ≤ C) (ha₁ : |((a + 1 : ℤ) : ℝ) / t| ≤ C) (ht : t ≠ 0) :
    dist (localBinaryShift (centralObservation C t η a))
      (centralObservation C t η (a + 1)) = |(1 : ℝ) / t| := by
  rw [centralObservation_of_mem ha, centralObservation_of_mem ha₁]
  simp only [Int.cast_add, Int.cast_one, localBinaryShift, Prod.map_apply, id_eq, binaryShift_binaryTranslate,
    Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, dist_self, max_eq_left_iff,
    abs_nonneg]
  have hdiff : (a : ℝ) / t - ((a : ℝ) + 1) / t = -(1 : ℝ) / t := by
    field_simp [ht]
    ring
  rw [hdiff, neg_div, abs_neg, max_eq_left (abs_nonneg _)]

end LargestTypicalDegrees
