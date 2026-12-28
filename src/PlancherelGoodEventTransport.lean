/-
Transport of the Bessel all-interval good event to actual ranked Maya diagrams.

The proof is deterministic before the last probability section.  Arbitrary
intervals are clipped to the symmetric support box; after clipping, the start
and length lie in the finite family used by `BesselAllIntervalGoodEvent`.
-/
import BesselIntervalCentering
import GoodEventMeanTransfer
import PaperBesselFiniteDimensionalLaws

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

/-- The uniform additive projection/arcsine centering allowance. -/
noncomputable def besselArcsineCenteringAllowance : ℝ :=
  2 * ((152 / 3 : ℝ) / Real.pi)

lemma besselArcsineCenteringAllowance_pos :
    0 < besselArcsineCenteringAllowance := by
  unfold besselArcsineCenteringAllowance
  positivity

lemma besselAllIntervalGoodEvent_radius_nonneg (A : ℤ) {L : ℕ} (hL : 1 ≤ L)
    (x : ℝ) {r : ℝ} {η : ℤ → Bool}
    (hgood : BesselAllIntervalGoodEvent A L x r η) : 0 ≤ r := by
  have hA : A ∈ Finset.Ico A (A + (L : ℤ)) := by
    simp only [Finset.mem_Ico, le_refl, true_and]
    have hLint : (0 : ℤ) < (L : ℤ) := by exact_mod_cast (show 0 < L by omega)
    omega
  have h := hgood A hA 0 (by omega)
  have hdev : besselIntervalDeviation x (Finset.Ico A (A + ((0 : ℕ) : ℤ))) η = 0 := by
    have hJ : Finset.Ico A (A + ((0 : ℕ) : ℤ)) = ∅ := by simp
    rw [hJ]
    simp [besselIntervalDeviation, localCount]
  rw [hdev] at h
  simpa using h

/-- The Boolean particle count on a finite interval is the Maya integer count. -/
theorem besselIntervalDeviation_mayaBool (t : ℝ) (μ : YoungDiagram)
    (J : Finset ℤ) :
    besselIntervalDeviation (2 * t) J (mayaBool μ) =
      (∑ i ∈ J, (eta μ i : ℝ)) - ∑ i ∈ J, besselProjectionX i i (2 * t) := by
  unfold besselIntervalDeviation localCount restrictBool
  change ((∑ j : J, (mayaBool μ j.1).toNat : ℕ) : ℝ) -
    (∑ i ∈ J, besselProjectionX i i (2 * t)) = _
  have hsum : (∑ j : J, (mayaBool μ j.1).toNat) =
      ∑ i ∈ J, (mayaBool μ i).toNat :=
    Finset.sum_coe_sort J (fun i => (mayaBool μ i).toNat)
  rw [hsum, Nat.cast_sum]
  apply congrArg (fun z : ℝ => z - ∑ i ∈ J, besselProjectionX i i (2 * t))
  apply Finset.sum_congr rfl
  intro i hi
  rw [eta_eq_mayaBool_toNat]
  simp

/-- The arcsine-centered Maya interval differs from the BOO-centered interval
by exactly the projection/arcsine mean defect. -/
theorem intervalSum_mayaPerturbation_eq_besselDeviation_add (t : ℝ)
    (μ : YoungDiagram) (a : ℤ) (h : ℕ) :
    intervalSum (mayaPerturbation μ (smoothedArcsine t)) a h =
      besselIntervalDeviation (2 * t) (Finset.Ico a (a + (h : ℤ))) (mayaBool μ) +
      ∑ i ∈ Finset.Ico a (a + (h : ℤ)),
        (besselProjectionX i i (2 * t) - smoothedArcsine t i) := by
  rw [besselIntervalDeviation_mayaBool]
  change intervalSum (fun i => (eta μ i : ℝ) - smoothedArcsine t i) a h = _
  rw [intervalSum_integer_sub_reference]
  unfold integerWindowCount referenceWindowMean intervalSum
  rw [Int.cast_sum, Finset.sum_sub_distrib]
  ring

/-- Every interval sum on the support box is controlled by a Bessel interval
from the finite family with start in `[-N,N]` and length at most `2*N+1`. -/
theorem abs_windowSum_mayaPerturbation_le_of_besselGood
    {t : ℝ} (ht : 1 ≤ t) (μ : YoungDiagram) (N : ℕ) {r : ℝ}
    (hgood : BesselAllIntervalGoodEvent (-(N : ℤ)) (2 * N + 1) (2 * t) r
      (mayaBool μ)) (a : ℤ) (h : ℕ) :
    |∑ i ∈ supportBox N,
      if i ∈ Finset.Ico a (a + (h : ℤ)) then
        mayaPerturbation μ (smoothedArcsine t) i else 0| ≤
      r + besselArcsineCenteringAllowance := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  let a' := max a (-(N : ℤ))
  let b' := min (a + (h : ℤ)) ((N : ℤ) + 1)
  have hr : 0 ≤ r := besselAllIntervalGoodEvent_radius_nonneg
    (-(N : ℤ)) (by omega) (2 * t) hgood
  have hR : 0 ≤ r + besselArcsineCenteringAllowance :=
    add_nonneg hr besselArcsineCenteringAllowance_pos.le
  by_cases hab : b' ≤ a'
  · have hempty : (supportBox N).filter
        (fun i => i ∈ Finset.Ico a (a + (h : ℤ))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      simp only [supportBox, Finset.mem_Icc] at hi'
      have hia := (Finset.mem_Ico.mp hi'.2).1
      have hib := (Finset.mem_Ico.mp hi'.2).2
      dsimp [a', b'] at hab
      omega
    rw [← Finset.sum_filter, hempty]
    simpa using hR
  · have hab' : a' < b' := lt_of_not_ge hab
    let k : ℕ := (b' - a').toNat
    have hk : a' + (k : ℤ) = b' := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have ha'mem : a' ∈ Finset.Ico (-(N : ℤ))
        (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) := by
      simp only [Finset.mem_Ico]
      constructor
      · dsimp [a']
        omega
      · dsimp [a', b'] at hab' ⊢
        push_cast
        omega
    have hkL : k ≤ 2 * N + 1 := by
      have hkeq : (k : ℤ) = b' - a' := by
        dsimp [k]
        rw [Int.toNat_of_nonneg (by omega)]
      have hkR : (k : ℤ) ≤ ((2 * N + 1 : ℕ) : ℤ) := by
        rw [hkeq]
        dsimp [a', b']
        push_cast
        omega
      exact_mod_cast hkR
    have hclip : (supportBox N).filter
        (fun i => i ∈ Finset.Ico a (a + (h : ℤ))) =
        Finset.Ico a' (a' + (k : ℤ)) := by
      rw [hk]
      ext i
      simp only [Finset.mem_filter, supportBox, Finset.mem_Icc, Finset.mem_Ico]
      dsimp [a', b']
      omega
    have hb := hgood a' ha'mem k hkL
    rw [← Finset.sum_filter, hclip]
    change |intervalSum x a' k| ≤ r + besselArcsineCenteringAllowance
    rw [intervalSum_mayaPerturbation_eq_besselDeviation_add]
    have hc := abs_sum_besselProjectionX_sub_smoothedArcsine_Ico_le ht a' k
    change |besselIntervalDeviation (2 * t) (Finset.Ico a' (a' + (k : ℤ)))
      (mayaBool μ)| ≤ r at hb
    change |∑ i ∈ Finset.Ico a' (a' + (k : ℤ)),
      (besselProjectionX i i (2 * t) - smoothedArcsine t i)| ≤
        besselArcsineCenteringAllowance at hc
    calc
      |besselIntervalDeviation (2 * t) (Finset.Ico a' (a' + (k : ℤ)))
          (mayaBool μ) +
        ∑ i ∈ Finset.Ico a' (a' + (k : ℤ)),
          (besselProjectionX i i (2 * t) - smoothedArcsine t i)| ≤
        |besselIntervalDeviation (2 * t) (Finset.Ico a' (a' + (k : ℤ)))
          (mayaBool μ)| +
        |∑ i ∈ Finset.Ico a' (a' + (k : ℤ)),
          (besselProjectionX i i (2 * t) - smoothedArcsine t i)| := abs_add_le _ _
      _ ≤ r + besselArcsineCenteringAllowance := add_le_add hb hc

/-- **Exact deterministic Bessel-to-Maya good-event implication.** -/
theorem mayaWindowGood_of_besselAllIntervalGood {t : ℝ} (ht : 1 ≤ t)
    (μ : YoungDiagram) (N : ℕ) {r : ℝ}
    (hgood : BesselAllIntervalGoodEvent (-(N : ℤ)) (2 * N + 1) (2 * t) r
      (mayaBool μ)) :
    MayaWindowGood (t := t) μ N (r + besselArcsineCenteringAllowance) := by
  intro a h
  exact abs_windowSum_mayaPerturbation_le_of_besselGood ht μ N hgood a h

/-- The same implication on the actual Maya image of a ranked diagram. -/
theorem ranked_mayaWindowGood_of_besselAllIntervalGood {t : ℝ} (ht : 1 ≤ t)
    (N : ℕ) {r : ℝ} (Λ : AllYoungDiagrams)
    (hgood : allMaya Λ ∈ BesselAllIntervalGoodEvent
      (-(N : ℤ)) (2 * N + 1) (2 * t) r) :
    MayaWindowGood (t := t) Λ.2.1 N (r + besselArcsineCenteringAllowance) := by
  exact mayaWindowGood_of_besselAllIntervalGood ht Λ.2.1 N hgood

end LargestTypicalDegrees.Concentration
