import PairMinor
import Mathlib.Analysis.Normed.Group.Tannery


open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset MeasureTheory Filter Set ProbabilityTheory
namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

/-- The real coordinate of a finite configuration. -/
def configCoord {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset ι) : ℝ :=
  if i ∈ S then 1 else 0

lemma configCoord_eq_indicator {ι : Type*} [DecidableEq ι] (i : ι) :
    configCoord i = {S : Finset ι | {i} ⊆ S}.indicator 1 := by
  funext S
  by_cases hi : i ∈ S <;> simp [configCoord, hi]

lemma integral_configCoord (I : Finset ℤ) (x : ℝ) (i : I) :
    (∫ S, configCoord i S ∂(besselWindowPMF I x).toMeasure) =
      besselWindowKernel I x i i := by
  rw [configCoord_eq_indicator, integral_indicator_one (by measurability)]
  rw [pmfMeasureReal_required_besselWindow]
  simp [principalMinor_singleton, besselWindowKernel]

lemma configCoord_mul_configCoord_eq_indicator {ι : Type*} [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    (fun S => configCoord i S * configCoord j S) =
      {S : Finset ι | {i, j} ⊆ S}.indicator 1 := by
  funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Set.indicator_apply, configCoord, hi, hj, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

lemma integral_configCoord_mul_configCoord_of_ne (I : Finset ℤ) (x : ℝ)
    {i j : I} (hij : i ≠ j) :
    (∫ S, configCoord i S * configCoord j S ∂(besselWindowPMF I x).toMeasure) =
      besselWindowKernel I x i i * besselWindowKernel I x j j -
        besselWindowKernel I x i j * besselWindowKernel I x j i := by
  rw [configCoord_mul_configCoord_eq_indicator hij,
    integral_indicator_one (by measurability), pmfMeasureReal_required_besselWindow]
  exact principalMinor_pair _ hij

lemma integral_configCoord_mul_configCoord_self (I : Finset ℤ) (x : ℝ) (i : I) :
    (∫ S, configCoord i S * configCoord i S ∂(besselWindowPMF I x).toMeasure) =
      besselWindowKernel I x i i := by
  have hfun : (fun S => configCoord i S * configCoord i S) = configCoord i := by
    funext S
    by_cases hi : i ∈ S <;> simp [configCoord, hi]
  rw [hfun]
  exact integral_configCoord I x i

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

/-- The vacuum coordinate as a real number. -/
def vacuumReal (i : ℤ) : ℝ := if i < 0 then 1 else 0

/-- A finite configuration's signed difference from vacuum at one site. -/
def configChargeTerm {I : Finset ℤ} (i : I) (S : Finset I) : ℝ :=
  configCoord i S - vacuumReal i.1

/-- The charge in a finite configuration window. -/
def configCharge (I : Finset ℤ) (S : Finset I) : ℝ :=
  ∑ i : I, configChargeTerm i S

lemma integrable_configChargeTerm (I : Finset ℤ) (x : ℝ) (i : I) :
    Integrable (configChargeTerm i) (besselWindowPMF I x).toMeasure :=
  Integrable.of_finite

lemma integral_configChargeTerm (I : Finset ℤ) (x : ℝ) (i : I) :
    (∫ S, configChargeTerm i S ∂(besselWindowPMF I x).toMeasure) =
      besselWindowKernel I x i i - vacuumReal i.1 := by
  unfold configChargeTerm
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_configCoord, integral_const, probReal_univ, one_smul]

lemma covariance_configChargeTerm_eq_coord (I : Finset ℤ) (x : ℝ) (i j : I) :
    covariance (configChargeTerm i) (configChargeTerm j)
        (besselWindowPMF I x).toMeasure =
      covariance (configCoord i) (configCoord j)
        (besselWindowPMF I x).toMeasure := by
  unfold configChargeTerm
  rw [covariance_sub_const_left Integrable.of_finite,
    covariance_sub_const_right Integrable.of_finite]

lemma memLp_configCoord (I : Finset ℤ) (x : ℝ) (i : I) :
    MemLp (configCoord i) 2 (besselWindowPMF I x).toMeasure := by
  apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with S
  by_cases hi : i ∈ S <;> simp [configCoord, hi]

lemma covariance_configCoord (I : Finset ℤ) (x : ℝ) (i j : I) :
    covariance (configCoord i) (configCoord j)
        (besselWindowPMF I x).toMeasure =
      if i = j then besselWindowKernel I x i i * (1 - besselWindowKernel I x i i)
      else -besselWindowKernel I x i j * besselWindowKernel I x j i := by
  by_cases hij : i = j
  · subst j
    rw [covariance_eq_sub (memLp_configCoord I x i) (memLp_configCoord I x i)]
    change (∫ S, configCoord i S * configCoord i S ∂(besselWindowPMF I x).toMeasure) -
      (∫ S, configCoord i S ∂(besselWindowPMF I x).toMeasure) *
        (∫ S, configCoord i S ∂(besselWindowPMF I x).toMeasure) = _
    rw [integral_configCoord_mul_configCoord_self, integral_configCoord]
    simp
    ring
  · rw [covariance_eq_sub (memLp_configCoord I x i) (memLp_configCoord I x j)]
    change (∫ S, configCoord i S * configCoord j S ∂(besselWindowPMF I x).toMeasure) -
      (∫ S, configCoord i S ∂(besselWindowPMF I x).toMeasure) *
        (∫ S, configCoord j S ∂(besselWindowPMF I x).toMeasure) = _
    rw [integral_configCoord_mul_configCoord_of_ne I x hij,
      integral_configCoord, integral_configCoord]
    simp [hij]

lemma covariance_configChargeTerm (I : Finset ℤ) (x : ℝ) (i j : I) :
    covariance (configChargeTerm i) (configChargeTerm j)
        (besselWindowPMF I x).toMeasure =
      if i = j then besselWindowKernel I x i i * (1 - besselWindowKernel I x i i)
      else -besselWindowKernel I x i j * besselWindowKernel I x j i := by
  rw [covariance_configChargeTerm_eq_coord, covariance_configCoord]

lemma integral_configCharge (I : Finset ℤ) (x : ℝ) :
    (∫ S, configCharge I S ∂(besselWindowPMF I x).toMeasure) =
      ∑ i : I, (besselWindowKernel I x i i - vacuumReal i.1) := by
  unfold configCharge
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_configChargeTerm I x i
  · intro i hi
    exact integrable_configChargeTerm I x i

lemma variance_configCharge (I : Finset ℤ) (x : ℝ) :
    variance (configCharge I) (besselWindowPMF I x).toMeasure =
      (∑ i : I, besselWindowKernel I x i i) -
        ∑ i : I, ∑ j : I, besselWindowKernel I x i j * besselWindowKernel I x j i := by
  have hmem (i : I) : MemLp (configChargeTerm i) 2
      (besselWindowPMF I x).toMeasure := by
    apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2
    filter_upwards [] with S
    have hc : ‖configCoord i S‖ ≤ 1 := by
      by_cases hi : i ∈ S <;> simp [configCoord, hi]
    have hv : ‖vacuumReal i.1‖ ≤ 1 := by
      by_cases hi : (i : ℤ) < 0 <;> simp [vacuumReal, hi]
    exact (norm_sub_le _ _).trans (by linarith)
  have hvar := variance_sum (μ := (besselWindowPMF I x).toMeasure) hmem
  have hfun : configCharge I = ∑ i, configChargeTerm i := by
    funext S
    simp [configCharge, Finset.sum_apply]
  rw [hfun, hvar]
  simp_rw [covariance_configChargeTerm]
  have hrow (i : I) :
      (∑ j : I, if i = j then besselWindowKernel I x i i *
          (1 - besselWindowKernel I x i i)
        else -besselWindowKernel I x i j * besselWindowKernel I x j i) =
        besselWindowKernel I x i i -
          ∑ j : I, besselWindowKernel I x i j * besselWindowKernel I x j i := by
    calc
      _ = ∑ j : I, (besselWindowKernel I x i i *
            (if i = j then (1 : ℝ) else 0) -
          besselWindowKernel I x i j * besselWindowKernel I x j i) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i = j
        · subst j
          simp
          ring
        · simp [hij]
      _ = besselWindowKernel I x i i *
            (∑ j : I, if i = j then (1 : ℝ) else 0) -
          ∑ j : I, besselWindowKernel I x i j * besselWindowKernel I x j i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by simp
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib]

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

/-- The symmetric paired window `[-N, N-1]`. -/
def chargeBox (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)

lemma tendsto_chargeBox : Tendsto chargeBox atTop atTop := by
  unfold chargeBox
  have hpair : Tendsto (fun N : ℕ => (-(N : ℤ), (N : ℤ) - 1))
      atTop (atBot ×ˢ atTop) :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).prodMk
      (by simpa [sub_eq_add_neg] using
        (Filter.tendsto_atTop_add_const_right atTop (-1 : ℤ)
          (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop)))
  convert Finset.tendsto_Icc_atBot_prod_atTop.comp hpair using 1 <;> rfl

/-- Reflection exchanging the two halves of `chargeBox`. -/
def reflectSite (i : ℤ) : ℤ := -i - 1

lemma reflectSite_involutive : Function.Involutive reflectSite := by
  intro i
  dsimp [reflectSite]
  ring

lemma reflectSite_ne (i : ℤ) : reflectSite i ≠ i := by
  intro h
  have h' : (2 : ℤ) * i = -1 := by
    dsimp [reflectSite] at h
    omega
  omega

lemma reflectSite_mem_chargeBox {N : ℕ} {i : ℤ} (hi : i ∈ chargeBox N) :
    reflectSite i ∈ chargeBox N := by
  rw [chargeBox, Finset.mem_Icc] at hi ⊢
  dsimp [reflectSite]
  omega

/-- Expected signed charge at one site under the Bessel kernel. -/
def meanCharge (x : ℝ) (i : ℤ) : ℝ := besselProjectionX i i x - vacuumReal i

lemma meanCharge_reflect (x : ℝ) (i : ℤ) :
    meanCharge x (reflectSite i) = -meanCharge x i := by
  cases i with
  | ofNat n =>
      have hr : reflectSite (Int.ofNat n) = Int.negSucc n := by
        simp [reflectSite, Int.negSucc_eq]
        ring
      rw [hr]
      have h := one_sub_besselProjectionX_negSucc n x
      change besselProjectionX (Int.negSucc n) (Int.negSucc n) x -
        vacuumReal (Int.negSucc n) =
          -(besselProjectionX (n : ℤ) (n : ℤ) x - vacuumReal (n : ℤ))
      rw [show vacuumReal (Int.negSucc n) = 1 by
          simp [vacuumReal, Int.negSucc_lt_zero],
        show vacuumReal (n : ℤ) = 0 by simp [vacuumReal]]
      linarith
  | negSucc n =>
      have hr : reflectSite (Int.negSucc n) = Int.ofNat n := by
        simp [reflectSite, Int.negSucc_eq]
      rw [hr]
      have h := one_sub_besselProjectionX_negSucc n x
      change besselProjectionX (n : ℤ) (n : ℤ) x - vacuumReal (n : ℤ) =
        -(besselProjectionX (Int.negSucc n) (Int.negSucc n) x -
          vacuumReal (Int.negSucc n))
      rw [show vacuumReal (Int.negSucc n) = 1 by
          simp [vacuumReal, Int.negSucc_lt_zero],
        show vacuumReal (n : ℤ) = 0 by simp [vacuumReal]]
      linarith

lemma sum_meanCharge_zero (x : ℝ) (N : ℕ) :
    (∑ i ∈ chargeBox N, meanCharge x i) = 0 := by
  apply Finset.sum_involution (s := chargeBox N) (f := meanCharge x)
    (fun i hi => reflectSite i)
  · intro i hi
    rw [meanCharge_reflect]
    ring
  · intro i hi hne
    exact reflectSite_ne i
  · intro i hi
    exact reflectSite_mem_chargeBox hi
  · intro i hi
    exact reflectSite_involutive i

/-- Boolean charge on a finite coordinate window. -/
def boolCharge (I : Finset ℤ) (f : I → Bool) : ℝ :=
  ∑ i : I, (((f i).toNat : ℝ) - vacuumReal i.1)

lemma boolCharge_comp_configurationToLocalBool (I : Finset ℤ) (S : Finset I) :
    boolCharge I (configurationToLocalBool I S) = configCharge I S := by
  unfold boolCharge configCharge configChargeTerm configCoord
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i ∈ S <;> simp [configurationToLocalBool, h]

lemma integral_boolCharge_besselLocal (I : Finset ℤ) (x : ℝ) :
    (∫ f, boolCharge I f ∂besselFiniteDimensionalLaws x I) =
      ∫ S, configCharge I S ∂(besselWindowPMF I x).toMeasure := by
  change (∫ f, boolCharge I f ∂((besselWindowPMF I x).map
    (configurationToLocalBool I)).toMeasure) = _
  rw [← PMF.toMeasure_map _ _ (measurable_configurationToLocalBool I)]
  rw [integral_map (measurable_configurationToLocalBool I).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with S
  exact boolCharge_comp_configurationToLocalBool I S

lemma variance_boolCharge_besselLocal (I : Finset ℤ) (x : ℝ) :
    variance (boolCharge I) (besselFiniteDimensionalLaws x I) =
      variance (configCharge I) (besselWindowPMF I x).toMeasure := by
  change variance (boolCharge I) ((besselWindowPMF I x).map
    (configurationToLocalBool I)).toMeasure = _
  rw [← PMF.toMeasure_map _ _ (measurable_configurationToLocalBool I)]
  rw [variance_map Measurable.of_discrete.aemeasurable
    (measurable_configurationToLocalBool I).aemeasurable]
  congr 1
  funext S
  exact boolCharge_comp_configurationToLocalBool I S

/-- Charge observed in the infinite configuration on `chargeBox N`. -/
def chargeWindow (N : ℕ) (η : ℤ → Bool) : ℝ :=
  boolCharge (chargeBox N) (restrictBool (chargeBox N) η)

lemma integral_chargeWindow (x : ℝ) (N : ℕ) :
    (∫ η, chargeWindow N η ∂(besselInfiniteVolumeMeasure x).toMeasure) = 0 := by
  have hmap := isProjectiveLimit_besselInfiniteVolumeMeasure x (chargeBox N)
  change Measure.map (restrictBool (chargeBox N))
    (besselInfiniteVolumeMeasure x).toMeasure =
      besselFiniteDimensionalLaws x (chargeBox N) at hmap
  change (∫ η, boolCharge (chargeBox N) (restrictBool (chargeBox N) η)
    ∂(besselInfiniteVolumeMeasure x).toMeasure) = 0
  rw [← integral_map (measurable_restrictBool (chargeBox N)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap,
    integral_boolCharge_besselLocal, integral_configCharge]
  change (∑ i : chargeBox N, meanCharge x (i : ℤ)) = 0
  exact (Finset.sum_coe_sort (chargeBox N) (meanCharge x)).trans
    (sum_meanCharge_zero x N)

lemma variance_chargeWindow (x : ℝ) (N : ℕ) :
    variance (chargeWindow N) (besselInfiniteVolumeMeasure x).toMeasure =
      (∑ i : chargeBox N, besselProjectionX i i x) -
        ∑ i : chargeBox N, ∑ j : chargeBox N,
          besselProjectionX i j x * besselProjectionX j i x := by
  have hmap := isProjectiveLimit_besselInfiniteVolumeMeasure x (chargeBox N)
  change Measure.map (restrictBool (chargeBox N))
    (besselInfiniteVolumeMeasure x).toMeasure =
      besselFiniteDimensionalLaws x (chargeBox N) at hmap
  change variance (boolCharge (chargeBox N) ∘ restrictBool (chargeBox N))
    (besselInfiniteVolumeMeasure x).toMeasure = _
  rw [← variance_map Measurable.of_discrete.aemeasurable
    (measurable_restrictBool (chargeBox N)).aemeasurable, hmap,
    variance_boolCharge_besselLocal, variance_configCharge]
  rfl

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

lemma besselProjectionX_comm' (p q : ℤ) (x : ℝ) :
    besselProjectionX p q x = besselProjectionX q p x := by
  unfold besselProjectionX
  apply tsum_congr
  intro a
  ring

/-- The symmetric product of two Bessel-kernel entries. -/
def rowTerm (x : ℝ) (i r : ℤ) : ℝ :=
  besselProjectionX i r x * besselProjectionX r i x

lemma rowTerm_nonneg (x : ℝ) (i r : ℤ) : 0 ≤ rowTerm x i r := by
  unfold rowTerm
  have h : besselProjectionX r i x = besselProjectionX i r x :=
    besselProjectionX_comm' r i x
  rw [h]
  exact mul_self_nonneg _

lemma rowTerm_eq_sq (x : ℝ) (i r : ℤ) :
    rowTerm x i r = besselProjectionX i r x ^ 2 := by
  unfold rowTerm
  rw [besselProjectionX_comm' r i]
  ring

lemma summable_rowTerm (x : ℝ) (i : ℤ) : Summable (rowTerm x i) := by
  exact summable_besselProjectionX_mul i i x

lemma tsum_rowTerm (x : ℝ) (i : ℤ) :
    (∑' r, rowTerm x i r) = besselProjectionX i i x := by
  exact besselProjectionX_idempotent i i x

lemma sum_rowTerm_le (x : ℝ) (i : ℤ) (s : Finset ℤ) :
    (∑ r ∈ s, rowTerm x i r) ≤ besselProjectionX i i x := by
  rw [← tsum_rowTerm x i]
  exact (summable_rowTerm x i).sum_le_tsum s (fun r _ => rowTerm_nonneg x i r)

lemma besselProjectionX_diag_mem_Icc' (p : ℤ) (x : ℝ) :
    besselProjectionX p p x ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : besselProjectionX p p x = besselProjection p p (x / 2) := by
    rw [← besselProjectionX_eq]
    congr 1 <;> ring
  rw [heq]
  exact besselProjection_diag_mem_Icc p (x / 2)

lemma diag_sq_le_sum_rowTerm (x : ℝ) (i : ℤ) {s : Finset ℤ} (hi : i ∈ s) :
    besselProjectionX i i x ^ 2 ≤ ∑ r ∈ s, rowTerm x i r := by
  have h := Finset.single_le_sum
    (f := fun r => rowTerm x i r)
    (fun r _ => rowTerm_nonneg x i r) hi
  simpa [rowTerm, pow_two] using h

/-- The part of the charge variance contributed by one row. -/
def chargeRemainder (x : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  if i ∈ chargeBox N then
    besselProjectionX i i x - ∑ r ∈ chargeBox N, rowTerm x i r
  else 0

lemma chargeRemainder_nonneg (x : ℝ) (N : ℕ) (i : ℤ) :
    0 ≤ chargeRemainder x N i := by
  by_cases hi : i ∈ chargeBox N
  · simp only [chargeRemainder, if_pos hi]
    exact sub_nonneg.mpr (sum_rowTerm_le x i (chargeBox N))
  · simp [chargeRemainder, hi]

lemma chargeRemainder_le_diag_defect (x : ℝ) (N : ℕ) (i : ℤ) :
    chargeRemainder x N i ≤ besselProjectionX i i x - besselProjectionX i i x ^ 2 := by
  by_cases hi : i ∈ chargeBox N
  · simp only [chargeRemainder, if_pos hi]
    exact sub_le_sub_left (diag_sq_le_sum_rowTerm x i hi) _
  · simp only [chargeRemainder, if_neg hi]
    have h := besselProjectionX_diag_mem_Icc' i x
    nlinarith [h.1, h.2]

lemma norm_chargeRemainder_le (x : ℝ) (N : ℕ) (i : ℤ) :
    ‖chargeRemainder x N i‖ ≤ besselProjectionX i i x - besselProjectionX i i x ^ 2 := by
  rw [Real.norm_of_nonneg (chargeRemainder_nonneg x N i)]
  exact chargeRemainder_le_diag_defect x N i

lemma summable_diag_defect (x : ℝ) :
    Summable (fun i : ℤ => besselProjectionX i i x - besselProjectionX i i x ^ 2) := by
  apply Summable.of_nonneg_of_le
    (fun i => by
      have h := besselProjectionX_diag_mem_Icc' i x
      nlinarith [h.1, h.2])
    (fun i => by
      have h := besselProjectionX_diag_mem_Icc' i x
      by_cases hi : i < 0
      · simp only [besselDefectProbability, if_pos hi]
        nlinarith [h.1, h.2]
      · simp only [besselDefectProbability, if_neg hi]
        nlinarith [h.1, h.2])
    (summable_besselDefectProbability x)

lemma tendsto_chargeRemainder (x : ℝ) (i : ℤ) :
    Tendsto (fun N => chargeRemainder x N i) atTop (𝓝 0) := by
  have hev : ∀ᶠ s : Finset ℤ in atTop, i ∈ s :=
    eventually_atTop.2 ⟨{i}, fun s hs => hs (Finset.mem_singleton_self i)⟩
  have hi : ∀ᶠ N in atTop, i ∈ chargeBox N := tendsto_chargeBox.eventually hev
  have hrow : HasSum (rowTerm x i) (besselProjectionX i i x) := by
    rw [← tsum_rowTerm x i]
    exact (summable_rowTerm x i).hasSum
  have hinner : Tendsto (fun N => ∑ r ∈ chargeBox N, rowTerm x i r)
      atTop (𝓝 (besselProjectionX i i x)) := by
    simpa only [Function.comp_def] using hrow.comp tendsto_chargeBox
  have hsub : Tendsto (fun N => besselProjectionX i i x -
      ∑ r ∈ chargeBox N, rowTerm x i r) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := besselProjectionX i i x)).sub hinner
  apply hsub.congr'
  filter_upwards [hi] with N hN
  simp [chargeRemainder, hN]

lemma tendsto_tsum_chargeRemainder (x : ℝ) :
    Tendsto (fun N => ∑' i, chargeRemainder x N i) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun N i => chargeRemainder x N i)
    (g := fun _ => (0 : ℝ))
    (bound := fun i => besselProjectionX i i x - besselProjectionX i i x ^ 2)
    (summable_diag_defect x)
    (fun i => tendsto_chargeRemainder x i)
    (Filter.Eventually.of_forall (fun N i => norm_chargeRemainder_le x N i))
  simpa using h

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

lemma variance_chargeWindow_eq_tsum_remainder (x : ℝ) (N : ℕ) :
    variance (chargeWindow N) (besselInfiniteVolumeMeasure x).toMeasure =
      ∑' i, chargeRemainder x N i := by
  rw [variance_chargeWindow]
  have hrem0 : (∑' i, chargeRemainder x N i) =
      ∑ i ∈ chargeBox N, chargeRemainder x N i :=
    tsum_eq_sum (fun i hi => by simp [chargeRemainder, hi])
  have hrem : (∑' i, chargeRemainder x N i) =
      ∑ i ∈ chargeBox N, (besselProjectionX i i x -
        ∑ r ∈ chargeBox N, rowTerm x i r) := by
    rw [hrem0]
    apply Finset.sum_congr rfl
    intro i hi
    simp [chargeRemainder, hi]
  rw [hrem]
  change (∑ i : chargeBox N, besselProjectionX (i : ℤ) (i : ℤ) x) -
      (∑ i : chargeBox N, ∑ j : chargeBox N,
        besselProjectionX (i : ℤ) (j : ℤ) x * besselProjectionX (j : ℤ) (i : ℤ) x) = _
  rw [Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_coe_sort (chargeBox N)
      (fun i : ℤ => besselProjectionX i i x)
  · calc
      (∑ i : chargeBox N, ∑ j : chargeBox N,
          besselProjectionX (i : ℤ) (j : ℤ) x * besselProjectionX (j : ℤ) (i : ℤ) x) =
          ∑ i ∈ chargeBox N, ∑ j : chargeBox N,
            besselProjectionX i (j : ℤ) x * besselProjectionX (j : ℤ) i x :=
        Finset.sum_coe_sort (chargeBox N)
          (fun i : ℤ => ∑ j : chargeBox N,
            besselProjectionX i (j : ℤ) x * besselProjectionX (j : ℤ) i x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_coe_sort (chargeBox N)
          (fun r : ℤ => besselProjectionX i r x * besselProjectionX r i x)

lemma tendsto_variance_chargeWindow (x : ℝ) :
    Tendsto (fun N => variance (chargeWindow N)
      (besselInfiniteVolumeMeasure x).toMeasure) atTop (𝓝 0) := by
  simp_rw [variance_chargeWindow_eq_tsum_remainder]
  exact tendsto_tsum_chargeRemainder x

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

/-- The (conditionally convergent, but finitely supported almost surely) total charge. -/
def chargeTotal (η : ℤ → Bool) : ℝ :=
  ∑' i : ℤ, (((η i).toNat : ℝ) - vacuumReal i)

lemma chargeWindow_eq_sum (N : ℕ) (η : ℤ → Bool) :
    chargeWindow N η = ∑ i ∈ chargeBox N, (((η i).toNat : ℝ) - vacuumReal i) := by
  unfold chargeWindow boolCharge restrictBool
  change (∑ i : chargeBox N, (((η (i : ℤ)).toNat : ℝ) - vacuumReal (i : ℤ))) = _
  exact Finset.sum_coe_sort (chargeBox N)
    (fun i : ℤ => ((η i).toNat : ℝ) - vacuumReal i)

lemma chargeTerm_eq_zero_of_vacuum {η : ℤ → Bool} {i : ℤ}
    (hi : η i = vacuumBool i) :
    ((η i).toNat : ℝ) - vacuumReal i = 0 := by
  by_cases h : i < 0 <;> cases hb : η i <;>
    simp [vacuumBool, vacuumReal, h, hb] at hi ⊢

lemma tendsto_chargeWindow_of_finite {η : ℤ → Bool}
    (hη : {i | η i ≠ vacuumBool i}.Finite) :
    Tendsto (fun N => chargeWindow N η) atTop (𝓝 (chargeTotal η)) := by
  have hsupp : Function.HasFiniteSupport
      (fun i : ℤ => ((η i).toNat : ℝ) - vacuumReal i) := by
    apply hη.subset
    intro i hi
    exact fun hzero => hi (chargeTerm_eq_zero_of_vacuum hzero)
  have hsum : HasSum (fun i : ℤ => ((η i).toNat : ℝ) - vacuumReal i)
      (chargeTotal η) := by
    exact (summable_of_hasFiniteSupport (L := SummationFilter.unconditional ℤ) hsupp).hasSum
  have ht := hsum.comp tendsto_chargeBox
  simpa only [Function.comp_def, chargeWindow_eq_sum] using ht

lemma ae_tendsto_chargeWindow (x : ℝ) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure x).toMeasure,
      Tendsto (fun N => chargeWindow N η) atTop (𝓝 (chargeTotal η)) := by
  filter_upwards [ae_finite_mayaPerturbation_bessel x] with η hη
  exact tendsto_chargeWindow_of_finite hη

lemma measurable_chargeWindow (N : ℕ) : Measurable (chargeWindow N) := by
  unfold chargeWindow boolCharge restrictBool
  fun_prop

lemma chargeWindow_memLp (x : ℝ) (N : ℕ) :
    MemLp (chargeWindow N) 2 (besselInfiniteVolumeMeasure x).toMeasure := by
  apply MemLp.of_bound (measurable_chargeWindow N).aestronglyMeasurable
    (chargeBox N).card
  filter_upwards [] with η
  unfold chargeWindow boolCharge
  calc
    ‖∑ i : chargeBox N, (((restrictBool (chargeBox N) η i).toNat : ℝ) - vacuumReal i.1)‖ ≤
        ∑ i : chargeBox N, ‖((restrictBool (chargeBox N) η i).toNat : ℝ) - vacuumReal i.1‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : chargeBox N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      cases hb : restrictBool (chargeBox N) η i <;>
        by_cases hn : (i : ℤ) < 0 <;>
        simp [vacuumReal, hb, hn]
    _ = (chargeBox N).card := by simp

lemma tendstoInMeasure_chargeWindow_zero (x : ℝ) :
    TendstoInMeasure (besselInfiniteVolumeMeasure x).toMeasure
      (fun N => chargeWindow N) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hbound (N : ℕ) :
      (besselInfiniteVolumeMeasure x).toMeasure
          {η | ε ≤ ‖chargeWindow N η - (0 : ℝ)‖} ≤
        ENNReal.ofReal (variance (chargeWindow N)
          (besselInfiniteVolumeMeasure x).toMeasure / ε ^ 2) := by
    have h := meas_ge_le_variance_div_sq (chargeWindow_memLp x N) hε
    simpa only [integral_chargeWindow, sub_zero, Real.norm_eq_abs] using h
  have hvar : Tendsto (fun N => variance (chargeWindow N)
      (besselInfiniteVolumeMeasure x).toMeasure / ε ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_variance_chargeWindow x).div_const (ε ^ 2)
    simpa using h
  have hzero : Tendsto (fun N => ENNReal.ofReal (variance (chargeWindow N)
      (besselInfiniteVolumeMeasure x).toMeasure / ε ^ 2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hvar
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun N => zero_le) (fun N => hbound N)

end
end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

lemma ae_chargeTotal_eq_zero (x : ℝ) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure x).toMeasure, chargeTotal η = 0 := by
  have hzero := tendstoInMeasure_ae_unique
    (tendstoInMeasure_chargeWindow_zero x)
    (tendstoInMeasure_of_tendsto_ae
      (fun N => (measurable_chargeWindow N).aestronglyMeasurable)
      (ae_tendsto_chargeWindow x))
  exact hzero.symm

lemma isOrdinaryMaya_of_finite_and_chargeTotal_eq_zero {η : ℤ → Bool}
    (hfin : {i | η i ≠ vacuumBool i}.Finite) (hzero : chargeTotal η = 0) :
    IsOrdinaryMaya η := by
  refine ⟨hfin, ?_⟩
  have hev : ∀ᶠ N in atTop, hfin.toFinset ⊆ chargeBox N := by
    apply tendsto_chargeBox.eventually
    exact eventually_atTop.2 ⟨hfin.toFinset, fun s hs => hs⟩
  obtain ⟨N, hN⟩ := hev.exists
  have hsub : hfin.toFinset ⊆ siteBox N := by
    intro i hi
    have hi' := hN hi
    simp only [chargeBox, siteBox, Finset.mem_Icc] at hi' ⊢
    omega
  have hout : ∀ i, i ∉ siteBox N → η i = vacuumBool i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
    exact hi (hsub hmem)
  have htotal0 : chargeTotal η =
      ∑ i ∈ siteBox N, (((η i).toNat : ℝ) - vacuumReal i) := by
    unfold chargeTotal
    exact tsum_eq_sum (fun i hi => chargeTerm_eq_zero_of_vacuum (hout i hi))
  have htotal : chargeTotal η =
      ∑ i ∈ siteBox N, ((((η i).toNat : ℤ) : ℝ) - (((vacuumBool i).toNat : ℤ) : ℝ)) := by
    rw [htotal0]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i < 0 <;> cases hb : η i <;>
      simp [vacuumBool, vacuumReal, h, hb]
  refine ⟨N, ⟨hout, ?_⟩⟩
  rw [← htotal, hzero]

/-- **Unconditional ordinary-Maya support of the actual infinite Bessel law.**
The proof uses only the determinantal projection law: paired windows have zero
mean charge, and their variances tend to zero by idempotence and summability of
the vacuum-defect probabilities. -/
theorem ae_isOrdinaryMaya_bessel (x : ℝ) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure x).toMeasure, IsOrdinaryMaya η := by
  filter_upwards [ae_finite_mayaPerturbation_bessel x, ae_chargeTotal_eq_zero x] with η hfin hzero
  exact isOrdinaryMaya_of_finite_and_chargeTotal_eq_zero hfin hzero

/-- Paper-parameter form, valid in particular for every positive `t`. -/
theorem ae_isOrdinaryMaya_bessel_paper (t : ℝ≥0) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure,
      IsOrdinaryMaya η :=
  ae_isOrdinaryMaya_bessel _

end
end LargestTypicalDegrees.PlancherelMaya
