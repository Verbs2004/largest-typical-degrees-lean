/-
Unconditioned occupied-site covering from conditional negative association.

The zero/one statement in `CNACovering` compares the two conditioned laws.
Occupied-site sampling instead compares the original law with the erased
present law.  The missing step is a two-branch expectation argument: the
erased present expectation is below both branch expectations, hence below
their mixture.  Fixed adjacent ranks then give an actual one-site covering.
-/
import CNACovering

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9
open LargestTypicalDegrees.Concentration.Phase10
open LargestTypicalDegrees.Concentration.Phase12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Measurable

variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Integral monotone order from a PMF order coupling. -/
lemma integral_mono_of_pmfOrderCoupling {ν ρ : PMF (Finset ι)}
    (hc : PMFOrderCoupling ν ρ) {f : Finset ι → ℝ}
    (hf : ∀ S T, S ⊆ T → f S ≤ f T) :
    (∫ S, f S ∂ρ.toMeasure) ≤ ∫ S, f S ∂ν.toMeasure := by
  have h := (pmfOrderCoupling_iff_monotone_expectations.mp hc) f hf
  simpa only [PMF.integral_eq_sum, smul_eq_mul] using h

lemma integral_filter_mul_eventWeight_phase13 (p : PMF (Finset ι))
    (E : Set (Finset ι)) (h : ∃ S, S ∈ E ∧ S ∈ p.support)
    (f : Finset ι → ℝ) :
    (∫ S, eventWeight E S ∂p.toMeasure) * ∫ S, f S ∂(p.filter E h).toMeasure =
      ∫ S, eventWeight E S * f S ∂p.toMeasure := by
  rw [integral_filter_eq_ratio]
  have hm := (integral_eventWeight_pos p E h).ne'
  field_simp

/-- Split an expectation into the absent and present branches at one site. -/
lemma integral_eq_absent_add_present (p : PMF (Finset ι)) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) (f : Finset ι → ℝ) :
    (∫ S, f S ∂p.toMeasure) =
      (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) *
          (∫ S, f S ∂(p.filter {T | i ∉ T} h0).toMeasure) +
        (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) *
          (∫ S, f S ∂(p.filter {T | i ∈ T} h1).toMeasure) := by
  rw [integral_filter_mul_eventWeight_phase13, integral_filter_mul_eventWeight_phase13]
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with S
  by_cases hi : i ∈ S <;> simp [eventWeight, hi]

/-- The two site-branch weights sum to one. -/
lemma integral_absent_add_present_weights (p : PMF (Finset ι)) (i : ι) :
    (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) +
      (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) = 1 := by
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  have hone : (∫ _S : Finset ι, (1 : ℝ) ∂p.toMeasure) = 1 := by simp
  rw [← hone]
  apply integral_congr_ae
  filter_upwards with S
  by_cases hi : i ∈ S <;> simp [eventWeight, hi]

/-- Negative association dominates the erased present law by the original
law.  This is the unconditioned form used in occupied-site sampling. -/
theorem pmfOrderCoupling_unconditioned_sitePresent_of_negativeAssociation
    {p : PMF (Finset ι)} (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) :
    PMFOrderCoupling p (sitePresentLaw p i h1) := by
  apply pmfOrderCoupling_of_integral_monotone
  intro f hf
  let p0 := p.filter {T | i ∉ T} h0
  let p1 := p.filter {T | i ∈ T} h1
  let A0 := ∫ S, f S ∂p0.toMeasure
  let A1 := ∫ S, f S ∂p1.toMeasure
  let J := ∫ S, f S ∂(sitePresentLaw p i h1).toMeasure
  have horder : PMFOrderCoupling (siteAbsentLaw p i h0) (sitePresentLaw p i h1) :=
    pmfOrderCoupling_siteAbsent_sitePresent_of_negativeAssociation hNA i h1 h0
  have hJA0 : J ≤ A0 := by
    have h := integral_mono_of_pmfOrderCoupling horder hf
    rw [integral_siteAbsentLaw] at h
    have hleft : (∫ S, f S ∂(sitePresentLaw p i h1).toMeasure) = J := rfl
    rw [hleft] at h
    have hright : (∫ S, f (S.erase i) ∂p0.toMeasure) = A0 := by
      simp only [A0, PMF.integral_eq_sum, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro S _hS
      by_cases hi : i ∈ S
      · have hzero : p0 S = 0 := by
          dsimp [p0]
          exact PMF.filter_apply_eq_zero_of_notMem _ (by simpa using hi)
        simp [hzero]
      · rw [Finset.erase_eq_of_notMem hi]
    rw [hright] at h
    exact h
  have hJA1 : J ≤ A1 := by
    change (∫ S, f S ∂(sitePresentLaw p i h1).toMeasure) ≤ ∫ S, f S ∂p1.toMeasure
    rw [integral_sitePresentLaw]
    apply integral_mono_ae Integrable.of_finite Integrable.of_finite
    exact Filter.Eventually.of_forall fun S => hf _ _ (Finset.erase_subset i S)
  have hm := integral_absent_add_present_weights p i
  have hsplit := integral_eq_absent_add_present p i h1 h0 f
  change J ≤ ∫ S, f S ∂p.toMeasure
  have hm0 : 0 ≤ ∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure :=
    integral_nonneg fun S => by dsimp [eventWeight]; split_ifs <;> norm_num
  have hm1 : 0 ≤ ∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure :=
    integral_nonneg fun S => by dsimp [eventWeight]; split_ifs <;> norm_num
  have hsplit' : (∫ S, f S ∂p.toMeasure) =
      (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) * A0 +
        (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) * A1 := by
    simpa only [A0, A1, p0, p1] using hsplit
  rw [hsplit']
  calc
    J = ((∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) +
        (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure)) * J := by rw [hm, one_mul]
    _ = (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) * J +
        (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) * J := by ring
    _ ≤ (∫ S, eventWeight {T | i ∉ T} S ∂p.toMeasure) * A0 +
        (∫ S, eventWeight {T | i ∈ T} S ∂p.toMeasure) * A1 :=
      add_le_add (mul_le_mul_of_nonneg_left hJA0 hm0)
        (mul_le_mul_of_nonneg_left hJA1 hm1)

end Measurable

/-- **Unconditioned homogeneous CNA covering.**  The original rank-`k+1`
law stochastically covers the rank-`k` law obtained by conditioning on a site
and erasing it.  Unlike the zero/one theorem, the first marginal is not
conditioned on absence. -/
theorem pmfCovering_unconditioned_sitePresent_of_negativeAssociation
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) {k : ℕ}
    (hp : HasFixedRank p (k + 1)) :
    PMFCovering p (sitePresentLaw p i h1) := by
  exact pmfCovering_of_orderCoupling_of_fixedRanks hp
    (hasFixedRank_sitePresentLaw hp i h1)
    (pmfOrderCoupling_unconditioned_sitePresent_of_negativeAssociation hNA i h1 h0)

/-- A finite transport bound gives the corresponding expectation bound. -/
lemma abs_integral_sub_integral_le_of_pmfTransportBound {ν ρ : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {f : Finset ι → ℝ} {c : ℝ} (h : PMFTransportBound ν ρ f c) :
    |(∫ S, f S ∂ν.toMeasure) - ∫ S, f S ∂ρ.toMeasure| ≤ c := by
  rcases h with ⟨π, hfst, hsnd, hbound⟩
  have hfst' : π.toMeasure.map Prod.fst = ν.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hfst]
  have hsnd' : π.toMeasure.map Prod.snd = ρ.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hsnd]
  have hr : ∀ᵐ z ∂π.toMeasure, |f z.1 - f z.2| ≤ c := by
    rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_tsum]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : |f z.1 - f z.2| ≤ c
    · simp [hz]
    · have hz0 : π z = 0 := by
        by_contra hn
        exact hz (hbound z hn)
      simp [hz, hz0]
  exact abs_integral_sub_integral_le_of_coupling hfst' hsnd'
    (measurable_of_finite f) (fun S => abs_le_sum_abs f S) hr

/-- Filtering on an event containing the support changes nothing. -/
lemma pmf_filter_eq_self_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (E : Set α)
    (h : ∃ a ∈ E, a ∈ p.support) (hE : ∀ a ∈ p.support, a ∈ E) :
    p.filter E h = p := by
  have hind : E.indicator p = p := by
    funext a
    by_cases ha : a ∈ E
    · simp [Set.indicator, ha]
    · by_cases hpa : p a = 0
      · simp [Set.indicator, ha, hpa]
      · exact (ha (hE a ((PMF.mem_support_iff _ _).mpr hpa))).elim
  apply PMF.ext
  intro a
  rw [PMF.filter_apply, hind, p.tsum_coe]
  simp

/-- A normalized PMF supported on one atom is pure. -/
lemma pmf_eq_pure_of_support_subset {α : Type*} (p : PMF α) {a : α}
    (h : p.support ⊆ {a}) : p = PMF.pure a := by
  have hs : p.support = {a} := by
    apply Set.Subset.antisymm h
    obtain ⟨b, hb⟩ := p.support_nonempty
    apply Set.singleton_subset_iff.mpr
    have hba : b = a := Set.mem_singleton_iff.mp (h hb)
    simpa [hba] using hb
  apply PMF.ext
  intro b
  by_cases hba : b = a
  · subst b
    rw [(PMF.apply_eq_one_iff p a).mpr hs]
    simp
  · have hb : p b = 0 := by
      rw [PMF.apply_eq_zero_iff, hs]
      simpa using hba
    simp [hb, PMF.pure_apply, hba]

/-- Reinserting the conditioned site undoes `sitePresentLaw`. -/
lemma map_insert_sitePresentLaw {p : PMF (Finset ι)} {i : ι}
    {h1 : ∃ S, i ∈ S ∧ S ∈ p.support} :
    (sitePresentLaw p i h1).map (insert i) = p.filter {S | i ∈ S} h1 := by
  unfold sitePresentLaw
  rw [PMF.map_comp]
  calc
    (p.filter {S | i ∈ S} h1).map ((insert i) ∘ fun S => S.erase i) =
        (p.filter {S | i ∈ S} h1).map id := by
      apply pmf_map_congr_support
      intro S hS
      exact Finset.insert_erase ((PMF.mem_support_filter_iff _).mp hS).1
    _ = p.filter {S | i ∈ S} h1 := PMF.map_id _

lemma abs_sub_le_two_of_coversByOne_insert {i : ι} {u v : Finset ι}
    {f : Finset ι → ℝ} (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (h : CoversByOne u v) (hi : i ∉ v) :
    |f u - f (insert i v)| ≤ 2 := by
  have huv : |f u - f v| ≤ 1 := hf u v h
  have hxv : |f (insert i v) - f v| ≤ 1 := hf _ _ ⟨i, hi, rfl⟩
  calc
    |f u - f (insert i v)| ≤ |f u - f v| + |f v - f (insert i v)| :=
      abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add huv (by rwa [abs_sub_comm])
    _ = 2 := by norm_num

/-- **Two-coordinate transport from the original law to the full present
conditional.**  This is the exact conditional-increment bound used by the
rank-stratified occupied-site filtration. -/
theorem pmfTransportBound_unconditioned_present_of_negativeAssociation
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) {k : ℕ}
    (hp : HasFixedRank p (k + 1)) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) :
    PMFTransportBound p (p.filter {S | i ∈ S} h1) f 2 := by
  rcases pmfCovering_unconditioned_sitePresent_of_negativeAssociation
    hNA i h1 h0 hp with ⟨π, hfst, hsnd, hsupported⟩
  let e : Finset ι × Finset ι → Finset ι × Finset ι :=
    fun z => (z.1, insert i z.2)
  let ρ := π.map e
  have hfst0 : ρ.map Prod.fst = p := by
    calc
      ρ.map Prod.fst = π.map (Prod.fst ∘ e) := by
        dsimp [ρ]
        rw [PMF.map_comp]
      _ = π.map Prod.fst := by rfl
      _ = p := hfst
  have hsnd0 : ρ.map Prod.snd = p.filter {S | i ∈ S} h1 := by
    calc
      ρ.map Prod.snd = π.map (Prod.snd ∘ e) := by
        dsimp [ρ]
        rw [PMF.map_comp]
      _ = (π.map Prod.snd).map (insert i) := by rw [PMF.map_comp]; rfl
      _ = (sitePresentLaw p i h1).map (insert i) := by rw [hsnd]
      _ = p.filter {S | i ∈ S} h1 := map_insert_sitePresentLaw
  refine ⟨ρ, hfst0, hsnd0, ?_⟩
  intro z hz
  obtain ⟨w, hw, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hz)
  have hw0 : π w ≠ 0 := (PMF.mem_support_iff _ _).mp hw
  have hv : i ∉ w.2 := by
    have hsupp : w.2 ∈ (sitePresentLaw p i h1).support := by
      rw [← hsnd, PMF.mem_support_map_iff]
      exact ⟨w, hw, rfl⟩
    obtain ⟨S, hS, hSeq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
    rw [← hSeq]
    exact Finset.notMem_erase _ _
  have hzeq : z = (w.1, insert i w.2) := heq.symm
  rw [hzeq]
  exact abs_sub_le_two_of_coversByOne_insert hf (hsupported w hw0) hv

end LargestTypicalDegrees.Concentration.Phase13
