/-
Negative association gives conditional zero/one stochastic order.  For a
homogeneous law this is a genuine one-site covering, both after erasing the
revealed site and after lifting back to full configurations.
-/
import ConditionalNegativeAssociation
import PMFStrassen
import PMFTransportMixture

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pmf_map_congr_support {α β : Type*} {p : PMF α} {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply PMF.ext
  intro b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

/-- The zero-conditioned law, with the conditioned site erased. -/
noncomputable def siteAbsentLaw (p : PMF (Finset ι)) (i : ι)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) : PMF (Finset ι) :=
  (p.filter {S | i ∉ S} h0).map (fun S => S.erase i)

/-- The one-conditioned law, with the conditioned site erased. -/
noncomputable def sitePresentLaw (p : PMF (Finset ι)) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support) : PMF (Finset ι) :=
  (p.filter {S | i ∈ S} h1).map (fun S => S.erase i)

section Measurable

variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

lemma integral_siteAbsentLaw (p : PMF (Finset ι)) (i : ι)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) (f : Finset ι → ℝ) :
    (∫ S, f S ∂(siteAbsentLaw p i h0).toMeasure) =
      ∫ S, f (S.erase i) ∂(p.filter {S | i ∉ S} h0).toMeasure := by
  unfold siteAbsentLaw
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable

lemma integral_sitePresentLaw (p : PMF (Finset ι)) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support) (f : Finset ι → ℝ) :
    (∫ S, f S ∂(sitePresentLaw p i h1).toMeasure) =
      ∫ S, f (S.erase i) ∂(p.filter {S | i ∈ S} h1).toMeasure := by
  unfold sitePresentLaw
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable

/-- **Negative association gives zero/one conditional stochastic order.**  No
homogeneity is needed for this order-coupling statement. -/
theorem pmfOrderCoupling_siteAbsent_sitePresent_of_negativeAssociation
    {p : PMF (Finset ι)} (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) :
    PMFOrderCoupling (siteAbsentLaw p i h0) (sitePresentLaw p i h1) := by
  apply pmfOrderCoupling_of_integral_monotone
  intro f hf
  let F : Finset ι → ℝ := fun S => f (S.erase i) - f ∅
  have hFdep : DependsOn {i}ᶜ F := by
    intro S
    dsimp [F]
    congr 2
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hF0 : ∀ S, 0 ≤ F S := by
    intro S
    exact sub_nonneg.mpr (hf _ _ (Finset.empty_subset _))
  have hFmono : ∀ S T, S ⊆ T → F S ≤ F T := by
    intro S T hST
    exact sub_le_sub_right (hf _ _ (Finset.erase_subset_erase i hST)) _
  have horder := integral_condition_one_le_condition_zero_of_negativeAssociation
    hNA i h1 h0 F hFdep hF0 hFmono
  have horder' :
      (∫ S, f (S.erase i) ∂(p.filter {S | i ∈ S} h1).toMeasure) - f ∅ ≤
        (∫ S, f (S.erase i) ∂(p.filter {S | i ∉ S} h0).toMeasure) - f ∅ := by
    simpa only [F, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul] using horder
  rw [integral_siteAbsentLaw, integral_sitePresentLaw]
  linarith

end Measurable

lemma hasFixedRank_siteAbsentLaw {p : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank p k) (i : ι) (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) :
    HasFixedRank (siteAbsentLaw p i h0) k := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hT)
  have hS' := (PMF.mem_support_filter_iff _).mp hS
  rw [Finset.erase_eq_of_notMem hS'.1]
  exact hp S ((PMF.mem_support_iff _ _).mp hS'.2)

lemma hasFixedRank_sitePresentLaw {p : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank p (k + 1)) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support) :
    HasFixedRank (sitePresentLaw p i h1) k := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hT)
  have hS' := (PMF.mem_support_filter_iff _).mp hS
  have hc := Finset.card_erase_add_one hS'.1
  rw [hp S ((PMF.mem_support_iff _ _).mp hS'.2)] at hc
  omega

/-- **Homogeneity turns conditional negative association into covering.**
After erasing the revealed site, the zero law has rank `k+1` and the one law
has rank `k`, so the order coupling is supported on one-site covers. -/
theorem pmfCovering_siteAbsent_sitePresent_of_negativeAssociation
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hNA : NegativeAssociation p) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ p.support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ p.support) {k : ℕ}
    (hp : HasFixedRank p (k + 1)) :
    PMFCovering (siteAbsentLaw p i h0) (sitePresentLaw p i h1) := by
  apply pmfCovering_of_orderCoupling_of_fixedRanks
    (hasFixedRank_siteAbsentLaw hp i h0)
    (hasFixedRank_sitePresentLaw hp i h1)
  exact pmfOrderCoupling_siteAbsent_sitePresent_of_negativeAssociation hNA i h1 h0

/-- A full-configuration zero/one cover: the revealed bit is respectively
absent/present, and away from it the zero configuration either agrees with the
one configuration or has exactly one additional occupied site. -/
def ZeroOneCover (i : ι) (x y : Finset ι) : Prop :=
  i ∉ x ∧ i ∈ y ∧
    (x.erase i = y.erase i ∨ CoversByOne (x.erase i) (y.erase i))

lemma zeroOneCover_of_coversByOne {i : ι} {u v : Finset ι}
    (hi : i ∉ u) (hv : i ∉ v) (h : CoversByOne u v) :
    ZeroOneCover i u (insert i v) := by
  refine ⟨hi, Finset.mem_insert_self _ _, Or.inr ?_⟩
  rwa [Finset.erase_eq_of_notMem hi, Finset.erase_insert hv]

lemma zeroOneCover_refl {i : ι} {u : Finset ι} (hi : i ∉ u) :
    ZeroOneCover i u (insert i u) := by
  exact ⟨hi, Finset.mem_insert_self _ _, Or.inl (by simp [hi])⟩

/-- Lift a coupling of the erased zero/one laws to full configurations. -/
theorem pmfRelationCoupling_zeroOneCover_of_erasedCovering
    {p : PMF (Finset ι)} {i : ι}
    {h1 : ∃ S, i ∈ S ∧ S ∈ p.support}
    {h0 : ∃ S, i ∉ S ∧ S ∈ p.support}
    (hc : PMFCovering (siteAbsentLaw p i h0) (sitePresentLaw p i h1)) :
    PMFRelationCoupling (ZeroOneCover i)
      (p.filter {S | i ∉ S} h0) (p.filter {S | i ∈ S} h1) := by
  rcases hc with ⟨π, hfst, hsnd, hsupported⟩
  let e : Finset ι × Finset ι → Finset ι × Finset ι :=
    fun z => (z.1, insert i z.2)
  let ρ := π.map e
  have hfst0 : ρ.map Prod.fst = p.filter {S | i ∉ S} h0 := by
    calc
      ρ.map Prod.fst = π.map (Prod.fst ∘ e) := by
        dsimp [ρ]
        rw [PMF.map_comp]
      _ = π.map Prod.fst := by rfl
      _ = siteAbsentLaw p i h0 := hfst
      _ = (p.filter {S | i ∉ S} h0).map id := by
        unfold siteAbsentLaw
        apply pmf_map_congr_support
        intro S hS
        exact Finset.erase_eq_of_notMem ((PMF.mem_support_filter_iff _).mp hS).1
      _ = p.filter {S | i ∉ S} h0 := PMF.map_id _
  have hsnd0 : (sitePresentLaw p i h1).map (insert i) =
      p.filter {S | i ∈ S} h1 := by
    unfold sitePresentLaw
    rw [PMF.map_comp]
    calc
      (p.filter {S | i ∈ S} h1).map ((insert i) ∘ fun S => S.erase i) =
          (p.filter {S | i ∈ S} h1).map id := by
        apply pmf_map_congr_support
        intro S hS
        exact Finset.insert_erase ((PMF.mem_support_filter_iff _).mp hS).1
      _ = p.filter {S | i ∈ S} h1 := PMF.map_id _
  have hsnd1 : ρ.map Prod.snd = p.filter {S | i ∈ S} h1 := by
    calc
      ρ.map Prod.snd = π.map (Prod.snd ∘ e) := by
        dsimp [ρ]
        rw [PMF.map_comp]
      _ = (π.map Prod.snd).map (insert i) := by
        rw [PMF.map_comp]
        rfl
      _ = (sitePresentLaw p i h1).map (insert i) := by rw [hsnd]
      _ = p.filter {S | i ∈ S} h1 := hsnd0
  refine ⟨ρ, hfst0, hsnd1, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iff _ _).mpr hz)
  have hw0 : π w ≠ 0 := (PMF.mem_support_iff _ _).mp hw
  have hu : i ∉ w.1 := by
    have hsupp : w.1 ∈ (siteAbsentLaw p i h0).support := by
      rw [← hfst, PMF.mem_support_map_iff]
      exact ⟨w, hw, rfl⟩
    obtain ⟨S, hS, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
    rw [← heq]
    exact Finset.notMem_erase _ _
  have hv : i ∉ w.2 := by
    have hsupp : w.2 ∈ (sitePresentLaw p i h1).support := by
      rw [← hsnd, PMF.mem_support_map_iff]
      exact ⟨w, hw, rfl⟩
    obtain ⟨S, hS, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
    rw [← heq]
    exact Finset.notMem_erase _ _
  change ZeroOneCover i w.1 (insert i w.2)
  exact zeroOneCover_of_coversByOne hu hv (hsupported w hw0)

/-- Full zero/one covers change at most two coordinates. -/
lemma boolTwoStep_finset_of_zeroOneCover {i : ι} {x y : Finset ι}
    (h : ZeroOneCover i x y) :
    ∃ z, (z = x ∨ CoversByOne z x) ∧ (z = y ∨ CoversByOne z y) := by
  rcases h with ⟨hxi, hyi, heq | hcover⟩
  · refine ⟨insert i x, Or.inr ⟨i, hxi, rfl⟩, Or.inl ?_⟩
    rw [← Finset.insert_erase hyi, ← heq, Finset.erase_eq_of_notMem hxi]
  · obtain ⟨j, hj, huj⟩ := hcover
    have hjx : j ∈ x.erase i := by
      rw [huj]
      exact Finset.mem_insert_self _ _
    have hji : j ≠ i := by
      intro h
      subst j
      exact Finset.notMem_erase i x hjx
    have hjy : j ∉ y := by
      intro hjy
      exact hj (Finset.mem_erase.mpr ⟨hji, hjy⟩)
    refine ⟨insert i (x.erase i), Or.inr ⟨i, hxi, ?_⟩, Or.inr ⟨j, hjy, ?_⟩⟩
    · rw [Finset.erase_eq_of_notMem hxi]
    · calc
        insert i (x.erase i) = insert i (insert j (y.erase i)) := by rw [huj]
        _ = insert j (insert i (y.erase i)) := Finset.insert_comm _ _ _
        _ = insert j y := by rw [Finset.insert_erase hyi]

end LargestTypicalDegrees.Concentration.Phase12


namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9
open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hasFixedRank_cylinderConditionPMF {p : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank p k) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support) :
    HasFixedRank (cylinderConditionPMF p A x h) k := by
  intro S hS
  have hSp : S ∈ p.support := ((PMF.filter_apply_ne_zero_iff h S).mp hS).2
  exact hp S ((PMF.mem_support_iff _ _).mp hSp)

/-- **Homogeneous CNA gives the full stochastic-covering relation on every
cylinder.**  The two laws are the further conditionings on `i=0` and `i=1`;
the coupling is supported on `ZeroOneCover i`, not merely on inclusion. -/
theorem pmfRelationCoupling_zeroOneCover_cylinder_of_CNA
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hCNA : ConditionalNegativeAssociation p) {k : ℕ}
    (hp : HasFixedRank p (k + 1)) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ (cylinderConditionPMF p A x h).support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ (cylinderConditionPMF p A x h).support) :
    PMFRelationCoupling (ZeroOneCover i)
      ((cylinderConditionPMF p A x h).filter {S | i ∉ S} h0)
      ((cylinderConditionPMF p A x h).filter {S | i ∈ S} h1) := by
  apply pmfRelationCoupling_zeroOneCover_of_erasedCovering
  exact pmfCovering_siteAbsent_sitePresent_of_negativeAssociation
    (hCNA A x h) i h1 h0 (hasFixedRank_cylinderConditionPMF hp A x h)

/-- One-site Lipschitz functions change by at most two on a full zero/one
cover. -/
lemma abs_sub_le_two_of_zeroOneCover {i : ι} {x y : Finset ι}
    {f : Finset ι → ℝ} (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (h : ZeroOneCover i x y) : |f x - f y| ≤ 2 := by
  obtain ⟨z, hzx, hzy⟩ := boolTwoStep_finset_of_zeroOneCover h
  have hx : |f x - f z| ≤ 1 := by
    rcases hzx with rfl | hzx
    · simp
    · rw [abs_sub_comm]
      exact hf z x hzx
  have hy : |f z - f y| ≤ 1 := by
    rcases hzy with rfl | hzy
    · simp
    · exact hf z y hzy
  calc
    |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

/-- The corresponding two-coordinate transport bound for a one-site-Lipschitz
functional. -/
theorem pmfTransportBound_zeroOne_cylinder_of_CNA
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hCNA : ConditionalNegativeAssociation p) {k : ℕ}
    (hp : HasFixedRank p (k + 1)) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ p.support) (i : ι)
    (h1 : ∃ S, i ∈ S ∧ S ∈ (cylinderConditionPMF p A x h).support)
    (h0 : ∃ S, i ∉ S ∧ S ∈ (cylinderConditionPMF p A x h).support)
    {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) :
    PMFTransportBound
      ((cylinderConditionPMF p A x h).filter {S | i ∉ S} h0)
      ((cylinderConditionPMF p A x h).filter {S | i ∈ S} h1) f 2 := by
  rcases pmfRelationCoupling_zeroOneCover_cylinder_of_CNA
    hCNA hp A x h i h1 h0 with ⟨π, hfst, hsnd, hsupported⟩
  refine ⟨π, hfst, hsnd, fun z hz => ?_⟩
  exact abs_sub_le_two_of_zeroOneCover hf (hsupported z hz)


end LargestTypicalDegrees.Concentration.Phase12
