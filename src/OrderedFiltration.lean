/-
The random occupied-site filtration and its conditional means.
-/
import OrderedPrefixFiber

open scoped BigOperators ENNReal
open Finset List Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

local instance orderedMeasurableSpace : MeasurableSpace (OrderedConfiguration ι) := ⊤
local instance orderedDiscreteMeasurableSpace : DiscreteMeasurableSpace (OrderedConfiguration ι) :=
  ⟨fun _ => by trivial⟩
local instance orderedStandardBorelSpace : StandardBorelSpace (OrderedConfiguration ι) :=
  standardBorelSpace_of_discreteMeasurableSpace

/-- Almost every point of a finite discrete PMF lies in its support. -/
lemma ae_mem_support {α : Type*} [Fintype α] [DecidableEq α]
    {m : MeasurableSpace α} [MeasurableSingletonClass α] (p : PMF α) :
    ∀ᵐ a ∂p.toMeasure, a ∈ p.support := by
  rw [MeasureTheory.ae_iff]
  exact (PMF.toMeasure_apply_eq_zero_iff p (Set.toFinite _).measurableSet).mpr
    disjoint_compl_right

/-- Restriction of a revealed nodup list to an earlier prefix. -/
def nodupPrefixRestrict {i j : ℕ} (h : i ≤ j) (A : NodupList ι) : NodupList ι :=
  ⟨A.1.take i, A.property.take⟩

lemma orderedNodupPrefix_comp {i j : ℕ} (h : i ≤ j) :
    orderedNodupPrefix (ι := ι) i =
      nodupPrefixRestrict (ι := ι) h ∘ orderedNodupPrefix (ι := ι) j := by
  funext ω
  apply Subtype.ext
  simp [orderedNodupPrefix, nodupPrefixRestrict, orderedPrefix, List.take_take,
    Nat.min_eq_left h]

/-- The occupied-site filtration, truncated after `k` revealed sites. -/
def orderedFiltration (k : ℕ) : Filtration ℕ (⊤ : MeasurableSpace (OrderedConfiguration ι)) where
  seq j := MeasurableSpace.comap (orderedNodupPrefix (min j k)) ⊤
  mono' := by
    intro i j hij
    have hmin : min i k ≤ min j k := min_le_min hij (le_refl k)
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (f := orderedNodupPrefix (min j k)) (g := orderedNodupPrefix (min i k))
      (nodupPrefixRestrict hmin)
      (@measurable_of_finite _ _ ⊤ ⊤ inferInstance inferInstance _)
    exact orderedNodupPrefix_comp hmin
  le' := fun _ => le_top

lemma orderedFiltration_zero (k : ℕ) :
    orderedFiltration (ι := ι) k 0 = ⊥ := by
  let z : NodupList ι := ⟨[], List.nodup_nil⟩
  have hp : orderedNodupPrefix 0 = fun _ : OrderedConfiguration ι => z := by
    funext ω
    rfl
  change MeasurableSpace.comap (orderedNodupPrefix 0) ⊤ = ⊥
  rw [hp]
  exact MeasurableSpace.comap_const z

lemma orderedFiltration_eq_of_ge {k j : ℕ} (hk : k ≤ j) :
    orderedFiltration (ι := ι) k (j + 1) = orderedFiltration k j := by
  have h1 : min (j + 1) k = k := by omega
  have h0 : min j k = k := by omega
  simp only [orderedFiltration, h1, h0]

/-- The configuration expectation on an ordered-prefix fiber. -/
noncomputable def orderedConditionalMean (q : PMF (Finset ι)) (f : Finset ι → ℝ)
    (j : ℕ) (ω : OrderedConfiguration ι) : ℝ :=
  ∫ S, f S ∂((fiberPMF (orderedConfigurationPMF q) (orderedNodupPrefix j)
    (orderedNodupPrefix j ω)).map Sigma.fst).toMeasure

/-- The Doob conditional expectation on the ordered extension is exactly the
configuration expectation on the corresponding fiber. -/
theorem condExp_orderedConditionalMean (q : PMF (Finset ι)) (f : Finset ι → ℝ)
    (j : ℕ) :
    (orderedConfigurationPMF q).toMeasure[(fun ω => f ω.1) |
      MeasurableSpace.comap (orderedNodupPrefix j) ⊤] =ᵐ[
        (orderedConfigurationPMF q).toMeasure]
      orderedConditionalMean q f j := by
  let P := orderedConfigurationPMF q
  have hk0 := condExpKernel_ae_eq_fiberKernel P (orderedNodupPrefix j)
  have hk := ae_of_ae_trim
    (show MeasurableSpace.comap (orderedNodupPrefix j) ⊤ ≤
      (⊤ : MeasurableSpace (OrderedConfiguration ι)) from le_top) hk0
  have hc := condExp_ae_eq_integral_condExpKernel
    (μ := P.toMeasure) (m := MeasurableSpace.comap (orderedNodupPrefix j) ⊤)
    le_top (f := fun ω => f ω.1) Integrable.of_finite
  filter_upwards [hc, hk] with ω hcω hkω
  rw [hcω, hkω, fiberKernel_apply]
  change (∫ ω', f ω'.1 ∂(fiberPMF P (orderedNodupPrefix j)
    (orderedNodupPrefix j ω)).toMeasure) = orderedConditionalMean q f j ω
  unfold orderedConditionalMean
  rw [← PMF.toMeasure_map _ _ (measurable_of_finite _)]
  exact (integral_map
    (μ := (fiberPMF P (orderedNodupPrefix j) (orderedNodupPrefix j ω)).toMeasure)
    (φ := Sigma.fst) (f := f)
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable).symm

/-- Empty-prefix conditional means are the original expectation. -/
lemma orderedConditionalMean_zero {q : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank q k) (f : Finset ι → ℝ) {ω : OrderedConfiguration ι}
    (hω : ω ∈ (orderedConfigurationPMF q).support) :
    orderedConditionalMean q f 0 ω = ∫ S, f S ∂q.toMeasure := by
  have hP : ∃ z, orderedNodupPrefix 0 z = orderedNodupPrefix 0 ω ∧
      z ∈ (orderedConfigurationPMF q).support := ⟨ω, rfl, hω⟩
  have hlen : (orderedNodupPrefix 0 ω).1.length = 0 :=
    orderedPrefix_length_of_le (Nat.zero_le _)
  unfold orderedConditionalMean
  rw [map_fiber_orderedPrefix hp hlen hP]
  have hE : ∀ S ∈ q.support, S ∈ {T | listPresence (orderedNodupPrefix 0 ω).1 T} := by
    intro S _hS
    exact Finset.empty_subset _
  rw [pmf_filter_eq_self_of_support _ _ _ hE]

/-- Full-prefix conditional means are evaluation at the sampled configuration. -/
lemma orderedConditionalMean_terminal {q : PMF (Finset ι)} {k : ℕ}
    (hp : HasFixedRank q k) (f : Finset ι → ℝ) {ω : OrderedConfiguration ι}
    (hω : ω ∈ (orderedConfigurationPMF q).support) :
    orderedConditionalMean q f k ω = f ω.1 := by
  have hqω := fst_mem_support_of_orderedConfigurationPMF hω
  have hcard : ω.1.card = k := hp ω.1 ((PMF.mem_support_iff _ _).mp hqω)
  have hP : ∃ z, orderedNodupPrefix k z = orderedNodupPrefix k ω ∧
      z ∈ (orderedConfigurationPMF q).support := ⟨ω, rfl, hω⟩
  have hlen : (orderedNodupPrefix k ω).1.length = k :=
    orderedPrefix_length_of_le (le_of_eq hcard.symm)
  have hlist : (orderedNodupPrefix k ω).1.toFinset = ω.1 := by
    have hl : orderedPrefix k ω = ω.2.1 := by
      simp [orderedPrefix, OrderList.length, hcard]
    rw [show (orderedNodupPrefix k ω).1 = orderedPrefix k ω from rfl, hl,
      OrderList.toFinset]
  let hA0 : ∃ S, S ∈ {T | listPresence (orderedNodupPrefix k ω).1 T} ∧
      S ∈ q.support := listPresence_witness hω
  unfold orderedConditionalMean
  rw [map_fiber_orderedPrefix hp hlen hP]
  change (∫ S, f S ∂(q.filter {T | listPresence (orderedNodupPrefix k ω).1 T}
    hA0).toMeasure) = f ω.1
  have hsupport : (q.filter {S | listPresence (orderedNodupPrefix k ω).1 S} hA0).support ⊆
      {ω.1} := by
    intro T hT
    have hT' := (PMF.mem_support_filter_iff _).mp hT
    have hsub : ω.1 ⊆ T := by
      rw [← hlist]
      exact hT'.1
    have hqT : q T ≠ 0 := (PMF.mem_support_iff _ _).mp hT'.2
    have hcardT : T.card = k := hp T hqT
    have heq : ω.1 = T := Finset.eq_of_subset_of_card_le hsub (by rw [hcardT, hcard])
    simpa [← heq]
  rw [pmf_eq_pure_of_support_subset _ hsupport]
  classical
  simp [PMF.integral_eq_sum, apply_ite]

/-- First projection is measure preserving from the ordered extension. -/
lemma measurePreserving_orderedConfigurationPMF (q : PMF (Finset ι)) :
    MeasurePreserving Sigma.fst (orderedConfigurationPMF q).toMeasure q.toMeasure := by
  constructor
  · exact measurable_of_finite _
  · change (orderedConfigurationPMF q).toMeasure.map Sigma.fst = q.toMeasure
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), orderedConfigurationPMF_map_fst]

end LargestTypicalDegrees.Concentration.Phase13
