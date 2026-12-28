/- A one-jump filtration and its finite conditional kernels. -/
import RankOneCNA
import NonhomogeneousConcentration
import BooleanSequentialCover

set_option maxHeartbeats 1000000

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase9
open LargestTypicalDegrees.Concentration.Phase10

/-- The filtration that reveals nothing at time zero and everything at all
positive times. -/
def oneJumpFiltration {Ω : Type*} (m : MeasurableSpace Ω) : Filtration ℕ m where
  seq i := if i = 0 then MeasurableSpace.comap (fun _ : Ω => ()) ⊤
    else MeasurableSpace.comap id m
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      simp only [↓reduceIte]
      rw [MeasurableSpace.comap_const]
      exact bot_le
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [↓reduceIte]
      rw [MeasurableSpace.comap_const]
      exact bot_le
    · simp [hi, MeasurableSpace.comap_id]

@[simp] lemma oneJumpFiltration_zero {Ω : Type*} (m : MeasurableSpace Ω) :
    oneJumpFiltration m 0 = ⊥ := by
  simp [oneJumpFiltration, MeasurableSpace.comap_const]

@[simp] lemma oneJumpFiltration_succ {Ω : Type*} (m : MeasurableSpace Ω) (i : ℕ) :
    oneJumpFiltration m (i + 1) = m := by
  simp [oneJumpFiltration, MeasurableSpace.comap_id]

section Finite

variable {α : Type*} [Fintype α] [DecidableEq α]

local instance oneJumpMeasurableSpace : MeasurableSpace α := ⊤
local instance oneJumpDiscreteMeasurableSpace : DiscreteMeasurableSpace α :=
  ⟨fun _ => by trivial⟩
local instance oneJumpStandardBorelSpace : StandardBorelSpace α :=
  standardBorelSpace_of_discreteMeasurableSpace

lemma fiberPMF_id (p : PMF α) (x : α) (hx : x ∈ p.support) :
    fiberPMF p id x = PMF.pure x := by
  rw [fiberPMF_eq_filter (p := p) (r := id) (x := x) ⟨x, rfl, hx⟩]
  apply PMF.ext
  intro y
  by_cases hy : y = x
  · subst y
    rw [PMF.filter_apply]
    have hpx : p x ≠ 0 := (PMF.mem_support_iff _ _).mp hx
    simp only [Set.mem_setOf_eq, id_eq, Set.indicator_of_mem, PMF.pure_apply,
      ↓reduceIte]
    rw [show (∑' a, ({a | a = x} : Set α).indicator p a) = p x by
      simp]
    exact ENNReal.mul_inv_cancel hpx (p.apply_ne_top x)
  · rw [PMF.filter_apply_eq_zero_of_notMem]
    · simp [PMF.pure_apply, hy]
    · simpa using hy

lemma fiberPMF_const (p : PMF α) (u : Unit) :
    fiberPMF p (fun _ => u) u = p := by
  unfold fiberPMF
  split_ifs with h
  · apply PMF.ext
    intro a
    rw [PMF.filter_apply]
    simp only [Set.mem_setOf_eq, eq_self_iff_true, Set.indicator_of_mem]
    rw [p.tsum_coe]
    simp
  · rfl

/-- The one-jump cover when any two configurations in the support are at
Lipschitz distance at most two. -/
theorem oneStepConditionalCover_oneJump (p : PMF α) (f : α → ℝ)
    (hdiam : ∀ x, x ∈ p.support → ∀ y, y ∈ p.support → |f x - f y| ≤ 2) :
    OneStepConditionalCover p.toMeasure (oneJumpFiltration ⊤) f 2 := by
  intro i
  cases i with
  | zero =>
      have hfine := condExpKernel_ae_eq_fiberKernel p id
      have hcoarse := condExpKernel_ae_eq_fiberKernel p (fun _ => ())
      have hmc : MeasurableSpace.comap (fun _ : α => ()) (⊤ : MeasurableSpace Unit) ≤
          MeasurableSpace.comap id (⊤ : MeasurableSpace α) := by
        rw [MeasurableSpace.comap_const]
        exact bot_le
      have hcoarseTop := ae_of_ae_trim
        (show MeasurableSpace.comap (fun _ : α => ()) (⊤ : MeasurableSpace Unit) ≤ ⊤ from
          le_top) hcoarse
      have hcoarse' := ae_eq_trim_of_finite_kernels hmc hcoarseTop
      have hpos := ae_exists_mem_support_eq p id
      filter_upwards [hfine, hcoarse', hpos] with x hfx hcx hx
      have hxS : x ∈ p.support := by
        obtain ⟨y, hy, hyS⟩ := hx
        simp only [id_eq] at hy
        rwa [hy] at hyS
      rw [fiberKernel_apply] at hfx
      simp only [id_eq] at hfx
      rw [fiberPMF_id p x hxS] at hfx
      rw [fiberKernel_apply, fiberPMF_const p ()] at hcx
      let π := p.map (fun y => (x, y))
      have hfst : π.map Prod.fst = PMF.pure x := by
        dsimp [π]
        rw [PMF.map_comp]
        exact PMF.map_const _ _
      have hsnd : π.map Prod.snd = p := by
        dsimp [π]
        rw [PMF.map_comp]
        simpa using (PMF.map_id p)
      let πm : Measure (α × α) := π.toMeasure
      haveI : IsProbabilityMeasure πm := by
        dsimp [πm]
        infer_instance
      refine ⟨πm, inferInstance, ?_, ?_, ?_⟩
      · calc
          Measure.map Prod.fst πm = (PMF.pure x).toMeasure := by
            change π.toMeasure.map Prod.fst = _
            rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hfst]
          _ = condExpKernel p.toMeasure (oneJumpFiltration ⊤ 1) x := hfx.symm
      · calc
          Measure.map Prod.snd πm = p.toMeasure := by
            change π.toMeasure.map Prod.snd = _
            rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hsnd]
          _ = condExpKernel p.toMeasure (oneJumpFiltration ⊤ 0) x := hcx.symm
      · dsimp only [πm]
        rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_tsum]
        apply ENNReal.tsum_eq_zero.mpr
        intro z
        by_cases hz : |f z.1 - f z.2| ≤ 2
        · simp [hz]
        · have hzz : π z = 0 := by
            by_contra hn
            obtain ⟨y, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp
              ((PMF.mem_support_iff _ _).mpr hn)
            have hz' : z = (x, y) := heq.symm
            subst z
            exact hz (hdiam x hxS y hy)
          simp [hz, hzz]
  | succ i =>
      apply Filter.Eventually.of_forall
      intro x
      let κ := condExpKernel p.toMeasure (oneJumpFiltration ⊤ (i + 1)) x
      let π := κ.map Function.diag
      haveI : IsProbabilityMeasure π :=
        Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
      have hfst : π.map Prod.fst = κ := by
        calc
          π.map Prod.fst = κ.map (Prod.fst ∘ Function.diag) :=
            Measure.map_map (measurable_of_finite _) (measurable_of_finite _)
          _ = κ.map id := rfl
          _ = κ := Measure.map_id
      have hsnd : π.map Prod.snd = κ := by
        calc
          π.map Prod.snd = κ.map (Prod.snd ∘ Function.diag) :=
            Measure.map_map (measurable_of_finite _) (measurable_of_finite _)
          _ = κ.map id := rfl
          _ = κ := Measure.map_id
      refine ⟨π, inferInstance, ?_, hsnd, ?_⟩
      · exact hfst
      · rw [show π = κ.map Function.diag from rfl,
          ae_map_iff (measurable_of_finite _).aemeasurable (by measurability)]
        apply Filter.Eventually.of_forall
        intro z
        simp

end Finite

end LargestTypicalDegrees.Concentration.Phase12


namespace LargestTypicalDegrees.Concentration.Phase12

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma measurableSpace_eq_top_of_finite {α : Type*} [Fintype α]
    {m : MeasurableSpace α} [MeasurableSingletonClass α] : m = ⊤ := by
  apply MeasurableSpace.ext
  intro s
  constructor
  · intro _hs
    trivial
  · intro _hs
    exact (Set.toFinite s).measurableSet

/-- The one-jump cover at an arbitrary finite discrete measurable space. -/
theorem oneStepConditionalCover_oneJump_of_discrete {α : Type*} [Fintype α]
    [DecidableEq α] {m : MeasurableSpace α} [MeasurableSingletonClass α]
    [StandardBorelSpace α] (p : PMF α) (f : α → ℝ)
    (hdiam : ∀ x, x ∈ p.support → ∀ y, y ∈ p.support → |f x - f y| ≤ 2) :
    OneStepConditionalCover (mΩ := m) p.toMeasure (oneJumpFiltration m) f 2 := by
  have hm : m = ⊤ := measurableSpace_eq_top_of_finite
  cases hm
  exact oneStepConditionalCover_oneJump p f hdiam

lemma hasFixedRank_cardConditionPMF {p : PMF (Finset ι)} {k : ℕ}
    (hk : HasRankMass p k) : HasFixedRank (cardConditionPMF p k hk) k := by
  intro S hS
  exact ((PMF.filter_apply_ne_zero_iff hk S).mp hS).1

lemma abs_sub_le_two_of_hasFixedRank_one {p : PMF (Finset ι)}
    (hp : HasFixedRank p 1) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    {x y : Finset ι} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    |f x - f y| ≤ 2 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hp x ((PMF.mem_support_iff _ _).mp hx))
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hp y ((PMF.mem_support_iff _ _).mp hy))
  have ha : CoversByOne ({a} : Finset ι) ∅ := ⟨a, by simp, by simp⟩
  have hb : CoversByOne ({b} : Finset ι) ∅ := ⟨b, by simp, by simp⟩
  calc
    |f {a} - f {b}| ≤ |f {a} - f ∅| + |f ∅ - f {b}| := abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add (hf _ _ ha) (by
      rw [abs_sub_comm]
      exact hf _ _ hb)
    _ = 2 := by norm_num

/-- Rank-one homogeneous cover data for the sharper `8*k` assembly. -/
theorem homogeneousCoverData_of_hasFixedRank_one
    {p : PMF (Finset ι)} {mι : MeasurableSpace (Finset ι)}
    [MeasurableSingletonClass (Finset ι)] [StandardBorelSpace (Finset ι)]
    (hp : HasFixedRank p 1) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) :
    HomogeneousCoverData (mι := mι) p f := by
  intro k hk
  have hk1 : k = 1 := by
    obtain ⟨S, hcard, hS⟩ := hk
    have hc := hp S ((PMF.mem_support_iff _ _).mp hS)
    omega
  subst k
  let q := cardConditionPMF p 1 hk
  have hq : HasFixedRank q 1 := hasFixedRank_cardConditionPMF hk
  refine ⟨oneJumpFiltration mι, ?_, ?_, ?_⟩
  · apply oneStepConditionalCover_oneJump_of_discrete q f
    intro x hx y hy
    exact abs_sub_le_two_of_hasFixedRank_one hq hf hx hy
  · rw [oneJumpFiltration_zero, condExp_bot, rankConditionalMean, dif_pos hk]
  · rw [oneJumpFiltration_succ]
    let μ : @Measure (Finset ι) mι := (cardConditionPMF p 1 hk).toMeasure
    have h : μ[f | mι] = f :=
      condExp_of_stronglyMeasurable (μ := μ) (m := mι) (m₀ := mι) le_rfl
        (show StronglyMeasurable[mι] f from
          (@measurable_of_finite _ _ mι _ _ _ f).stronglyMeasurable) Integrable.of_finite
    exact Filter.Eventually.of_forall (congrFun h)

end LargestTypicalDegrees.Concentration.Phase12
