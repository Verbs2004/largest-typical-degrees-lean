import CanonicalSaxlDimensionInterface
import PartitionYoungDiagram
import PoissonizedMixture
import Maya

/-!
# Poissonized Plancherel laws on Young diagrams and their Maya image

The rank-conditional laws are obtained from the actual symmetric-group
Wedderburn character table and its canonical accepted-Specht partition indexing.  No
standard-tableau dimension identity is assumed.  Poissonization is an actual
`PMF.bind`, not a measure-valued or conditional interface.

The ordinary Maya predicate below explicitly requires finite perturbation of
the vacuum and zero net charge.  Thus the support theorem does not confuse
arbitrary bilateral Boolean configurations with Maya diagrams of partitions.
-/

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset MeasureTheory

namespace LargestTypicalDegrees

namespace PlancherelMaya

open Poissonized

/-- The accepted partition indexing, composed with the canonical equivalence
between ordinary partitions and fixed-cardinality Young diagrams. -/
noncomputable def diagramIndexEquiv (n : ℕ) :
    (canonicalSymmetricSaxlPartitionTable n).table.Index ≃ YoungDiagramOf n :=
  (canonicalSymmetricSaxlPartitionTable n).indexEquiv.trans
    (partitionYoungDiagramEquiv n)

/-- Rank-conditional Plancherel weight on a Young diagram. -/
noncomputable def diagramPlancherelWeight (n : ℕ) (μ : YoungDiagramOf n) : ℝ :=
  (canonicalSymmetricSaxlPartitionTable n).table.plancherelWeight
    ((diagramIndexEquiv n).symm μ)

lemma diagramPlancherelWeight_nonneg (n : ℕ) (μ : YoungDiagramOf n) :
    0 ≤ diagramPlancherelWeight n μ :=
  (canonicalSymmetricSaxlPartitionTable n).table.plancherelWeight_nonneg _

lemma sum_diagramPlancherelWeight (n : ℕ) :
    ∑ μ, diagramPlancherelWeight n μ = 1 := by
  let D := canonicalSymmetricSaxlPartitionTable n
  letI : Fintype D.table.Index := D.table.fintypeIndex
  exact ((diagramIndexEquiv n).symm.sum_comp
    (fun a => D.table.plancherelWeight a)).trans D.table.sum_plancherelWeight

/-- The actual rank-conditional Plancherel PMF on fixed-cardinality Young
diagrams. -/
noncomputable def diagramPlancherelPMF (n : ℕ) : PMF (YoungDiagramOf n) :=
  PMF.ofFintype (fun μ => ENNReal.ofReal (diagramPlancherelWeight n μ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun μ _ => diagramPlancherelWeight_nonneg n μ),
      sum_diagramPlancherelWeight]
    norm_num)

@[simp] theorem diagramPlancherelPMF_apply (n : ℕ) (μ : YoungDiagramOf n) :
    diagramPlancherelPMF n μ = ENNReal.ofReal (diagramPlancherelWeight n μ) := rfl

/-- All Young diagrams, with their rank retained as the first sigma index. -/
abbrev AllYoungDiagrams := Σ n : ℕ, YoungDiagramOf n

/-- Inclusion of the rank-`n` diagrams into all diagrams. -/
def rankToAll (n : ℕ) : YoungDiagramOf n → AllYoungDiagrams := Sigma.mk n

/-- The rank law, written as a PMF rather than merely as a measure. -/
noncomputable def poissonRankPMF (r : ℝ≥0) : PMF ℕ :=
  ⟨fun n => poissonNNWeight r n,
    ENNReal.hasSum_coe.2 (hasSum_poissonNNWeight r)⟩

@[simp] theorem poissonRankPMF_apply (r : ℝ≥0) (n : ℕ) :
    poissonRankPMF r n = ENNReal.ofReal (poissonWeight r n) := by
  change (poissonNNWeight r n : ℝ≥0∞) = _
  rfl

/-- Poissonization of the rank-conditional Plancherel laws. -/
noncomputable def poissonizedPlancherelPMF (r : ℝ≥0) : PMF AllYoungDiagrams :=
  (poissonRankPMF r).bind fun n => (diagramPlancherelPMF n).map (rankToAll n)

/-- The point mass is the Poisson rank mass times the conditional Plancherel
mass.  In particular there is no sum left hidden in the definition. -/
theorem poissonizedPlancherelPMF_apply (r : ℝ≥0) (n : ℕ) (μ : YoungDiagramOf n) :
    poissonizedPlancherelPMF r ⟨n, μ⟩ =
      ENNReal.ofReal (poissonWeight r n) * ENNReal.ofReal (diagramPlancherelWeight n μ) := by
  rw [poissonizedPlancherelPMF, PMF.bind_apply]
  rw [tsum_eq_single n]
  · rw [poissonRankPMF_apply, PMF.map_apply]
    rw [tsum_eq_single μ]
    · simp [rankToAll, diagramPlancherelPMF_apply]
    · intro ν hν
      have hne : (⟨n, μ⟩ : AllYoungDiagrams) ≠ rankToAll n ν := by
        intro h
        apply hν
        injection h with _ hμν
        exact hμν.symm
      rw [if_neg hne]
  · intro k hkn
    rw [poissonRankPMF_apply, PMF.map_apply]
    have hne (a : YoungDiagramOf k) :
        (⟨n, μ⟩ : AllYoungDiagrams) ≠ rankToAll k a := by
      intro h
      apply hkn
      exact (congrArg Sigma.fst h).symm
    simp_rw [if_neg (hne _)]
    simp

/-- Boolean Maya coordinates of a finite Young diagram. -/
def mayaBool (μ : YoungDiagram) (i : ℤ) : Bool := decide (particle μ i)

/-- The vacuum Boolean configuration. -/
def vacuumBool (i : ℤ) : Bool := decide (i < 0)

/-- The Maya configuration of a ranked Young diagram. -/
def allMaya : AllYoungDiagrams → (ℤ → Bool)
  | ⟨n, μ⟩ => mayaBool μ.1

/-- The actual Maya image of Poissonized Plancherel measure. -/
noncomputable def poissonizedPlancherelMayaPMF (r : ℝ≥0) : PMF (ℤ → Bool) :=
  (poissonizedPlancherelPMF r).map allMaya

@[simp] lemma eta_eq_mayaBool_toNat (μ : YoungDiagram) (i : ℤ) :
    eta μ i = (mayaBool μ i).toNat := by
  by_cases h : particle μ i <;> simp [eta, mayaBool, h]

@[simp] lemma vacuum_eq_vacuumBool_toNat (i : ℤ) :
    vacuum i = (vacuumBool i).toNat := by
  by_cases h : i < 0 <;> simp [vacuum, vacuumBool, h]

/-- Zero charge is evaluated on a finite box outside of which the configuration
is exactly vacuum.  The real-valued statement matches the accepted Maya
coordinate development verbatim. -/
def ZeroChargeOnBox (η : ℤ → Bool) (N : ℕ) : Prop :=
  (∀ i, i ∉ siteBox N → η i = vacuumBool i) ∧
    (∑ i ∈ siteBox N, ((((η i).toNat : ℤ) : ℝ) - (((vacuumBool i).toNat : ℤ) : ℝ))) = 0

/-- Ordinary partition Maya configurations: finite perturbations of vacuum,
with zero net charge on a finite box containing the perturbation. -/
def IsOrdinaryMaya (η : ℤ → Bool) : Prop :=
  {i | η i ≠ vacuumBool i}.Finite ∧ ∃ N : ℕ, ZeroChargeOnBox η N

lemma mayaBool_eq_vacuumBool_of_notMem_siteBox_card {μ : YoungDiagram} {i : ℤ}
    (hi : i ∉ siteBox μ.card) : mayaBool μ i = vacuumBool i := by
  have h := eta_eq_vacuum_of_notMem_siteBox_card hi
  rw [eta_eq_mayaBool_toNat, vacuum_eq_vacuumBool_toNat] at h
  cases hb : mayaBool μ i <;> cases hv : vacuumBool i <;> simp_all

/-- Every finite Young diagram has a finitely supported Maya-minus-vacuum
perturbation. -/
theorem finite_mayaBool_perturbation (μ : YoungDiagram) :
    {i | mayaBool μ i ≠ vacuumBool i}.Finite := by
  apply (siteBox μ.card).finite_toSet.subset
  intro i hi
  by_contra hiBox
  exact hi (mayaBool_eq_vacuumBool_of_notMem_siteBox_card hiBox)

/-- The accepted finite-box zero-charge identity, transported to Boolean Maya
configurations. -/
theorem zeroChargeOnBox_mayaBool (μ : YoungDiagram) :
    ZeroChargeOnBox (mayaBool μ) μ.card := by
  refine ⟨fun i hi => mayaBool_eq_vacuumBool_of_notMem_siteBox_card hi, ?_⟩
  simpa only [← eta_eq_mayaBool_toNat, ← vacuum_eq_vacuumBool_toNat] using
    maya_netCharge_etaBox μ

/-- Every Maya image of a finite Young diagram is an ordinary zero-charge
finite perturbation of the vacuum. -/
theorem isOrdinaryMaya_mayaBool (μ : YoungDiagram) :
    IsOrdinaryMaya (mayaBool μ) :=
  ⟨finite_mayaBool_perturbation μ, μ.card, zeroChargeOnBox_mayaBool μ⟩

/-- Every configuration charged by the Poissonized Plancherel Maya law is an
ordinary Maya configuration. -/
theorem support_poissonizedPlancherelMayaPMF (r : ℝ≥0) :
    (poissonizedPlancherelMayaPMF r).support ⊆ {η | IsOrdinaryMaya η} := by
  rw [poissonizedPlancherelMayaPMF, PMF.support_map]
  rintro η ⟨Λ, hΛ, rfl⟩
  exact isOrdinaryMaya_mayaBool Λ.2.1

end PlancherelMaya

end LargestTypicalDegrees

namespace LargestTypicalDegrees.PlancherelMaya

open scoped Classical
open Poissonized

/-- Flip the vacuum on a prescribed finite set of sites. -/
def flipVacuum (S : Finset ℤ) : ℤ → Bool :=
  fun i => if i ∈ S then !(vacuumBool i) else vacuumBool i

lemma finitePerturbation_subset_range_flipVacuum :
    {η : ℤ → Bool | {i | η i ≠ vacuumBool i}.Finite} ⊆ Set.range flipVacuum := by
  intro η hη
  let S := hη.toFinset
  have hmem (i : ℤ) : i ∈ S ↔ η i ≠ vacuumBool i := by
    simp [S]
  refine ⟨S, ?_⟩
  funext i
  by_cases hiS : i ∈ S
  · have hne := (hmem i).mp hiS
    simp only [flipVacuum, if_pos hiS]
    cases hi : η i <;> cases hv : vacuumBool i <;> simp_all
  · have heq : η i = vacuumBool i := by
      by_contra hne
      exact hiS ((hmem i).mpr hne)
    simp [flipVacuum, hiS, heq]

/-- Finite Boolean perturbations of a fixed configuration form a countable
set, hence a measurable event in the product measurable space. -/
theorem finiteMayaPerturbation_countable :
    {η : ℤ → Bool | {i | η i ≠ vacuumBool i}.Finite}.Countable :=
  (Set.countable_range flipVacuum).mono finitePerturbation_subset_range_flipVacuum

theorem isOrdinaryMaya_countable : {η : ℤ → Bool | IsOrdinaryMaya η}.Countable :=
  finiteMayaPerturbation_countable.mono fun _ h => h.1

/-- The ordinary-Maya event has full Poissonized Plancherel mass. -/
theorem measure_isOrdinaryMaya (r : ℝ≥0) :
    (poissonizedPlancherelMayaPMF r).toMeasure {η | IsOrdinaryMaya η} = 1 :=
  ((poissonizedPlancherelMayaPMF r).toMeasure_apply_eq_one_iff
    isOrdinaryMaya_countable.measurableSet).2 (support_poissonizedPlancherelMayaPMF r)

/-- Almost every Poissonized Plancherel Maya configuration is a finite,
zero-charge perturbation of the vacuum. -/
theorem ae_isOrdinaryMaya (r : ℝ≥0) :
    ∀ᵐ η ∂(poissonizedPlancherelMayaPMF r).toMeasure, IsOrdinaryMaya η := by
  apply MeasureTheory.ae_iff.mpr
  apply ((poissonizedPlancherelMayaPMF r).toMeasure_apply_eq_zero_iff
    (show MeasurableSet {η | ¬IsOrdinaryMaya η} from
      isOrdinaryMaya_countable.measurableSet.compl)).2
  exact Set.disjoint_left.mpr fun _ hη hnot => hnot (support_poissonizedPlancherelMayaPMF r hη)

/-- At rate zero, the rank PMF is the point mass at rank zero. -/
theorem poissonRankPMF_zero : poissonRankPMF 0 = PMF.pure 0 := by
  ext n
  cases n with
  | zero => simp [poissonRankPMF_apply, poissonWeight]
  | succ n => simp [poissonRankPMF_apply, poissonWeight]

lemma rankZero_diagram_eq_bot (μ : YoungDiagramOf 0) : μ.1 = (⊥ : YoungDiagram) := by
  apply YoungDiagram.ext
  exact Finset.card_eq_zero.mp μ.2

/-- The empty Young diagram has exactly the vacuum Maya configuration. -/
theorem mayaBool_bot : mayaBool (⊥ : YoungDiagram) = vacuumBool := by
  have hcol : (⊥ : YoungDiagram).colLen 0 = 0 := by
    simp [YoungDiagram.colLen]
  have hrow : (⊥ : YoungDiagram).rowLen 0 = 0 := by
    simp [YoungDiagram.rowLen]
  funext i
  by_cases hi : i < 0
  · have hp : particle (⊥ : YoungDiagram) i := by
      apply particle_of_lt_neg_height
      simpa [hcol] using hi
    simp [mayaBool, vacuumBool, hp, hi]
  · have hh : hole (⊥ : YoungDiagram) i := by
      intro hp
      have hlt := particle_lt_rowLen_zero hp
      rw [hrow] at hlt
      exact hi hlt
    change ¬ particle (⊥ : YoungDiagram) i at hh
    simp [mayaBool, vacuumBool, hh, hi]

/-- Every rank-zero diagram maps to the vacuum. -/
lemma allMaya_rankZero_const :
    allMaya ∘ rankToAll 0 = Function.const (YoungDiagramOf 0) vacuumBool := by
  funext μ
  change mayaBool μ.1 = vacuumBool
  rw [rankZero_diagram_eq_bot μ]
  exact mayaBool_bot

/-- **Endpoint identification on the Plancherel side.**  At rate zero the
Maya law is exactly the point mass on the vacuum. -/
theorem poissonizedPlancherelMayaPMF_zero :
    poissonizedPlancherelMayaPMF 0 = PMF.pure vacuumBool := by
  unfold poissonizedPlancherelMayaPMF poissonizedPlancherelPMF
  rw [poissonRankPMF_zero, PMF.pure_bind, PMF.map_comp,
    allMaya_rankZero_const, PMF.map_const]

end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open scoped Classical Nat
open Poissonized

/-- Explicit rank weight as representation degree squared divided by `n!`. -/
theorem diagramPlancherelWeight_eq_degree (n : ℕ) (μ : YoungDiagramOf n) :
    diagramPlancherelWeight n μ =
      (((canonicalSymmetricSaxlPartitionTable n).table.degree
        ((diagramIndexEquiv n).symm μ) : ℕ) : ℝ) ^ 2 / (n.factorial : ℝ) := by
  unfold diagramPlancherelWeight RealCharacterTable.plancherelWeight
  rw [PartitionRealCharacterTable.natCard_sym]

/-- The canonical diagram index is just the accepted partition/diagram
equivalence, since the canonical Specht table has the identity indexing. -/
@[simp] theorem diagramIndexEquiv_symm_apply (n : ℕ) (μ : YoungDiagramOf n) :
    (diagramIndexEquiv n).symm μ = (partitionYoungDiagramEquiv n).symm μ := by
  rfl

/-- Rank Plancherel weight as the square of the actual accepted word-space
Specht finrank, divided by `n!`.  This is not a tableau-count assertion. -/
theorem diagramPlancherelWeight_eq_spechtFinrank (n : ℕ) (μ : YoungDiagramOf n) :
    diagramPlancherelWeight n μ =
      ((Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau
        ((partitionYoungDiagramEquiv n).symm μ))) : ℕ) : ℝ) ^ 2 /
        (n.factorial : ℝ) := by
  rw [diagramPlancherelWeight_eq_degree, diagramIndexEquiv_symm_apply,
    canonicalSymmetricSaxlPartitionTable_degree]

/-- The Poissonized atom mass in fully explicit degree form. -/
theorem poissonizedPlancherelPMF_apply_degree (r : ℝ≥0) (n : ℕ)
    (μ : YoungDiagramOf n) :
    poissonizedPlancherelPMF r ⟨n, μ⟩ = ENNReal.ofReal
      (poissonWeight r n *
        ((((canonicalSymmetricSaxlPartitionTable n).table.degree
          ((diagramIndexEquiv n).symm μ) : ℕ) : ℝ) ^ 2 / (n.factorial : ℝ))) := by
  rw [poissonizedPlancherelPMF_apply, diagramPlancherelWeight_eq_degree,
    ← ENNReal.ofReal_mul (poissonWeight_nonneg r n)]

/-- Distinct Young diagrams have distinct Boolean Maya configurations. -/
theorem mayaBool_injective : Function.Injective mayaBool := by
  intro μ ν hμν
  have hp : ∀ i, particle μ i ↔ particle ν i := by
    intro i
    have h := congrFun hμν i
    simp only [mayaBool, decide_eq_decide] at h
    exact h
  have hr : Set.range (beta μ) = Set.range (beta ν) := by
    ext i
    exact hp i
  have hf : StrictMono (fun r => -beta μ r) := by
    intro a b hab
    exact neg_lt_neg (beta_strictAnti μ hab)
  have hg : StrictMono (fun r => -beta ν r) := by
    intro a b hab
    exact neg_lt_neg (beta_strictAnti ν hab)
  have hrNeg : Set.range (fun r => -beta μ r) = Set.range (fun r => -beta ν r) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨s, hs⟩ := hr ▸ (Set.mem_range_self (f := beta μ) r)
      exact ⟨s, congrArg Neg.neg hs⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨s, hs⟩ := hr.symm ▸ (Set.mem_range_self (f := beta ν) r)
      exact ⟨s, congrArg Neg.neg hs⟩
  have hneg := (hf.range_inj hg).mp hrNeg
  have hbeta : beta μ = beta ν := by
    funext r
    have hb := congrFun hneg r
    exact neg_injective hb
  apply YoungDiagram.ext
  ext ⟨r, c⟩
  change (r, c) ∈ μ ↔ (r, c) ∈ ν
  rw [μ.mem_iff_lt_rowLen, ν.mem_iff_lt_rowLen]
  have hb := congrFun hbeta r
  dsimp [beta] at hb
  omega

/-- The ranked Maya map is injective as well; the rank is recovered from the
cardinality of the uniquely determined underlying diagram. -/
theorem allMaya_injective : Function.Injective allMaya := by
  rintro ⟨n, μ⟩ ⟨m, ν⟩ h
  change mayaBool μ.1 = mayaBool ν.1 at h
  have hdiag : μ.1 = ν.1 := mayaBool_injective h
  have hnm : n = m := by
    rw [← μ.2, ← ν.2, hdiag]
  subst m
  have hμν : μ = ν := Subtype.ext hdiag
  cases hμν
  rfl

/-- Atom formula for an injective PMF pushforward. -/
lemma map_apply_image_of_injective {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (p : PMF α) (a : α) : p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · rw [if_pos rfl]
  · intro b hba
    have hne : f a ≠ f b := by
      intro h
      exact hba (hf h).symm
    rw [if_neg hne]

/-- The Maya mass at a diagram's own configuration is exactly its Plancherel
mass; no sum over distinct diagrams is hidden in the pushforward. -/
theorem poissonizedPlancherelMayaPMF_apply_image (r : ℝ≥0) (Λ : AllYoungDiagrams) :
    poissonizedPlancherelMayaPMF r (allMaya Λ) = poissonizedPlancherelPMF r Λ := by
  exact map_apply_image_of_injective allMaya allMaya_injective
    (poissonizedPlancherelPMF r) Λ

end LargestTypicalDegrees.PlancherelMaya

namespace LargestTypicalDegrees.PlancherelMaya

open scoped Classical Nat NNReal
open Poissonized

/-- The rank marginal of Poissonized Plancherel measure is exactly Poisson. -/
theorem map_fst_poissonizedPlancherelPMF (r : ℝ≥0) :
    (poissonizedPlancherelPMF r).map Sigma.fst = poissonRankPMF r := by
  unfold poissonizedPlancherelPMF
  rw [PMF.map_bind]
  have h : (fun n => ((diagramPlancherelPMF n).map (rankToAll n)).map Sigma.fst) =
      (fun n => PMF.pure n) := by
    funext n
    rw [PMF.map_comp]
    change (diagramPlancherelPMF n).map (Function.const _ n) = PMF.pure n
    exact PMF.map_const _ _
  rw [h, PMF.bind_pure]

/-- Every character-table degree gives a strictly positive Plancherel weight. -/
lemma diagramPlancherelWeight_pos (n : ℕ) (μ : YoungDiagramOf n) :
    0 < diagramPlancherelWeight n μ := by
  rw [diagramPlancherelWeight_eq_degree]
  have hd := (canonicalSymmetricSaxlPartitionTable n).table.degree_pos
    ((diagramIndexEquiv n).symm μ)
  have hdR : (0 : ℝ) < (((canonicalSymmetricSaxlPartitionTable n).table.degree
    ((diagramIndexEquiv n).symm μ) : ℕ) : ℝ) := by exact_mod_cast hd
  positivity

/-- At positive Poisson rate, every ranked Young diagram has positive mass. -/
lemma poissonizedPlancherelPMF_pos {r : ℝ≥0} (hr : 0 < r) (Λ : AllYoungDiagrams) :
    0 < poissonizedPlancherelPMF r Λ := by
  obtain ⟨n, μ⟩ := Λ
  rw [poissonizedPlancherelPMF_apply]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (poissonWeight_pos hr n)).ne'
    (ENNReal.ofReal_pos.mpr (diagramPlancherelWeight_pos n μ)).ne'

/-- At positive rate the Plancherel support is the entire diagram space. -/
theorem support_poissonizedPlancherelPMF (r : ℝ≥0) (hr : 0 < r) :
    (poissonizedPlancherelPMF r).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro Λ
  rw [PMF.mem_support_iff]
  exact (poissonizedPlancherelPMF_pos hr Λ).ne'

/-- At positive rate the Maya support is exactly the image of all diagrams. -/
theorem support_poissonizedPlancherelMayaPMF_eq_range (r : ℝ≥0) (hr : 0 < r) :
    (poissonizedPlancherelMayaPMF r).support = Set.range allMaya := by
  rw [poissonizedPlancherelMayaPMF, PMF.support_map,
    support_poissonizedPlancherelPMF r hr]
  exact Set.image_univ

end LargestTypicalDegrees.PlancherelMaya
