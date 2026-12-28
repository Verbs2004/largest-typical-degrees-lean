/-
Conditional negative association of fixed-rank strong-Rayleigh laws.

A cylinder conditional is a positive normalization of finitely many raw
coordinate pins.  The integrated pinning class therefore applies directly;
no stability assertion for projection or rank-conditioned laws is added here.
-/
import RankComponentStability
import RayleighPairwise

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase23

attribute [local instance] Classical.propDecidable

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized weights on a Boolean cylinder. -/
noncomputable def cylinderWeight (μ : Finset ι → ℝ) (A x : Finset ι) :
    Finset ι → ℝ :=
  fun S => if S ∩ A = x ∩ A then μ S else 0

/-- Real weights of a finite PMF filter, with the normalizing sum made
explicit. -/
lemma configurationWeight_filter (q : PMF (Finset ι)) (E : Set (Finset ι))
    (h : ∃ S, S ∈ E ∧ S ∈ q.support) (S : Finset ι) :
    configurationWeight (q.filter E h) S =
      (∑ T, if T ∈ E then configurationWeight q T else 0)⁻¹ *
        if S ∈ E then configurationWeight q S else 0 := by
  classical
  unfold configurationWeight
  rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hsum : (∑' T, E.indicator q T).toReal =
      ∑ T, if T ∈ E then (q T).toReal else 0 := by
    rw [tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro T hT
      by_cases hTE : T ∈ E <;> simp [Set.indicator, hTE]
    · intro T hT
      by_cases hTE : T ∈ E <;> simp [Set.indicator, hTE, q.apply_ne_top]
  rw [hsum]
  by_cases hSE : S ∈ E <;> simp [Set.indicator, hSE, mul_comm]

/-- Splitting off one coordinate splits a cylinder into its bit and the
remaining cylinder. -/
lemma cylinder_insert_eq_iff {S A x : Finset ι} {e : ι} (he : e ∉ A) :
    S ∩ insert e A = x ∩ insert e A ↔
      (e ∈ S ↔ e ∈ x) ∧ S ∩ A = x ∩ A := by
  constructor
  · intro h
    have hbit : (e ∈ S ↔ e ∈ x) := by
      have heq := Finset.ext_iff.mp h e
      simpa using heq
    refine ⟨hbit, ?_⟩
    ext i
    by_cases hie : i = e
    · subst i
      simp [he]
    · have hi := Finset.ext_iff.mp h i
      simpa [hie] using hi
  · rintro ⟨hbit, hbase⟩
    ext i
    by_cases hie : i = e
    · subst i
      simpa using hbit
    · have hi := Finset.ext_iff.mp hbase i
      simpa [hie] using hi

/-- The insert recursion for cylinder weights. -/
lemma cylinderWeight_insert (μ : Finset ι → ℝ) {A x : Finset ι} {e : ι}
    (he : e ∉ A) :
    cylinderWeight μ (insert e A) x =
      if e ∈ x then weightCondOne e (cylinderWeight μ A x)
      else weightCondZero e (cylinderWeight μ A x) := by
  funext S
  simp only [cylinderWeight]
  simp only [cylinder_insert_eq_iff he]
  by_cases hx : e ∈ x <;> by_cases hS : e ∈ S <;>
    by_cases hbase : S ∩ A = x ∩ A <;>
      simp [hx, hS, hbase, weightCondOne, weightCondZero, cylinderWeight]

/-- Every cylinder weight is obtained by raw coordinate pins. -/
theorem weightPinning_cylinderWeight (μ : Finset ι → ℝ) (A : Finset ι) :
    ∀ x : Finset ι, WeightPinning μ (cylinderWeight μ A x) := by
  induction A using Finset.induction_on with
  | empty =>
      intro x
      convert WeightPinning.root (μ := μ) using 1
      funext S
      simp [cylinderWeight]
  | @insert e A he ih =>
      intro x
      rw [cylinderWeight_insert μ he]
      split_ifs with hx
      · exact WeightPinning.one e (ih x)
      · exact WeightPinning.zero e (ih x)

/-- Raw pinning commutes with a common positive or nonnegative rescaling. -/
theorem weightPinning_scale {μ ν : Finset ι → ℝ} (c : ℝ)
    (h : WeightPinning μ ν) :
    WeightPinning (fun S => c * μ S) (fun S => c * ν S) := by
  induction h with
  | root => exact WeightPinning.root
  | zero e h ih =>
      convert WeightPinning.zero e ih using 1
      funext S
      by_cases hS : e ∈ S <;> simp [weightCondZero, hS]
  | one e h ih =>
      convert WeightPinning.one e ih using 1
      funext S
      by_cases hS : e ∈ S <;> simp [weightCondOne, hS]

/-- Positive rescaling preserves the generating polynomial up to the same
nonzero scalar. -/
lemma weightPolynomial_scale (μ : Finset ι → ℝ) (c : ℝ) :
    weightPolynomial (fun S => c * μ S) = MvPolynomial.C c * weightPolynomial μ := by
  classical
  unfold weightPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [MvPolynomial.C_mul]
  ring

/-- Negative association for any positively rescaled raw-pin descendant of a
nonnegative fixed-rank strong-Rayleigh weight. -/
theorem negativeAssociation_of_weightPinning_scale {d : ℕ}
    {μ : Finset ι → ℝ} (hμ : ∀ S, 0 ≤ μ S)
    (hrank : WeightFixedRank d μ)
    (hSR : StrongRayleighRealPolynomial (weightPolynomial μ))
    {c : ℝ} (hc : 0 < c)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    {p : PMF (Finset ι)}
    (hp : WeightPinning (fun S => c * μ S) (configurationWeight p)) :
    NegativeAssociation p := by
  have hnn : ∀ S, 0 ≤ c * μ S := fun S => mul_nonneg hc.le (hμ S)
  have hrank' : WeightFixedRank d (fun S => c * μ S) := by
    intro S hS
    apply hrank S
    intro hzero
    apply hS
    simp [hzero]
  have hSR' : StrongRayleighRealPolynomial
      (weightPolynomial (fun S => c * μ S)) := by
    rw [weightPolynomial_scale]
    exact strongRayleighRealPolynomial_C_mul hSR (ne_of_gt hc)
  exact negativeAssociation_of_weightPairwiseClass
    (weightPinningClass (fun S => c * μ S) hnn hrank' hSR') hp

/-- A fixed-rank PMF has fixed-rank real configuration weights. -/
lemma weightFixedRank_configurationWeight_of_hasFixedRank {d : ℕ}
    {q : PMF (Finset ι)} (hq : HasFixedRank q d) :
    WeightFixedRank d (configurationWeight q) := by
  intro S hS
  apply hq S
  intro hzero
  apply hS
  simp [configurationWeight, hzero]

/-- Every nonempty cylinder has positive unnormalized mass. -/
lemma cylinderWeight_mass_pos {q : PMF (Finset ι)} {A x : Finset ι}
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ q.support) :
    0 < ∑ S, cylinderWeight (configurationWeight q) A x S := by
  classical
  obtain ⟨S, hEq, hS⟩ := h
  apply Finset.sum_pos'
  · intro T hT
    by_cases hTE : T ∩ A = x ∩ A <;>
      simp [cylinderWeight, hTE, configurationWeight_nonneg]
  · refine ⟨S, Finset.mem_univ S, ?_⟩
    have hqS : 0 < configurationWeight q S :=
      ENNReal.toReal_pos ((PMF.mem_support_iff q S).mp hS) (q.apply_ne_top S)
    simp [cylinderWeight, hEq, hqS]

/-- Exact weights of a cylinder conditional, as a positive rescaling of its
raw cylinder weights. -/
lemma configurationWeight_cylinderConditionPMF (q : PMF (Finset ι)) (A x : Finset ι)
    (h : ∃ S, S ∩ A = x ∩ A ∧ S ∈ q.support) :
    configurationWeight (cylinderConditionPMF q A x h) =
      fun S => (∑ T, cylinderWeight (configurationWeight q) A x T)⁻¹ *
        cylinderWeight (configurationWeight q) A x S := by
  funext S
  simpa only [cylinderConditionPMF, cylinderWeight, Set.mem_setOf_eq] using
    configurationWeight_filter q {T | T ∩ A = x ∩ A} h S

/-- **Fixed-rank SR implies full conditional negative association.** -/
theorem conditionalNegativeAssociation_of_strongRayleigh_fixedRank {d : ℕ}
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    (q : PMF (Finset ι)) (hrank : WeightFixedRank d (configurationWeight q))
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial q)) :
    ConditionalNegativeAssociation q := by
  intro A x h
  let μ := configurationWeight q
  let w := cylinderWeight μ A x
  let c := (∑ S, w S)⁻¹
  have hmass : 0 < ∑ S, w S := by
    simpa only [μ, w] using cylinderWeight_mass_pos (q := q) (A := A) (x := x) h
  have hc : 0 < c := inv_pos.mpr hmass
  have hweight : StrongRayleighRealPolynomial (weightPolynomial μ) := by
    simpa only [weightPolynomial, configurationPolynomial, μ] using hSR
  apply negativeAssociation_of_weightPinning_scale
    (μ := μ) (configurationWeight_nonneg q) hrank hweight hc
  have hp := weightPinning_scale c (weightPinning_cylinderWeight μ A x)
  rw [configurationWeight_cylinderConditionPMF]
  simpa only [c, w, μ] using hp

end LargestTypicalDegrees.Concentration.Phase23
