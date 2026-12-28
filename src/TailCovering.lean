/-
Tail-bound form of homogeneous covering data and its Gauss--Poisson assembly.

`HomogeneousTailBound` is the exact consequence of homogeneous CNA proved in
`OrderedConcentration`.  Using it directly avoids claiming that the external
random ordering is a filtration on the original configuration space.
-/
import OrderedConcentration
import NonhomogeneousConcentration
import OneJumpCover

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset List Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase13

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase10
open LargestTypicalDegrees.Concentration.Phase12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
  [StandardBorelSpace (Finset ι)]

/-- Conditional negative association on every positive-mass rank stratum. -/
def RankConditionalCNA {mι : MeasurableSpace (Finset ι)} (p : PMF (Finset ι)) : Prop :=
  letI : MeasurableSpace (Finset ι) := mι
  ∀ (k : ℕ) (hk : HasRankMass p k),
    ConditionalNegativeAssociation (cardConditionPMF p k hk)

/-- The sharp rank-fiber tail bound supplied by homogeneous CNA. -/
def HomogeneousTailBound (p : PMF (Finset ι)) (f : Finset ι → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : HasRankMass p k) {ε : ℝ}, 0 ≤ ε →
    (cardConditionPMF p k hk).toMeasure.real
      {S | ε ≤ f S - rankConditionalMean p f k} ≤ Real.exp (-ε ^ 2 / (8 * k))

/-- Rank-conditional CNA gives the tail-bound form of homogeneous covering. -/
theorem homogeneousTailBound_of_rankCNA {p : PMF (Finset ι)}
    (hCNA : RankConditionalCNA (mι := mι) p) {f : Finset ι → ℝ}
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) :
    HomogeneousTailBound p f := by
  intro k hk ε hε
  have h := measureReal_sub_mean_le_exp_of_hasFixedRank_CNA (hCNA k hk)
    (hasFixedRank_cardConditionPMF hk) hf hε
  simpa only [rankConditionalMean, dif_pos hk] using h

/-- The original one-step-cover interface also implies the tail interface. -/
theorem homogeneousTailBound_of_coverData {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hdata : HomogeneousCoverData p f) (hf : Measurable[mι] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B) : HomogeneousTailBound p f := by
  intro k hk ε hε
  exact measureReal_residual_cardCondition_le hdata hf hB k hk hε

/-- On rank zero, every positive-residual event is empty, independently of
any covering hypothesis. -/
lemma measureReal_residual_cardCondition_zero_eq_zero_any {p : PMF (Finset ι)}
    (f : Finset ι → ℝ) (hk : HasRankMass p 0) {ε : ℝ} (hε : 0 < ε) :
    (cardConditionPMF p 0 hk).toMeasure.real
      {S | ε ≤ f S - rankConditionalMean p f 0} = 0 := by
  let q := cardConditionPMF p 0 hk
  have hq : HasFixedRank q 0 := hasFixedRank_cardConditionPMF hk
  have hsupport : q.support ⊆ {∅} := by
    intro S hS
    have hc := hq S ((PMF.mem_support_iff _ _).mp hS)
    simpa using hc
  have hpure : q = PMF.pure ∅ := pmf_eq_pure_of_support_subset q hsupport
  have hmean : rankConditionalMean p f 0 = f ∅ := by
    rw [rankConditionalMean, dif_pos hk]
    change (∫ S, f S ∂q.toMeasure) = f ∅
    rw [hpure]
    classical
    simp [PMF.integral_eq_sum, apply_ite]
  have hset : {S | ε ≤ f S - rankConditionalMean p f 0} =ᵐ[q.toMeasure]
      (∅ : Set (Finset ι)) := by
    filter_upwards [ae_mem_support q] with S hS
    have hSE : S = ∅ := hsupport hS
    apply propext
    change (ε ≤ f S - rankConditionalMean p f 0 ↔ False)
    rw [hSE, hmean]
    simp only [sub_self]
    exact ⟨fun h => (not_le_of_gt hε) h, False.elim⟩
  calc
    q.toMeasure.real {S | ε ≤ f S - rankConditionalMean p f 0} =
        q.toMeasure.real ∅ := measureReal_congr hset
    _ = 0 := by simp

lemma residual_fiber_le_of_tailBound {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (htail : HomogeneousTailBound p f) {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (j : Fin (Fintype.card ι + 1)) :
    (∑ S ∈ Finset.univ with configRank S = j,
      (p S).toReal * eventWeight (residualSet p f μ a) S) ≤
    (totalCountPMF p j.1).toReal * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
  classical
  by_cases hcut : (j.1 : ℝ) ≤ μ + a / 2
  · by_cases hk : HasRankMass p j.1
    · have hfiber : (∑ S ∈ Finset.univ with configRank S = j,
          (p S).toReal * eventWeight (residualSet p f μ a) S) =
          p.toMeasure.real {S | S.card = j.1 ∧
            a / 2 ≤ f S - rankConditionalMean p f j.1} := by
        rw [pmf_measureReal_eq_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hr : configRank S = j
        · have hcard : S.card = j.1 := (configRank_eq_iff S j).mp hr
          by_cases hp : p S = 0
          · simp [hp]
          · have hkS : HasRankMass p S.card := ⟨S, rfl, (PMF.mem_support_iff _ _).mpr hp⟩
            have heq : extendedRankConditionalMean p f j.1 = rankConditionalMean p f j.1 :=
              extendedRankConditionalMean_eq_of_hasRankMass f hk
            have hcutS : (S.card : ℝ) ≤ μ + a / 2 := by
              rw [hcard]
              exact hcut
            simp [residualSet, eventWeight, hcard, hcut, heq, hr]
        · have hcard : S.card ≠ j.1 := by
            intro hc
            exact hr ((configRank_eq_iff S j).mpr hc)
          have hR : eventWeight {T : Finset ι | T.card = j.1 ∧
              a / 2 ≤ f T - rankConditionalMean p f j.1} S = 0 := by
            simp [eventWeight, hcard]
          simp only [hr, if_false, hR, mul_zero]
      rw [hfiber, measureReal_rank_residual_eq p f j.1 hk]
      by_cases ha0 : a = 0
      · subst a
        have hbound := htail j.1 hk
          (show 0 ≤ (0 : ℝ) / 2 by norm_num)
        have hmul := mul_le_mul_of_nonneg_left
          (a := (totalCountPMF p j.1).toReal) hbound (ENNReal.toReal_nonneg)
        norm_num at hmul ⊢
        exact hmul
      · by_cases hj0 : j.1 = 0
        · have hj : j = (0 : Fin (Fintype.card ι + 1)) := Fin.ext hj0
          subst j
          simp only [Fin.val_zero] at hk ⊢
          rw [measureReal_residual_cardCondition_zero_eq_zero_any f hk
            (show 0 < a / 2 by linarith [lt_of_le_of_ne ha (Ne.symm ha0)])]
          simp only [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
        · have hbound := htail j.1 hk
            (show 0 ≤ a / 2 by linarith)
          calc
            (totalCountPMF p j.1).toReal * (cardConditionPMF p j.1 hk).toMeasure.real
                {S | a / 2 ≤ f S - rankConditionalMean p f j.1} ≤
              (totalCountPMF p j.1).toReal * Real.exp (-(a / 2) ^ 2 / (8 * j.1)) :=
                mul_le_mul_of_nonneg_left hbound (ENNReal.toReal_nonneg)
            _ ≤ (totalCountPMF p j.1).toReal * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) :=
                mul_le_mul_of_nonneg_left
                  (residual_exponent_le hμ ha (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hcut)
                  (ENNReal.toReal_nonneg)
    · have hzero : (∑ S ∈ Finset.univ with configRank S = j,
          (p S).toReal * eventWeight (residualSet p f μ a) S) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hr : configRank S = j := (Finset.mem_filter.mp hS).2
        have hcard : S.card = j.1 := (configRank_eq_iff S j).mp hr
        have hp : p S = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hsupp
          exact hk ⟨S, hcard, hsupp⟩
        simp [hp]
      rw [hzero]
      positivity
  · have hzero : (∑ S ∈ Finset.univ with configRank S = j,
        (p S).toReal * eventWeight (residualSet p f μ a) S) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hr : configRank S = j := (Finset.mem_filter.mp hS).2
      have hcard : S.card = j.1 := (configRank_eq_iff S j).mp hr
      have hnot : ¬(S.card : ℝ) ≤ μ + a / 2 := by
        rw [hcard]
        exact hcut
      simp [residualSet, eventWeight, hnot]
    rw [hzero]
    positivity

/-- The residual term on ranks below the cutoff has the same exponential
bound as the other two terms. -/
theorem measureReal_residualSet_le_of_tailBound {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (htail : HomogeneousTailBound p f) {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) :
    p.toMeasure.real (residualSet p f μ a) ≤ Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
  classical
  rw [pmf_measureReal_eq_sum]
  have hfiber := Finset.sum_fiberwise Finset.univ configRank
    (fun S : Finset ι => (p S).toReal * eventWeight (residualSet p f μ a) S)
  calc
    (∑ S, (p S).toReal * eventWeight (residualSet p f μ a) S) =
        ∑ j : Fin (Fintype.card ι + 1), ∑ S ∈ Finset.univ with configRank S = j,
          (p S).toReal * eventWeight (residualSet p f μ a) S := hfiber.symm
    _ ≤ ∑ j : Fin (Fintype.card ι + 1),
        (totalCountPMF p j.1).toReal * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact residual_fiber_le_of_tailBound htail hμ ha j
    _ = (∑ j : Fin (Fintype.card ι + 1), (totalCountPMF p j.1).toReal) *
        Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by rw [Finset.sum_mul]
    _ = Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by rw [sum_count_mass, one_mul]



/-- **Gauss--Poisson assembly from rank-fiber tail bounds.**  Strong
Rayleigh and adjacent-rank covering remain explicit; the ordered-space CNA
argument supplies the residual term through `HomogeneousTailBound`. -/
theorem measureReal_largeDeviation_le_three_mul_exp_of_tailBound
    {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (hTail : HomogeneousTailBound p f)
    (hf : Measurable[mι] f) {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {a : ℝ} (ha : 0 ≤ a) :
    p.toMeasure.real {S | a ≤ f S - (∫ T, f T ∂p.toMeasure)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * totalCountMean p))) := by
  let μ := totalCountMean p
  let m := ∫ T, f T ∂p.toMeasure
  let A : Set (Finset ι) := {S | μ + a / 2 ≤ (S.card : ℝ)}
  let C : Set (Finset ι) :=
    {S | a / 2 ≤ extendedRankConditionalMean p f S.card - m}
  let R := residualSet p f μ a
  let E := Real.exp (-a ^ 2 / (16 * (a + 2 * μ)))
  have hε : 0 ≤ a / 2 := by linarith
  have hexp := half_deviation_exponent (μ := μ) (a := a) hμ ha
  have hcount : p.toMeasure.real A ≤ E := by
    have hmap := (measurePreserving_totalCount p).measureReal_preimage
      (MeasurableSet.of_discrete :
        MeasurableSet {n : ℕ | a / 2 ≤ (n : ℝ) - μ}).nullMeasurableSet
    have hpre : (fun S : Finset ι => S.card) ⁻¹' {n : ℕ | a / 2 ≤ (n : ℝ) - μ} = A := by
      ext S
      constructor
      · intro h
        change a / 2 ≤ (S.card : ℝ) - μ at h
        change μ + a / 2 ≤ (S.card : ℝ)
        linarith
      · intro h
        change μ + a / 2 ≤ (S.card : ℝ) at h
        change a / 2 ≤ (S.card : ℝ) - μ
        linarith
    rw [hpre] at hmap
    have htail := measureReal_totalCountPMF_ge_le_bernstein
      (p := p) hSR hμ hε
    change (totalCountPMF p).toMeasure.real {n : ℕ | a / 2 ≤ (n : ℝ) - μ} ≤
      Real.exp (-(a / 2) ^ 2 / (8 * (μ + a / 2))) at htail
    rw [hexp] at htail
    rw [hmap]
    exact htail
  have hmean : p.toMeasure.real C ≤ E := by
    have hmap := (measurePreserving_totalCount p).measureReal_preimage
      (MeasurableSet.of_discrete :
        MeasurableSet {k : ℕ | a / 2 ≤ extendedRankConditionalMean p f k - m}).nullMeasurableSet
    have hpre : (fun S : Finset ι => S.card) ⁻¹'
        {k : ℕ | a / 2 ≤ extendedRankConditionalMean p f k - m} = C := by
      ext S
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_ofPred_eq]
      rfl
    rw [hpre] at hmap
    have htail := measureReal_extendedRankConditionalMean_centered_ge_le_bernstein
      hSR hcover f hfLip hμ hε
    change (totalCountPMF p).toMeasure.real
      {k : ℕ | a / 2 ≤ extendedRankConditionalMean p f k - m} ≤
        Real.exp (-(a / 2) ^ 2 / (8 * (μ + a / 2))) at htail
    rw [hexp] at htail
    rw [hmap]
    exact htail
  have hres : p.toMeasure.real R ≤ E := by
    exact measureReal_residualSet_le_of_tailBound hTail hμ ha
  have hsubset : {S | a ≤ f S - m} ⊆ A ∪ (C ∪ R) := by
    intro S hS
    by_cases hA : S ∈ A
    · exact Or.inl hA
    · by_cases hC : S ∈ C
      · exact Or.inr (Or.inl hC)
      · apply Or.inr (Or.inr ?_)
        have hAle : (S.card : ℝ) ≤ μ + a / 2 := by
          exact le_of_lt (by simpa [A] using hA)
        have hClt : extendedRankConditionalMean p f S.card - m < a / 2 := by
          simpa [C] using hC
        have hbad : a ≤ f S - m := hS
        change a / 2 ≤ f S - extendedRankConditionalMean p f S.card ∧
          (S.card : ℝ) ≤ μ + a / 2
        exact ⟨by linarith, hAle⟩
  calc
    p.toMeasure.real {S | a ≤ f S - m} ≤ p.toMeasure.real (A ∪ (C ∪ R)) :=
      measureReal_mono hsubset
    _ ≤ p.toMeasure.real A + p.toMeasure.real (C ∪ R) := measureReal_union_le _ _
    _ ≤ p.toMeasure.real A + (p.toMeasure.real C + p.toMeasure.real R) :=
      add_le_add (le_refl _) (measureReal_union_le _ _)
    _ ≤ E + (E + E) := by
      simpa only [add_assoc] using add_le_add (add_le_add hcount hmean) hres
    _ = 3 * E := by ring



/-- **Gauss--Poisson concentration under SR, adjacent-rank covering, and
rank-conditional CNA.**  Unlike the older interface, no filtration on the
original configuration space is required. -/
theorem measureReal_largeDeviation_le_three_mul_exp_of_rankCNA
    {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (hCNA : RankConditionalCNA (mι := mι) p)
    (hf : Measurable[mι] f) {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {a : ℝ} (ha : 0 ≤ a) :
    p.toMeasure.real {S | a ≤ f S - (∫ T, f T ∂p.toMeasure)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * totalCountMean p))) := by
  exact measureReal_largeDeviation_le_three_mul_exp_of_tailBound hSR hcover
    (homogeneousTailBound_of_rankCNA hCNA hfLip) hf hB hfLip hμ ha

end LargestTypicalDegrees.Concentration.Phase13
