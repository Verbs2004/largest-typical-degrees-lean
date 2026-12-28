/-
Gauss--Poisson assembly from adjacent-rank covering and homogeneous one-step
covers on every rank stratum.  The covering data remains explicit.
-/
import OneStepCoveringExtras
import RankTower

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
  [StandardBorelSpace (Finset ι)]

/-- Natural-filtration covering data on every positive-rank stratum. -/
def HomogeneousCoverData (p : PMF (Finset ι)) (f : Finset ι → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : HasRankMass p k), ∃ ℱ : Filtration ℕ mι,
    OneStepConditionalCover (cardConditionPMF p k hk).toMeasure ℱ f 2 ∧
      (cardConditionPMF p k hk).toMeasure[f | ℱ 0] =ᵐ[
        (cardConditionPMF p k hk).toMeasure]
        (fun _ => rankConditionalMean p f k) ∧
      (cardConditionPMF p k hk).toMeasure[f | ℱ k] =ᵐ[
        (cardConditionPMF p k hk).toMeasure] f

lemma integral_eventWeight_eq_measureReal (p : PMF (Finset ι)) (E : Set (Finset ι)) :
    (∫ S, eventWeight E S ∂p.toMeasure) = p.toMeasure.real E := by
  classical
  rw [← integral_indicator_one (Set.toFinite E).measurableSet]
  apply integral_congr_ae
  filter_upwards with S
  by_cases hS : S ∈ E <;> simp [eventWeight, Set.indicator, hS]

lemma pmf_measureReal_eq_sum (p : PMF (Finset ι)) (E : Set (Finset ι)) :
    p.toMeasure.real E = ∑ S, (p S).toReal * eventWeight E S := by
  rw [← integral_eventWeight_eq_measureReal, PMF.integral_eq_sum]
  simp only [smul_eq_mul]

lemma measureReal_filter_inter (p : PMF (Finset ι)) (E R : Set (Finset ι))
    (h : ∃ S, S ∈ E ∧ S ∈ p.support) :
    p.toMeasure.real (E ∩ R) = p.toMeasure.real E * (p.filter E h).toMeasure.real R := by
  have hid := integral_filter_mul_eventWeight p E h (eventWeight R)
  rw [integral_eventWeight_eq_measureReal, integral_eventWeight_eq_measureReal] at hid
  rw [hid]
  rw [← integral_eventWeight_eq_measureReal]
  apply integral_congr_ae
  filter_upwards with S
  by_cases hE : S ∈ E <;> by_cases hR : S ∈ R <;>
    simp [eventWeight, hE, hR]

lemma measureReal_rank_eq (p : PMF (Finset ι)) (k : ℕ) :
    p.toMeasure.real {S | S.card = k} = (totalCountPMF p k).toReal := by
  have h := (measurePreserving_totalCount p).measureReal_preimage
    (measurableSet_singleton k).nullMeasurableSet
  have hpre : (fun S : Finset ι => S.card) ⁻¹' {k} = {S | S.card = k} := by
    ext S
    simp
  rw [hpre] at h
  rw [h]
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

/-- One-sided residual bound on a conditioned rank stratum. -/
theorem measureReal_residual_cardCondition_le {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hdata : HomogeneousCoverData p f) (hf : Measurable[mι] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B) (k : ℕ) (hk : HasRankMass p k)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (cardConditionPMF p k hk).toMeasure.real
      {S | ε ≤ f S - rankConditionalMean p f k} ≤ Real.exp (-ε ^ 2 / (8 * k)) := by
  rcases hdata k hk with ⟨ℱ, hcover, hinitial, hterminal⟩
  by_cases hε0 : ε = 0
  · subst ε
    exact measureReal_condExp_terminal_sub_initial_le_exp_of_cover_two
      hf hB hcover k (rankConditionalMean p f k) hinitial hterminal (le_refl 0)
  by_cases hk0 : k = 0
  · subst k
    have hset : {S | ε ≤ f S - rankConditionalMean p f 0} =ᵐ[
        (cardConditionPMF p 0 hk).toMeasure] (∅ : Set (Finset ι)) := by
      filter_upwards [hinitial, hterminal] with S h0 hn
      apply propext
      change (ε ≤ f S - rankConditionalMean p f 0 ↔ False)
      rw [← hn, h0]
      simp
      exact lt_of_le_of_ne hε (Ne.symm hε0)
    calc
      (cardConditionPMF p 0 hk).toMeasure.real
          {S | ε ≤ f S - rankConditionalMean p f 0} =
          (cardConditionPMF p 0 hk).toMeasure.real ∅ := measureReal_congr hset
      _ = 0 := by simp
      _ ≤ Real.exp (-ε ^ 2 / (8 * (0 : ℕ))) := (Real.exp_pos _).le
  · exact measureReal_condExp_terminal_sub_initial_le_exp_of_cover_two
      hf hB hcover k (rankConditionalMean p f k) hinitial hterminal hε

/-- Weighted residual probability on a positive rank fiber. -/
lemma measureReal_rank_residual_eq (p : PMF (Finset ι)) (f : Finset ι → ℝ)
    (k : ℕ) (hk : HasRankMass p k) (ε : ℝ) :
    p.toMeasure.real {S | S.card = k ∧ ε ≤ f S - rankConditionalMean p f k} =
      (totalCountPMF p k).toReal * (cardConditionPMF p k hk).toMeasure.real
        {S | ε ≤ f S - rankConditionalMean p f k} := by
  have h := measureReal_filter_inter p {S | S.card = k}
    {S | ε ≤ f S - rankConditionalMean p f k} hk
  rw [measureReal_rank_eq] at h
  unfold cardConditionPMF
  rw [← h]
  apply congrArg (fun E : Set (Finset ι) => p.toMeasure.real E)
  ext S
  simp


/-- On rank zero, positive residual thresholds have conditional probability
zero. -/
lemma measureReal_residual_cardCondition_zero_eq_zero {p : PMF (Finset ι)}
    {f : Finset ι → ℝ} (hdata : HomogeneousCoverData p f)
    (hk : HasRankMass p 0) {ε : ℝ} (hε : 0 < ε) :
    (cardConditionPMF p 0 hk).toMeasure.real
      {S | ε ≤ f S - rankConditionalMean p f 0} = 0 := by
  rcases hdata 0 hk with ⟨ℱ, hcover, hinitial, hterminal⟩
  have hset : {S | ε ≤ f S - rankConditionalMean p f 0} =ᵐ[
      (cardConditionPMF p 0 hk).toMeasure] (∅ : Set (Finset ι)) := by
    filter_upwards [hinitial, hterminal] with S h0 hn
    apply propext
    change (ε ≤ f S - rankConditionalMean p f 0 ↔ False)
    rw [← hn, h0]
    simp
    exact hε
  rw [measureReal_congr hset]
  simp

/-- The residual set used in the three-event decomposition. -/
def residualSet (p : PMF (Finset ι)) (f : Finset ι → ℝ) (μ a : ℝ) :
    Set (Finset ι) :=
  {S | a / 2 ≤ f S - extendedRankConditionalMean p f S.card ∧
    (S.card : ℝ) ≤ μ + a / 2}

/-- Finite rank label of a configuration. -/
def configRank (S : Finset ι) : Fin (Fintype.card ι + 1) :=
  ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩

lemma configRank_eq_iff (S : Finset ι) (j : Fin (Fintype.card ι + 1)) :
    configRank S = j ↔ S.card = j.1 := by
  exact Fin.ext_iff

lemma sum_count_mass (p : PMF (Finset ι)) :
    (∑ j : Fin (Fintype.card ι + 1), (totalCountPMF p j.1).toReal) = 1 := by
  classical
  have hfiber := Finset.sum_fiberwise Finset.univ configRank
    (fun S : Finset ι => (p S).toReal)
  calc
    (∑ j : Fin (Fintype.card ι + 1), (totalCountPMF p j.1).toReal) =
        ∑ j : Fin (Fintype.card ι + 1), p.toMeasure.real {S | S.card = j.1} := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (measureReal_rank_eq p j.1).symm
    _ = ∑ j : Fin (Fintype.card ι + 1),
        ∑ S, (p S).toReal * eventWeight {T | T.card = j.1} S := by
      apply Finset.sum_congr rfl
      intro j hj
      exact pmf_measureReal_eq_sum p {S | S.card = j.1}
    _ = ∑ j : Fin (Fintype.card ι + 1),
        ∑ S ∈ Finset.univ with configRank S = j, (p S).toReal := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hcard : S.card = j.1
      · have hr : configRank S = j := (configRank_eq_iff S j).mpr hcard
        simp [eventWeight, hcard, hr]
      · have hr : configRank S ≠ j := by
          intro heq
          exact hcard ((configRank_eq_iff S j).mp heq)
        simp [eventWeight, hcard, hr]
    _ = ∑ S, (p S).toReal := hfiber
    _ = 1 := sum_configurationWeight p

lemma residual_exponent_le {μ a k : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (hk : 0 < k) (hkcut : k ≤ μ + a / 2) :
    Real.exp (-(a / 2) ^ 2 / (8 * k)) ≤ Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  apply neg_le_neg
  have hk8 : 0 < 8 * k := by positivity
  have hd : 0 < 16 * (a + 2 * μ) := by positivity
  apply (div_le_div_iff₀ hd hk8).mpr
  nlinarith [sq_nonneg a]

/-- One rank-fiber of the residual event has the required Gauss--Poisson
bound. -/
lemma residual_fiber_le {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hdata : HomogeneousCoverData p f) (hf : Measurable[mι] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B) {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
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
        have hbound := measureReal_residual_cardCondition_le hdata hf hB j.1 hk
          (show 0 ≤ (0 : ℝ) / 2 by norm_num)
        have hmul := mul_le_mul_of_nonneg_left
          (a := (totalCountPMF p j.1).toReal) hbound (ENNReal.toReal_nonneg)
        norm_num at hmul ⊢
        exact hmul
      · by_cases hj0 : j.1 = 0
        · have hj : j = (0 : Fin (Fintype.card ι + 1)) := Fin.ext hj0
          subst j
          simp only [Fin.val_zero] at hk ⊢
          rw [measureReal_residual_cardCondition_zero_eq_zero hdata hk
            (show 0 < a / 2 by linarith [lt_of_le_of_ne ha (Ne.symm ha0)])]
          simp only [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
        · have hbound := measureReal_residual_cardCondition_le hdata hf hB j.1 hk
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
theorem measureReal_residualSet_le {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hdata : HomogeneousCoverData p f) (hf : Measurable[mι] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B) {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) :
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
      exact residual_fiber_le hdata hf hB hμ ha j
    _ = (∑ j : Fin (Fintype.card ι + 1), (totalCountPMF p j.1).toReal) *
        Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by rw [Finset.sum_mul]
    _ = Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by rw [sum_count_mass, one_mul]


/-- The Bernstein exponent evaluated at half the target deviation. -/
lemma half_deviation_exponent {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) :
    -(a / 2) ^ 2 / (8 * (μ + a / 2)) = -a ^ 2 / (16 * (a + 2 * μ)) := by
  have h1 : μ + a / 2 ≠ 0 := by positivity
  have h2 : a + 2 * μ ≠ 0 := by positivity
  field_simp
  ring

/-- **Conditional Gauss--Poisson assembly.**  Strong Rayleigh is used for the
count law and support; adjacent-rank covering and homogeneous one-step covers
remain explicit hypotheses, exactly where the unproved SR-to-covering input is
still needed. -/
theorem measureReal_largeDeviation_le_three_mul_exp_of_coverData
    {p : PMF (Finset ι)} {f : Finset ι → ℝ}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (hdata : HomogeneousCoverData p f)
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
    exact measureReal_residualSet_le hdata hf hB hμ ha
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


/-- Canonical finite symmetric-contraction instance.  Stability is discharged
by Phase 6; the two covering inputs remain visible. -/
theorem measureReal_largeDeviation_contraction_le_three_mul_exp_of_coverData
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    {f : Finset ι → ℝ}
    (hcover : AdjacentRankCover (contractionPMF K hK hK1))
    (hdata : HomogeneousCoverData (contractionPMF K hK hK1) f)
    (hf : Measurable[mι] f) {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean (contractionPMF K hK hK1)) {a : ℝ} (ha : 0 ≤ a) :
    (contractionPMF K hK hK1).toMeasure.real {S | a ≤ f S -
      (∫ T, f T ∂(contractionPMF K hK hK1).toMeasure)} ≤
      3 * Real.exp (-a ^ 2 /
        (16 * (a + 2 * totalCountMean (contractionPMF K hK hK1)))) := by
  exact measureReal_largeDeviation_le_three_mul_exp_of_coverData
    (strongRayleighRealPolynomial_contractionPMF K hK hK1)
    hcover hdata hf hB hfLip hμ ha

end LargestTypicalDegrees.Concentration.Phase7
