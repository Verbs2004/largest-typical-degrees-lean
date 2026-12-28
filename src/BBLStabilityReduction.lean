/-
Support bounds and nondegeneracy for the BBL rank-window construction.
-/
import BBLRankTransform

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration.Phase6

variable {α : Type*}

/-- The real point `y=0`, `z=1` used to rule out zero intermediate polynomials. -/
noncomputable def optionZeroOne (α : Type*) : Option α → ℝ :=
  fun i => Option.elim i 0 (fun _ => 1)

@[simp] lemma optionZeroOne_none : optionZeroOne α none = 0 := rfl
@[simp] lemma optionZeroOne_some (i : α) : optionZeroOne α (some i) = 1 := rfl

lemma eval_monomial_optionZeroOne (s : Option α →₀ ℕ) (a : ℝ) :
    MvPolynomial.eval (optionZeroOne α) (monomial s a) =
      if s none = 0 then a else 0 := by
  classical
  rw [eval_monomial]
  by_cases hn : s none = 0
  · rw [if_pos hn]
    have hprod : s.prod (fun n e => optionZeroOne α n ^ e) = 1 := by
      unfold Finsupp.prod
      apply Finset.prod_eq_one
      intro i hi
      cases i with
      | none =>
          have hnot : (none : Option α) ∉ s.support := by
            simpa [Finsupp.notMem_support_iff] using hn
          exact (hnot hi).elim
      | some j => simp
    rw [hprod, mul_one]
  · rw [if_neg hn]
    have hi : (none : Option α) ∈ s.support := Finsupp.mem_support_iff.mpr hn
    unfold Finsupp.prod
    rw [Finset.prod_eq_zero hi]
    · simp
    · simp [hn]

/-- The total coefficient of the homogeneous rank-`r` part. -/
noncomputable def homogeneousMass (r : ℕ) (f : MvPolynomial α ℝ) : ℝ :=
  ∑ m ∈ f.support, if m.degree = r then coeff m f else 0

lemma homogeneousMass_nonneg {f : MvPolynomial α ℝ}
    (hf : ∀ m, 0 ≤ coeff m f) (r : ℕ) : 0 ≤ homogeneousMass r f := by
  unfold homogeneousMass
  apply Finset.sum_nonneg
  intro m hm
  by_cases h : m.degree = r <;> simp [h, hf]

lemma homogeneousMass_pos {f : MvPolynomial α ℝ}
    (hf : ∀ m, 0 ≤ coeff m f) {r : ℕ}
    (hr : ∃ m ∈ f.support, m.degree = r) : 0 < homogeneousMass r f := by
  unfold homogeneousMass
  apply Finset.sum_pos'
  · intro m hm
    by_cases h : m.degree = r <;> simp [h, hf]
  · obtain ⟨m, hm, hmr⟩ := hr
    have hpos : 0 < coeff m f :=
      lt_of_le_of_ne (hf m) (Ne.symm (mem_support_iff.mp hm))
    exact ⟨m, hm, by simp [hmr, hpos]⟩

lemma exists_exponent_of_mem_support_pderiv {i : Option α}
    {f : MvPolynomial (Option α) ℝ} {ν : Option α →₀ ℕ}
    (hν : ν ∈ (pderiv i f).support) :
    ∃ m ∈ f.support, ν = m - Finsupp.single i 1 := by
  classical
  have hrep : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (coeff m f * (m i : ℝ)) := by
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, pderiv_monomial]
  rw [hrep] at hν
  have hsub := MvPolynomial.support_sum hν
  simp only [Finset.mem_biUnion] at hsub
  obtain ⟨m, hm, hνm⟩ := hsub
  by_cases ha : coeff m f * (m i : ℝ) = 0
  · simp [ha] at hνm
  · exact ⟨m, hm, by simpa [support_monomial, ha] using hνm⟩

lemma exists_exponent_of_mem_support_optionPDerivIter {r : ℕ}
    {f : MvPolynomial (Option α) ℝ} {ν : Option α →₀ ℕ}
    (hν : ν ∈ (optionPDerivIter r f).support) :
    ∃ m ∈ f.support, ν = m - Finsupp.single none r := by
  induction r generalizing f ν with
  | zero => exact ⟨ν, hν, by simp⟩
  | succ r ih =>
      rw [optionPDerivIter_succ] at hν
      obtain ⟨s, hs, hνs⟩ := exists_exponent_of_mem_support_pderiv hν
      obtain ⟨m, hm, hsm⟩ := ih hs
      refine ⟨m, hm, ?_⟩
      rw [hνs, hsm]
      ext j
      by_cases hj : j = none
      · subst j
        simp [Nat.sub_sub]
      · simp [hj]

lemma exists_exponent_of_mem_support_optionHomogenization {d : ℕ}
    {f : MvPolynomial α ℝ} {ν : Option α →₀ ℕ}
    (hν : ν ∈ (optionHomogenization d f).support) :
    ∃ m ∈ f.support, ν = m.mapDomain Option.some +
      Finsupp.single none (d - m.degree) := by
  classical
  unfold optionHomogenization at hν
  have hsub := MvPolynomial.support_sum hν
  simp only [Finset.mem_biUnion] at hsub
  obtain ⟨m, hm, hνm⟩ := hsub
  by_cases ha : coeff m f = 0
  · simp [ha] at hνm
  · exact ⟨m, hm, by simpa [support_monomial, ha] using hνm⟩

lemma exists_exponent_of_mem_support_reverseAt {β : Type*} {D : β →₀ ℕ}
    {f : MvPolynomial β ℝ} {ν : β →₀ ℕ} (hν : ν ∈ (reverseAt D f).support) :
    ∃ m ∈ f.support, ν = D - m := by
  classical
  unfold reverseAt at hν
  have hsub := MvPolynomial.support_sum hν
  simp only [Finset.mem_biUnion] at hsub
  obtain ⟨m, hm, hνm⟩ := hsub
  by_cases ha : coeff m f = 0
  · simp [ha] at hνm
  · exact ⟨m, hm, by simpa [support_monomial, ha] using hνm⟩

lemma bblF2_support_le [Finite α] {d q : ℕ} {f : MvPolynomial α ℝ}
    (hf : ∀ m ∈ f.support, m.degree ≤ d) (hq : q ≤ d) :
    ∀ ν ∈ (bblF2 d q f).support, ν ≤ optionFullDegree d q := by
  intro ν hν
  simp only [bblF2] at hν
  obtain ⟨s, hs, hνs⟩ := exists_exponent_of_mem_support_optionPDerivIter hν
  obtain ⟨m, hm, hsm⟩ := exists_exponent_of_mem_support_optionHomogenization hs
  have hmdeg := hf m hm
  intro j
  cases j with
  | none =>
      rw [hνs, hsm]
      simp only [Finsupp.tsub_apply, optionFullDegree_none, Finsupp.add_apply,
        Finsupp.single_eq_same, mapDomain_some_none, zero_add]
      omega
  | some i =>
      rw [hνs, hsm]
      simp only [Finsupp.tsub_apply, optionFullDegree_some, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by simp : some i ≠ (none : Option α)),
        mapDomain_some_some, tsub_zero]
      exact (Finsupp.le_degree i m).trans hmdeg

lemma bblF4_support_le [Finite α] {d p q : ℕ} {f : MvPolynomial α ℝ} :
    ∀ ν ∈ (bblF4 d p q f).support, ν ≤ optionFullDegree d (q - p) := by
  intro ν hν
  simp only [bblF4, bblF3, bblF2] at hν
  obtain ⟨s, hs, hνs⟩ := exists_exponent_of_mem_support_optionPDerivIter hν
  obtain ⟨t, ht, hst⟩ := exists_exponent_of_mem_support_reverseAt hs
  obtain ⟨u, hu, htu⟩ := exists_exponent_of_mem_support_optionPDerivIter ht
  obtain ⟨m, hm, hum⟩ := exists_exponent_of_mem_support_optionHomogenization hu
  intro j
  cases j with
  | none =>
      rw [hνs, hst, htu, hum]
      simp only [Finsupp.tsub_apply, optionFullDegree_none, Finsupp.add_apply,
        Finsupp.single_eq_same, mapDomain_some_none, zero_add]
      omega
  | some i =>
      rw [hνs, hst, htu, hum]
      simp only [Finsupp.tsub_apply, optionFullDegree_some, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by simp : some i ≠ (none : Option α)),
        mapDomain_some_some, tsub_zero]
      omega

lemma eval_bblF2_zeroOne [Finite α] {d q : ℕ} (hq : q ≤ d)
    {f : MvPolynomial α ℝ} (hf : ∀ m ∈ f.support, m.degree ≤ d) :
    MvPolynomial.eval (optionZeroOne α) (bblF2 d q f) =
      ((d - q).factorial : ℝ) * homogeneousMass q f := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [bblF2_sum, eval_sum, homogeneousMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [bblF2_monomial hq (hf m hm)]
  by_cases hr : m.degree ≤ q
  · rw [if_pos hr]
    have hnone : ((m.mapDomain Option.some +
        Finsupp.single none (q - m.degree)) : Option α →₀ ℕ) none =
          q - m.degree := by simp
    rw [eval_monomial_optionZeroOne, hnone]
    by_cases heq : m.degree = q
    · subst q
      simp [Nat.descFactorial_self, mul_comm]
    · have hsub : q - m.degree ≠ 0 := by omega
      simp [hsub, heq]
  · have heq : m.degree ≠ q := by omega
    simp [hr, heq]

lemma eval_bblF4_zeroOne [Finite α] {d p q : ℕ} (hpq : p ≤ q) (hq : q ≤ d)
    {f : MvPolynomial α ℝ} (hf : ∀ m ∈ f.support, m.degree ≤ d) :
    MvPolynomial.eval (optionZeroOne α) (bblF4 d p q f) =
      (((d - p).descFactorial (d - q) : ℝ) * (p.factorial : ℝ)) *
        homogeneousMass p f := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [bblF4_sum, eval_sum, homogeneousMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [bblF4_monomial hq (hf m hm)]
  by_cases h : p ≤ m.degree ∧ m.degree ≤ q
  · rw [if_pos h]
    have hnone : ((optionFullDegree (α := α) d q -
        (m.mapDomain Option.some + Finsupp.single none (q - m.degree)) -
          Finsupp.single none p) : Option α →₀ ℕ) none = m.degree - p := by
      simp only [Finsupp.tsub_apply, optionFullDegree_none, Finsupp.add_apply,
        Finsupp.single_eq_same, mapDomain_some_none, zero_add]
      omega
    rw [eval_monomial_optionZeroOne, hnone]
    by_cases heq : m.degree = p
    · subst p
      simp [Nat.descFactorial_self]
      ring
    · have hsub : m.degree - p ≠ 0 := by omega
      simp [hsub, heq]
  · have heq : m.degree ≠ p := by
      intro heq
      apply h
      omega
    simp [h, heq]

/-- The remaining standard derivative-closure principle, stated for the strict
integrated predicate.  The nonzero side condition excludes the zero polynomial,
which the integrated predicate deliberately does not call stable. -/
def StableOptionPDerivIter (α : Type*) : Prop :=
  ∀ (r : ℕ) (g : MvPolynomial (Option α) ℝ),
    StrongRayleighRealPolynomial g → optionPDerivIter r g ≠ 0 →
      StrongRayleighRealPolynomial (optionPDerivIter r g)

lemma bblF5_stable_of_positive_masses [Finite α] {d p q : ℕ}
    {f : MvPolynomial α ℝ} (hpq : p ≤ q) (hq : q ≤ d)
    (hf : ∀ m ∈ f.support, m.degree ≤ d)
    (h1 : StrongRayleighRealPolynomial (optionHomogenization d f))
    (hder : StableOptionPDerivIter α)
    (hp : 0 < homogeneousMass p f) (hqm : 0 < homogeneousMass q f) :
    StrongRayleighRealPolynomial (bblF5 d p q f) := by
  have hfac (n : ℕ) : 0 < (n.factorial : ℝ) := by
    exact_mod_cast n.factorial_pos
  have h2ne : bblF2 d q f ≠ 0 := by
    have hval : MvPolynomial.eval (optionZeroOne α) (bblF2 d q f) ≠ 0 := by
      rw [eval_bblF2_zeroOne hq hf]
      exact ne_of_gt (mul_pos (hfac _) hqm)
    intro hzero
    apply hval
    rw [hzero]
    simp
  have h2 : StrongRayleighRealPolynomial (bblF2 d q f) :=
    hder (d - q) (optionHomogenization d f) h1 h2ne
  have h3 : StrongRayleighRealPolynomial (bblF3 d q f) := by
    exact strongRayleighRealPolynomial_reverseAt h2 (bblF2_support_le hf hq)
  have hdesc : 0 < ((d - p).descFactorial (d - q) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show d - q ≤ d - p by omega))
  have h4ne : bblF4 d p q f ≠ 0 := by
    have hval : MvPolynomial.eval (optionZeroOne α) (bblF4 d p q f) ≠ 0 := by
      rw [eval_bblF4_zeroOne hpq hq hf]
      exact ne_of_gt (mul_pos (mul_pos hdesc (hfac _)) hp)
    intro hzero
    apply hval
    rw [hzero]
    simp
  have h4 : StrongRayleighRealPolynomial (bblF4 d p q f) :=
    hder p (bblF3 d q f) h3 h4ne
  exact strongRayleighRealPolynomial_reverseAt h4 bblF4_support_le

end LargestTypicalDegrees.Concentration.Phase20
