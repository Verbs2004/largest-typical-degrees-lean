/-
The exact monomial calculation in BBL Lemma 4.16.
-/
import BBLPolynomialOps

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration.Phase6

variable {α : Type*}

/-- The nonzero constant which BBL's construction puts in front of the
binomial-weighted rank window (`l = q-p` in the application). -/
noncomputable def bblFactorialConstant (d l : ℕ) : ℝ :=
  (d.factorial : ℝ) / (l.factorial : ℝ)

lemma bblFactorialConstant_ne_zero (d l : ℕ) :
    bblFactorialConstant d l ≠ 0 := by
  unfold bblFactorialConstant
  exact div_ne_zero (by exact_mod_cast d.factorial_ne_zero)
    (by exact_mod_cast l.factorial_ne_zero)

lemma bblF2_monomial [Finite α] {d q : ℕ} (hq : q ≤ d)
    {m : α →₀ ℕ} (hm : m.degree ≤ d) (a : ℝ) :
    bblF2 d q (monomial m a) =
      if m.degree ≤ q then
        monomial (m.mapDomain Option.some + Finsupp.single none (q - m.degree))
          (a * (d - m.degree).descFactorial (d - q)) else 0 := by
  classical
  rw [bblF2, optionHomogenization_monomial]
  change optionPDerivIter (d - q)
      (monomial (m.mapDomain Option.some + Finsupp.single none (d - m.degree)) a) = _
  rw [optionPDerivIter_monomial_none]
  have hnone : ((m.mapDomain (Option.some : α → Option α) +
      Finsupp.single (none : Option α) (d - m.degree)) : Option α →₀ ℕ) none =
        d - m.degree := by
    simp
  rw [hnone]
  by_cases hr : m.degree ≤ q
  · have he : m.mapDomain Option.some + Finsupp.single none (d - m.degree) -
        Finsupp.single none (d - q) =
        m.mapDomain Option.some + Finsupp.single none (q - m.degree) := by
      ext i
      cases i with
      | none =>
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            mapDomain_some_none, zero_add]
          omega
      | some j => simp
    rw [if_pos hr, he]
  · have hlt : d - m.degree < d - q := by omega
    have hzero : (d - m.degree).descFactorial (d - q) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    simp [hr, hzero]

lemma bblF3_monomial [Finite α] {d q : ℕ} (hq : q ≤ d)
    {m : α →₀ ℕ} (hm : m.degree ≤ d) (a : ℝ) :
    bblF3 d q (monomial m a) =
      if m.degree ≤ q then
        monomial (optionFullDegree d q -
          (m.mapDomain Option.some + Finsupp.single none (q - m.degree)))
          (a * (d - m.degree).descFactorial (d - q)) else 0 := by
  rw [bblF3, bblF2_monomial hq hm]
  by_cases hr : m.degree ≤ q
  · rw [if_pos hr, reverseAt_monomial]
    simp only [if_pos hr]
  · simp [hr]

lemma bblF4_monomial [Finite α] {d p q : ℕ} (hq : q ≤ d)
    {m : α →₀ ℕ} (hm : m.degree ≤ d) (a : ℝ) :
    bblF4 d p q (monomial m a) =
      if p ≤ m.degree ∧ m.degree ≤ q then
        monomial (optionFullDegree d q -
          (m.mapDomain Option.some + Finsupp.single none (q - m.degree)) -
            Finsupp.single none p)
          (a * (d - m.degree).descFactorial (d - q) *
            m.degree.descFactorial p) else 0 := by
  classical
  rw [bblF4, bblF3_monomial hq hm]
  by_cases hr : m.degree ≤ q
  · rw [if_pos hr]
    change optionPDerivIter p (monomial (optionFullDegree d q -
      (m.mapDomain Option.some + Finsupp.single none (q - m.degree)))
        (a * (d - m.degree).descFactorial (d - q))) = _
    rw [optionPDerivIter_monomial_none]
    have hnone : ((optionFullDegree (α := α) d q -
        (m.mapDomain Option.some + Finsupp.single none (q - m.degree))) : Option α →₀ ℕ)
          none = m.degree := by
      simp only [Finsupp.tsub_apply, optionFullDegree_none, Finsupp.add_apply,
        Finsupp.single_eq_same, mapDomain_some_none, zero_add]
      omega
    rw [hnone]
    by_cases hp : p ≤ m.degree
    · rw [if_pos ⟨hp, hr⟩]
    · have hzero : m.degree.descFactorial p = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hp)
      simp [hp, hr, hzero]
  · simp [hr]

lemma bbl_descFactorial_mul_eq {d p q r : ℕ} (hp : p ≤ r) (hr : r ≤ q)
    (hq : q ≤ d) :
    ((d - r).descFactorial (d - q) : ℝ) * (r.descFactorial p : ℝ) =
      bblFactorialConstant d (q - p) * (Nat.choose (q - p) (r - p) : ℝ) *
        (Nat.choose d r : ℝ)⁻¹ := by
  have hrd : r ≤ d := hr.trans hq
  have hA1nat := Nat.factorial_mul_descFactorial
    (n := d - r) (k := d - q) (by omega)
  have hsub1 : d - r - (d - q) = q - r := by omega
  rw [hsub1] at hA1nat
  have hA1 : ((d - r).descFactorial (d - q) : ℝ) =
      ((d - r).factorial : ℝ) / ((q - r).factorial : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast (q - r).factorial_ne_zero)]
    exact_mod_cast (by simpa [Nat.mul_comm] using hA1nat)
  have hA2nat := Nat.factorial_mul_descFactorial (n := r) (k := p) hp
  have hA2 : (r.descFactorial p : ℝ) =
      (r.factorial : ℝ) / ((r - p).factorial : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast (r - p).factorial_ne_zero)]
    exact_mod_cast (by simpa [Nat.mul_comm] using hA2nat)
  have hfac (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast n.factorial_ne_zero
  rw [hA1, hA2, bblFactorialConstant, Nat.cast_choose ℝ hrd,
    Nat.cast_choose ℝ (show r - p ≤ q - p by omega)]
  have hsub2 : q - p - (r - p) = q - r := by omega
  rw [hsub2]
  field_simp [hfac]

lemma bblF5_monomial [Finite α] {d p q : ℕ} (hq : q ≤ d)
    {m : α →₀ ℕ} (hm : m.degree ≤ d) (a : ℝ) :
    bblF5 d p q (monomial m a) =
      if p ≤ m.degree ∧ m.degree ≤ q then
        monomial (m.mapDomain Option.some + Finsupp.single none (q - m.degree))
          (a * (bblFactorialConstant d (q - p) *
            (Nat.choose (q - p) (m.degree - p) : ℝ) *
              (Nat.choose d m.degree : ℝ)⁻¹)) else 0 := by
  classical
  rw [bblF5, bblF4_monomial hq hm]
  by_cases h : p ≤ m.degree ∧ m.degree ≤ q
  · rw [if_pos h, reverseAt_monomial, if_pos h]
    have he : optionFullDegree (α := α) d (q - p) -
        (optionFullDegree d q -
          (m.mapDomain Option.some + Finsupp.single none (q - m.degree)) -
            Finsupp.single none p) =
        m.mapDomain Option.some + Finsupp.single none (q - m.degree) := by
      ext i
      cases i with
      | none =>
          simp only [Finsupp.tsub_apply, optionFullDegree_none, Finsupp.add_apply,
            Finsupp.single_eq_same, mapDomain_some_none, zero_add]
          omega
      | some j =>
          have hmj : m j ≤ m.degree := Finsupp.le_degree j m
          simp only [Finsupp.tsub_apply, optionFullDegree_some, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (by simp : some j ≠ (none : Option α)),
            mapDomain_some_some]
          omega
    rw [he]
    have hc : a * (d - m.degree).descFactorial (d - q) * m.degree.descFactorial p =
        a * (bblFactorialConstant d (q - p) *
          (Nat.choose (q - p) (m.degree - p) : ℝ) *
            (Nat.choose d m.degree : ℝ)⁻¹) := by
      calc
        a * (d - m.degree).descFactorial (d - q) * m.degree.descFactorial p =
            a * (((d - m.degree).descFactorial (d - q) : ℝ) *
              (m.degree.descFactorial p : ℝ)) := by ring
        _ = _ := by rw [bbl_descFactorial_mul_eq h.1 h.2 hq]
    rw [hc]
  · simp [h]

end LargestTypicalDegrees.Concentration.Phase20
