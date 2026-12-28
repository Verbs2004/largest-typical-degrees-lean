/-
The polynomial operations in Borcea--Brändén--Liggett, Lemma 4.16.
This module is algebraic: stability is proved in the successor modules.
-/
import AdjacentRankBBL

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration.Phase6

variable {α : Type*}

/-- Homogenize to total degree `d`, using `none` as the new variable. -/
noncomputable def optionHomogenization (d : ℕ) (f : MvPolynomial α ℝ) :
    MvPolynomial (Option α) ℝ :=
  ∑ m ∈ f.support, monomial
    (m.mapDomain Option.some + Finsupp.single none (d - m.degree)) (coeff m f)

/-- The `r`-th formal partial derivative in the auxiliary variable. -/
noncomputable def optionPDerivIter (r : ℕ) (f : MvPolynomial (Option α) ℝ) :
    MvPolynomial (Option α) ℝ :=
  (fun g => pderiv none g)^[r] f

/-- The reversal bound used by BBL: `d` in every old variable and `e` in `y`. -/
noncomputable def optionFullDegree [Finite α] (d e : ℕ) : Option α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => Option.elim i e (fun _ => d))

@[simp] lemma optionFullDegree_none [Finite α] (d e : ℕ) :
    optionFullDegree (α := α) d e none = e := rfl

@[simp] lemma optionFullDegree_some [Finite α] (d e : ℕ) (i : α) :
    optionFullDegree (α := α) d e (some i) = d := rfl

@[simp] lemma mapDomain_some_none (m : α →₀ ℕ) :
    m.mapDomain (Option.some : α → Option α) none = 0 := by
  classical
  rw [← Finsupp.notMem_support_iff]
  intro h
  have h' := Finsupp.mapDomain_support (f := (Option.some : α → Option α)) (s := m) h
  simp at h'

@[simp] lemma mapDomain_some_some (m : α →₀ ℕ) (i : α) :
    m.mapDomain (Option.some : α → Option α) (some i) = m i := by
  exact Finsupp.mapDomain_apply (Option.some_injective α) m i

/-- BBL's polynomial `f₂`. -/
noncomputable def bblF2 (d q : ℕ) (f : MvPolynomial α ℝ) :=
  optionPDerivIter (d - q) (optionHomogenization d f)

/-- BBL's polynomial `f₃`. -/
noncomputable def bblF3 [Finite α] (d q : ℕ) (f : MvPolynomial α ℝ) :=
  reverseAt (optionFullDegree d q) (bblF2 d q f)

/-- BBL's polynomial `f₄`. -/
noncomputable def bblF4 [Finite α] (d p q : ℕ) (f : MvPolynomial α ℝ) :=
  optionPDerivIter p (bblF3 d q f)

/-- BBL's polynomial `f₅`. -/
noncomputable def bblF5 [Finite α] (d p q : ℕ) (f : MvPolynomial α ℝ) :=
  reverseAt (optionFullDegree d (q - p)) (bblF4 d p q f)

lemma optionPDerivIter_zero (f : MvPolynomial (Option α) ℝ) :
    optionPDerivIter 0 f = f := rfl

lemma optionPDerivIter_succ (r : ℕ) (f : MvPolynomial (Option α) ℝ) :
    optionPDerivIter (r + 1) f = pderiv none (optionPDerivIter r f) := by
  exact Function.iterate_succ_apply' (fun g => pderiv none g) r f

lemma optionPDerivIter_add (r : ℕ) (f g : MvPolynomial (Option α) ℝ) :
    optionPDerivIter r (f + g) = optionPDerivIter r f + optionPDerivIter r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
      rw [optionPDerivIter_succ, optionPDerivIter_succ, optionPDerivIter_succ,
        ih, map_add]

lemma optionPDerivIter_sum {β : Type*} (s : Finset β) (r : ℕ)
    (f : β → MvPolynomial (Option α) ℝ) :
    optionPDerivIter r (∑ b ∈ s, f b) = ∑ b ∈ s, optionPDerivIter r (f b) := by
  induction r generalizing s f with
  | zero => rfl
  | succ r ih =>
      rw [optionPDerivIter_succ, ih, map_sum]
      simp only [optionPDerivIter_succ]

lemma optionHomogenization_add (d : ℕ) (f g : MvPolynomial α ℝ) :
    optionHomogenization d (f + g) =
      optionHomogenization d f + optionHomogenization d g := by
  classical
  apply Finsupp.sum_add_index
  · intro m hm
    exact monomial_zero
  · intro m hm a b
    exact map_add _ _ _

lemma bblF2_add (d q : ℕ) (f g : MvPolynomial α ℝ) :
    bblF2 d q (f + g) = bblF2 d q f + bblF2 d q g := by
  simp only [bblF2, optionHomogenization_add, optionPDerivIter_add]

lemma reverseAt_add {β : Type*} (D : β →₀ ℕ) (f g : MvPolynomial β ℝ) :
    reverseAt D (f + g) = reverseAt D f + reverseAt D g := by
  classical
  apply Finsupp.sum_add_index
  · intro m hm
    exact monomial_zero
  · intro m hm a b
    exact map_add _ _ _

lemma bblF3_add [Finite α] (d q : ℕ) (f g : MvPolynomial α ℝ) :
    bblF3 d q (f + g) = bblF3 d q f + bblF3 d q g := by
  simp only [bblF3, bblF2_add, reverseAt_add]

lemma bblF4_add [Finite α] (d p q : ℕ) (f g : MvPolynomial α ℝ) :
    bblF4 d p q (f + g) = bblF4 d p q f + bblF4 d p q g := by
  simp only [bblF4, bblF3_add, optionPDerivIter_add]

lemma bblF5_add [Finite α] (d p q : ℕ) (f g : MvPolynomial α ℝ) :
    bblF5 d p q (f + g) = bblF5 d p q f + bblF5 d p q g := by
  simp only [bblF5, bblF4_add, reverseAt_add]

@[simp] lemma optionPDerivIter_monomial (i : Option α) (r : ℕ)
    (m : Option α →₀ ℕ) (a : ℝ) :
    (fun g => pderiv i g)^[r] (monomial m a) =
      monomial (m - Finsupp.single i r) (a * (m i).descFactorial r) := by
  induction r generalizing m a with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, pderiv_monomial]
      have he : (m - Finsupp.single i r) - Finsupp.single i 1 =
          m - Finsupp.single i (r + 1) := by
        ext j
        by_cases h : j = i
        · subst j
          simp [Nat.sub_sub]
        · simp [h]
      have hc : a * (m i).descFactorial r * ((m - Finsupp.single i r) i) =
          a * (m i).descFactorial (r + 1) := by
        by_cases h : r ≤ m i
        · have hsub : (m - Finsupp.single i r) i = m i - r := by simp
          rw [hsub, Nat.descFactorial_succ]
          push_cast
          ring
        · have hzero : (m i).descFactorial r = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)
          simp [hzero]
      rw [he, hc]

lemma optionPDerivIter_monomial_none (r : ℕ) (m : Option α →₀ ℕ) (a : ℝ) :
    optionPDerivIter r (monomial m a) =
      monomial (m - Finsupp.single none r) (a * (m none).descFactorial r) :=
  optionPDerivIter_monomial none r m a

lemma reverseAt_monomial {β : Type*} (D m : β →₀ ℕ) (a : ℝ) :
    reverseAt D (monomial m a) = monomial (D - m) a := by
  classical
  by_cases ha : a = 0
  · simp [ha, reverseAt]
  · simp [reverseAt, support_monomial, ha]

lemma optionHomogenization_monomial (d : ℕ) (m : α →₀ ℕ) (a : ℝ) :
    optionHomogenization d (monomial m a) =
      monomial (m.mapDomain Option.some + Finsupp.single none (d - m.degree)) a := by
  classical
  by_cases ha : a = 0
  · simp [optionHomogenization, ha]
  · simp [optionHomogenization, support_monomial, ha]

@[simp] lemma optionPDerivIter_apply_zero (r : ℕ) :
    optionPDerivIter r (0 : MvPolynomial (Option α) ℝ) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [optionPDerivIter_succ, ih, map_zero]

@[simp] lemma optionHomogenization_zero (d : ℕ) :
    optionHomogenization d (0 : MvPolynomial α ℝ) = 0 := by
  simp [optionHomogenization]

@[simp] lemma reverseAt_zero {β : Type*} (D : β →₀ ℕ) :
    reverseAt D (0 : MvPolynomial β ℝ) = 0 := by
  simp [reverseAt]

@[simp] lemma bblF2_zero (d q : ℕ) :
    bblF2 d q (0 : MvPolynomial α ℝ) = 0 := by simp [bblF2]

@[simp] lemma bblF3_zero [Finite α] (d q : ℕ) :
    bblF3 d q (0 : MvPolynomial α ℝ) = 0 := by simp [bblF3]

@[simp] lemma bblF4_zero [Finite α] (d p q : ℕ) :
    bblF4 d p q (0 : MvPolynomial α ℝ) = 0 := by simp [bblF4]

@[simp] lemma bblF5_zero [Finite α] (d p q : ℕ) :
    bblF5 d p q (0 : MvPolynomial α ℝ) = 0 := by simp [bblF5]

lemma bblF2_sum {β : Type*} (s : Finset β) (d q : ℕ)
    (f : β → MvPolynomial α ℝ) :
    bblF2 d q (∑ b ∈ s, f b) = ∑ b ∈ s, bblF2 d q (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [hb, bblF2_add, ih]

lemma bblF3_sum [Finite α] {β : Type*} (s : Finset β) (d q : ℕ)
    (f : β → MvPolynomial α ℝ) :
    bblF3 d q (∑ b ∈ s, f b) = ∑ b ∈ s, bblF3 d q (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [hb, bblF3_add, ih]

lemma bblF4_sum [Finite α] {β : Type*} (s : Finset β) (d p q : ℕ)
    (f : β → MvPolynomial α ℝ) :
    bblF4 d p q (∑ b ∈ s, f b) = ∑ b ∈ s, bblF4 d p q (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [hb, bblF4_add, ih]

lemma bblF5_sum [Finite α] {β : Type*} (s : Finset β) (d p q : ℕ)
    (f : β → MvPolynomial α ℝ) :
    bblF5 d p q (∑ b ∈ s, f b) = ∑ b ∈ s, bblF5 d p q (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [hb, bblF5_add, ih]

end LargestTypicalDegrees.Concentration.Phase20
