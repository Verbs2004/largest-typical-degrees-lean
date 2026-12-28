import NodalIdentity

/-!
# Updating a Vandermonde product at one node
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

noncomputable section

variable {F : Type*} [Field F] [CharZero F]
variable {k : ℕ}

/-- The upper-triangular Vandermonde product. -/
def pairProduct (q : Fin k → F) : F :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j), (q i - q j)

/-- Factors attached to one row of `pairProduct`. -/
def pairRow (q : Fin k → F) (i : Fin k) : F :=
  ∏ j ∈ Finset.univ.filter (fun j => i < j), (q i - q j)

@[simp] theorem pairProduct_eq_prod_pairRow (q : Fin k → F) :
    pairProduct q = ∏ i, pairRow q i := rfl

/-- The shifted-node factor indexed by an ordered pair. -/
def nodeRatio (q : Fin k → F) (r i : Fin k) : F :=
  (q r - 1 - q i) / (q r - q i)

/-- The full shifted-node factor. -/
def nodeRatioProduct (q : Fin k → F) (r : Fin k) : F :=
  ∏ i ∈ Finset.univ.erase r, nodeRatio q r i

/-- Per-row factors accounting for an update at `r`. -/
def rowUpdateFactor (q : Fin k → F) (r i : Fin k) : F :=
  if i = r then
    ∏ j ∈ Finset.univ.filter (fun j => r < j), nodeRatio q r j
  else if i < r then nodeRatio q r i else 1

private theorem row_update_factor_product (q : Fin k → F) (r : Fin k) :
    (∏ i, rowUpdateFactor q r i) = nodeRatioProduct q r := by
  classical
  have herase : Finset.univ.erase r =
      (Finset.univ.filter (fun i => i < r)) ∪
        (Finset.univ.filter (fun i => r < i)) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne hi.1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro h
      exact ⟨ne_iff_lt_or_gt.mpr h, trivial⟩
  have hdisj : Disjoint (Finset.univ.filter (fun i => i < r))
      (Finset.univ.filter (fun i => r < i)) := by
    rw [Finset.disjoint_left]
    intro i hi h'i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi h'i
    omega
  rw [nodeRatioProduct, herase, Finset.prod_union hdisj]
  simp [rowUpdateFactor, Finset.prod_ite, Finset.filter_filter,
    and_comm, and_left_comm, and_assoc, mul_comm]
  have hc : (Finset.univ.filter (fun x : Fin k => x = r)).card = 1 := by
    rw [Finset.filter_eq', if_pos (Finset.mem_univ r), Finset.card_singleton]
  have hf : (Finset.univ.filter (fun j : Fin k => ¬ j = r ∧ j < r)) =
      Finset.univ.filter (fun j : Fin k => j < r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro heq
      subst j
      exact lt_irrefl _ h
  rw [hc, pow_one, hf]

private theorem pairRow_update_of_lt {q : Fin k → F} {r i : Fin k}
    (hq : Function.Injective q) (hir : i < r) :
    pairRow (Function.update q r (q r - 1)) i =
      nodeRatio q r i * pairRow q i := by
  classical
  have hne : q r - q i ≠ 0 := sub_ne_zero.mpr (fun h => hir.ne (hq h).symm)
  let s := Finset.univ.filter (fun j => i < j)
  have hr : r ∈ s := by simp [s, hir]
  have hprod := Finset.mul_prod_erase s
    (fun j => q i - q j) hr
  have hprod' := Finset.mul_prod_erase s
    (fun j => Function.update q r (q r - 1) i - Function.update q r (q r - 1) j) hr
  have hs : s.erase r = Finset.univ.filter (fun j => i < j ∧ j ≠ r) := by
    ext j
    simp [s, and_comm]
  have hcommon : ∀ j ∈ s.erase r,
      q i - Function.update q r (q r - 1) j = q i - q j := by
    intro j hj
    have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
    have hir' : i ≠ r := hir.ne
    simp [Function.update_of_ne hjr, Function.update_of_ne hir']
  rw [pairRow, pairRow]
  change s.prod (fun j => Function.update q r (q r - 1) i - Function.update q r (q r - 1) j) = _
  rw [← hprod', ← hprod]
  rw [Function.update_of_ne hir.ne, Function.update_self]
  rw [Finset.prod_congr rfl hcommon]
  change (q i - (q r - 1)) * _ = nodeRatio q r i * ((q i - q r) * _)
  rw [nodeRatio]
  field_simp
  ring

private theorem pairRow_update_of_eq {q : Fin k → F} {r i : Fin k}
    (hq : Function.Injective q) (hir : i = r) :
    pairRow (Function.update q r (q r - 1)) i =
      (∏ j ∈ Finset.univ.filter (fun j => r < j), nodeRatio q r j) * pairRow q i := by
  subst i
  classical
  simp only [pairRow, Function.update_self]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hne : q r - q j ≠ 0 := sub_ne_zero.mpr (fun h => hj.ne (hq h))
  rw [Function.update_of_ne hj.ne', nodeRatio]
  field_simp <;> ring

private theorem pairRow_update_of_gt {q : Fin k → F} {r i : Fin k}
    (hir : r < i) :
    pairRow (Function.update q r (q r - 1)) i = pairRow q i := by
  classical
  apply Finset.prod_congr rfl
  intro j hj
  simp only [pairRow, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have hjr : j ≠ r := by omega
  have hir' : i ≠ r := by omega
  simp [Function.update_of_ne hjr, Function.update_of_ne hir']

/-- Updating one node by one multiplies the Vandermonde product by the
shifted-node factor. -/
theorem pairProduct_update {q : Fin k → F} (hq : Function.Injective q) (r : Fin k) :
    pairProduct (Function.update q r (q r - 1)) =
      nodeRatioProduct q r * pairProduct q := by
  rw [← row_update_factor_product]
  simp only [pairProduct_eq_prod_pairRow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rcases lt_trichotomy i r with hir | hir | hir
  · rw [pairRow_update_of_lt hq hir]
    simp [rowUpdateFactor, hir, hir.ne]
  · subst i
    rw [pairRow_update_of_eq hq rfl]
    simp [rowUpdateFactor]
  · rw [pairRow_update_of_gt hir]
    have h1 : i ≠ r := hir.ne'
    have h2 : ¬ i < r := not_lt_of_ge hir.le
    simp [rowUpdateFactor, h1, h2]

/-- Sum of natural-valued shifted nodes. -/
def nodeSum (v : Fin k → ℕ) : ℕ := ∑ i, v i

/-- Size represented by shifted nodes. -/
def nodeSize (v : Fin k → ℕ) : ℕ := nodeSum v - k.choose 2

/-- Product of node factorials. -/
def nodeFactorialProduct (v : Fin k → ℕ) : ℕ := ∏ i, Nat.factorial (v i)

/-- The Frobenius row-form value as a rational number. -/
noncomputable def frobeniusValue (v : Fin k → ℕ) : ℚ :=
  Nat.factorial (nodeSize v) * pairProduct (fun i => (v i : ℚ)) / (nodeFactorialProduct v : ℚ)

private theorem nodeSum_update {v : Fin k → ℕ} (r : Fin k) (hr : 0 < v r) :
    nodeSum (Function.update v r (v r - 1)) + 1 = nodeSum v := by
  classical
  rw [nodeSum, nodeSum, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ (Function.update v r (v r - 1))
      (Finset.mem_univ r)]
  have hcommon : (∑ i ∈ Finset.univ.erase r, Function.update v r (v r - 1) i) =
      ∑ i ∈ Finset.univ.erase r, v i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hcommon, Function.update_self]
  omega

private theorem nodeSize_update {v : Fin k → ℕ} (r : Fin k) (hr : 0 < v r)
    (hpos : k.choose 2 < nodeSum v) :
    nodeSize (Function.update v r (v r - 1)) + 1 = nodeSize v := by
  have hs := nodeSum_update r hr
  simp only [nodeSize]
  omega

private theorem nodeFactorialProduct_update {v : Fin k → ℕ} (r : Fin k) (hr : 0 < v r) :
    nodeFactorialProduct v = v r * nodeFactorialProduct (Function.update v r (v r - 1)) := by
  classical
  rw [nodeFactorialProduct, nodeFactorialProduct,
    ← Finset.mul_prod_erase Finset.univ (fun i => Nat.factorial (v i)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => Nat.factorial (Function.update v r (v r - 1) i)) (Finset.mem_univ r)]
  have hcommon : (∏ i ∈ Finset.univ.erase r, Nat.factorial (Function.update v r (v r - 1) i)) =
      ∏ i ∈ Finset.univ.erase r, Nat.factorial (v i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hcommon, Function.update_self]
  have hs : v r - 1 + 1 = v r := by omega
  rw [← hs, Nat.factorial_succ]
  simp [mul_assoc, mul_comm, mul_left_comm]

private theorem cast_nodeSize {v : Fin k → ℕ} (hpos : k.choose 2 < nodeSum v) :
    (nodeSize v : ℚ) = (∑ i, (v i : ℚ)) - (k.choose 2 : ℚ) := by
  rw [nodeSize, Nat.cast_sub hpos.le, nodeSum]
  simp only [Nat.cast_sum]

/-- Multiplied form of the corner recurrence for the Frobenius value. -/
theorem mul_frobeniusValue_update {v : Fin k → ℕ} (hv : StrictAnti v)
    (r : Fin k) (hr : 0 < v r) (hpos : k.choose 2 < nodeSum v) :
    (nodeSize v : ℚ) * frobeniusValue (Function.update v r (v r - 1)) =
      ((v r : ℚ) * nodeRatioProduct (fun i => (v i : ℚ)) r) * frobeniusValue v := by
  have hq : Function.Injective (fun i => (v i : ℚ)) := by
    intro i j hij
    apply hv.injective
    change (v i : ℚ) = (v j : ℚ) at hij
    exact_mod_cast hij
  have hpair := pairProduct_update hq r
  have hdenom := nodeFactorialProduct_update r hr
  have hsize := nodeSize_update r hr hpos
  have hD : ((nodeFactorialProduct v : ℕ) : ℚ) =
      (v r : ℚ) * (nodeFactorialProduct (Function.update v r (v r - 1)) : ℚ) := by
    exact_mod_cast hdenom
  have hD0 : (nodeFactorialProduct (Function.update v r (v r - 1)) : ℚ) ≠ 0 := by
    have hp : 0 < nodeFactorialProduct (Function.update v r (v r - 1)) := by
      apply Finset.prod_pos
      intro i hi
      exact Nat.factorial_pos _
    exact_mod_cast hp.ne'
  have hvr : (v r : ℚ) ≠ 0 := by exact_mod_cast hr.ne' 
  have hfact : Nat.factorial (nodeSize v) = nodeSize v * Nat.factorial (nodeSize (Function.update v r (v r - 1))) := by
    rw [← hsize, Nat.factorial_succ]
  have hfactQ : (Nat.factorial (nodeSize v) : ℚ) =
      (nodeSize v : ℚ) * (Nat.factorial (nodeSize (Function.update v r (v r - 1))) : ℚ) := by
    exact_mod_cast hfact
  have hcast : (fun i => ((Function.update v r (v r - 1) i : ℕ) : ℚ)) =
      Function.update (fun i => (v i : ℚ)) r ((v r : ℚ) - 1) := by
    funext i
    by_cases hi : i = r
    · subst i
      simp only [Function.update_self]
      rw [Nat.cast_sub (show 1 ≤ v r by omega)]
      simp
    · simp [Function.update_of_ne hi]
  rw [frobeniusValue, frobeniusValue, hcast, hpair, hD, hfactQ]
  field_simp <;> ring

/-- The shifted-node factors sum to the represented size. -/
theorem sum_nodeRatioProduct {v : Fin k → ℕ} (hv : StrictAnti v)
    (hpos : k.choose 2 < nodeSum v) :
    (∑ r, (v r : ℚ) * nodeRatioProduct (fun i => (v i : ℚ)) r) = (nodeSize v : ℚ) := by
  have hq : Set.InjOn (fun i => (v i : ℚ)) (Finset.univ : Finset (Fin k)) := by
    intro i hi j hj hij
    apply hv.injective
    change (v i : ℚ) = (v j : ℚ) at hij
    exact_mod_cast hij
  have h := sum_shifted_node_ratio (Finset.univ : Finset (Fin k))
    (fun i => (v i : ℚ)) hq
  rw [cast_nodeSize hpos]
  simpa [nodeRatioProduct, nodeRatio] using h

end

end LargestTypicalDegrees
