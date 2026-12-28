import YoungAddCorner
import NodalForward
import HookLengthFormula

/-!
# Forward corner recurrence for standard tableaux

The backward shifted-node formula, read at an updated node vector, gives the
forward Vandermonde update.  Normalized forward weights sum to one, yielding
the forward corner recurrence for Frobenius values and standard-tableau counts.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

variable {F : Type*} [Field F] [CharZero F]
variable {k : ℕ}

/-- A factor attached to shifting one node forward by one. -/
def forwardNodeRatio (q : Fin k → F) (r i : Fin k) : F :=
  (q r + 1 - q i) / (q r - q i)

/-- The full forward shifted-node factor. -/
def forwardNodeRatioProduct (q : Fin k → F) (r : Fin k) : F :=
  ∏ i ∈ Finset.univ.erase r, forwardNodeRatio q r i

private theorem pairProduct_ne_zero_of_injective {q : Fin k → F}
    (hq : Function.Injective q) : pairProduct q ≠ 0 := by
  classical
  rw [pairProduct]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact sub_ne_zero.mpr (fun heq => hj.ne (hq heq))

/-- Updating one node forward updates the Vandermonde product by the forward
node-ratio product. -/
theorem pairProduct_update_add {q : Fin k → F} (hq : Function.Injective q)
    (r : Fin k) (hq' : Function.Injective (Function.update q r (q r + 1))) :
    pairProduct (Function.update q r (q r + 1)) =
      forwardNodeRatioProduct q r * pairProduct q := by
  classical
  let q' := Function.update q r (q r + 1)
  have hqq : Function.update q' r (q' r - 1) = q := by
    funext i
    by_cases hi : i = r
    · subst i
      simp [q']
    · simp [q', Function.update_of_ne hi]
  have hback := pairProduct_update hq' r
  rw [hqq] at hback
  have hP : pairProduct q ≠ 0 := pairProduct_ne_zero_of_injective hq
  have hN : nodeRatioProduct q' r ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hback
    exact hP hback
  have hmain : pairProduct q' = (nodeRatioProduct q' r)⁻¹ * pairProduct q := by
    calc
      pairProduct q' = 1 * pairProduct q' := by rw [one_mul]
      _ = ((nodeRatioProduct q' r)⁻¹ * nodeRatioProduct q' r) * pairProduct q' := by
        rw [inv_mul_cancel₀ hN]
      _ = (nodeRatioProduct q' r)⁻¹ * (nodeRatioProduct q' r * pairProduct q') := by
        ring
      _ = (nodeRatioProduct q' r)⁻¹ * pairProduct q := by rw [← hback]
  have hinv : (nodeRatioProduct q' r)⁻¹ = forwardNodeRatioProduct q r := by
    rw [nodeRatioProduct, forwardNodeRatioProduct, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    simp only [q', nodeRatio, Function.update_self, Function.update_of_ne hir,
      forwardNodeRatio]
    rw [show q r + 1 - 1 - q i = q r - q i by ring, inv_div]
  change pairProduct q' = forwardNodeRatioProduct q r * pairProduct q
  rw [hmain, hinv]

private theorem nodeFactorialProduct_update_add {v : Fin k → ℕ} (r : Fin k) :
    nodeFactorialProduct (Function.update v r (v r + 1)) =
      (v r + 1) * nodeFactorialProduct v := by
  classical
  rw [nodeFactorialProduct, nodeFactorialProduct,
    ← Finset.mul_prod_erase Finset.univ (fun i => Nat.factorial (v i)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => Nat.factorial (Function.update v r (v r + 1) i)) (Finset.mem_univ r)]
  have hcommon : (∏ i ∈ Finset.univ.erase r,
      Nat.factorial (Function.update v r (v r + 1) i)) =
      ∏ i ∈ Finset.univ.erase r, Nat.factorial (v i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hcommon, Function.update_self, Nat.factorial_succ]
  ring

/-- Frobenius value after adding a corner, expressed using the normalized
forward node weight. -/
theorem frobeniusValue_addCorner (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 < k) (hrk : r < k) (hr : addableRow μ r) :
    frobeniusValue (nodes (addCorner μ hr) k) =
      ((μ.card + 1 : ℕ) : ℚ) *
        (forwardNodeRatioProduct (fun i => (nodes μ k i : ℚ)) ⟨r, hrk⟩ /
          ((nodes μ k ⟨r, hrk⟩ : ℚ) + 1)) * frobeniusValue (nodes μ k) := by
  classical
  let v := nodes μ k
  let r' : Fin k := ⟨r, hrk⟩
  let u := Function.update v r' (v r' + 1)
  have huv : u = nodes (addCorner μ hr) k := nodes_update_addCorner μ hrk hr
  have huq : Function.Injective (fun i => (u i : ℚ)) := by
    intro i j hij
    apply (nodes_strictAnti (addCorner μ hr) k).injective
    rw [← huv]
    exact Nat.cast_injective hij
  have hvq : Function.Injective (fun i => (v i : ℚ)) := by
    intro i j hij
    apply (nodes_strictAnti μ k).injective
    exact Nat.cast_injective hij
  have hcast : (fun i => (u i : ℚ)) =
      Function.update (fun i => (v i : ℚ)) r' ((v r' : ℚ) + 1) := by
    funext i
    by_cases hi : i = r'
    · subst i
      simp [u]
    · simp [u, Function.update_of_ne hi]
  have hpair : pairProduct (fun i => (u i : ℚ)) =
      forwardNodeRatioProduct (fun i => (v i : ℚ)) r' *
        pairProduct (fun i => (v i : ℚ)) := by
    rw [hcast]
    exact pairProduct_update_add hvq r' (hcast ▸ huq)
  have hk0 : μ.colLen 0 ≤ k := hk.le
  have haddk : (addCorner μ hr).colLen 0 ≤ k := by
    apply colLen_zero_le_of_rowLen_eq_zero
    rw [addCorner_rowLen_of_ne hr (by omega : k ≠ r)]
    exact rowLen_eq_zero_of_ge_height μ hk0
  have hsize : nodeSize u = μ.card + 1 := by
    rw [huv, nodeSize_nodes _ haddk, addCorner_card]
  have hsize0 : nodeSize v = μ.card := nodeSize_nodes μ hk0
  have hdenom : nodeFactorialProduct u = (v r' + 1) * nodeFactorialProduct v :=
    nodeFactorialProduct_update_add r'
  rw [← huv, frobeniusValue, frobeniusValue, hsize, hsize0, hdenom, hpair]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hv0 : (v r' : ℚ) + 1 ≠ 0 := by positivity
  have hD0 : (nodeFactorialProduct v : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => Nat.factorial_pos (v i))).ne'
  simp only [v, r'] at hv0 hD0 ⊢
  field_simp


/-- The normalized weight of one forward node update. -/
noncomputable def forwardNodeWeight (μ : YoungDiagram) (k : ℕ) (r : Fin k) : ℚ :=
  forwardNodeRatioProduct (fun i => (nodes μ k i : ℚ)) r / ((nodes μ k r : ℚ) + 1)

/-- Forward updates at non-addable rows have zero weight. -/
theorem forwardNodeWeight_eq_zero_of_not_addable (μ : YoungDiagram) {k r : ℕ}
    (hrk : r < k) (hnc : ¬ addableRow μ r) :
    forwardNodeWeight μ k ⟨r, hrk⟩ = 0 := by
  classical
  have hr0 : r ≠ 0 := by
    intro hr
    subst r
    exact hnc (Or.inl rfl)
  let s : Fin k := ⟨r - 1, by omega⟩
  have hrow : μ.rowLen (r - 1) = μ.rowLen r := by
    have ha := μ.rowLen_anti (r - 1) r (by omega)
    have hle : μ.rowLen (r - 1) ≤ μ.rowLen r := by
      by_contra hlt
      exact hnc (Or.inr (by omega))
    omega
  have hsr : s ≠ (⟨r, hrk⟩ : Fin k) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [s] at hv
    omega
  have hval : nodes μ k s = nodes μ k ⟨r, hrk⟩ + 1 := by
    simp only [nodes, shiftedRow, s, hrow]
    omega
  have hz : forwardNodeRatio (fun i => (nodes μ k i : ℚ)) ⟨r, hrk⟩ s = 0 := by
    rw [forwardNodeRatio, hval]
    simp
  rw [forwardNodeWeight, forwardNodeRatioProduct,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) hz]
  simp

/-- Sum of all normalized forward node weights. -/
theorem sum_forwardNodeWeight (μ : YoungDiagram) {k : ℕ} (hk : μ.colLen 0 < k) :
    ∑ r : Fin k, forwardNodeWeight μ k r = 1 := by
  classical
  have hk0 : 0 < k := by omega
  let i₀ : Fin k := ⟨k - 1, by omega⟩
  have hv₀ : (nodes μ k i₀ : ℚ) = 0 := by
    have hz : nodes μ k i₀ = 0 := by
      simp only [nodes, shiftedRow, i₀]
      have hrow : μ.rowLen (k - 1) = 0 :=
        rowLen_eq_zero_of_ge_height μ (by omega)
      rw [hrow]
      omega
    rw [hz]
    simp
  have hvs : Set.InjOn (fun i => (nodes μ k i : ℚ)) (Finset.univ : Finset (Fin k)) := by
    intro i hi j hj hij
    apply (nodes_strictAnti μ k).injective
    exact Nat.cast_injective hij
  have hplus : ∀ i ∈ (Finset.univ : Finset (Fin k)), (nodes μ k i : ℚ) + 1 ≠ 0 := by
    intro i hi
    positivity
  have h := sum_forward_node_ratio (Finset.univ : Finset (Fin k))
    (fun i => (nodes μ k i : ℚ)) hvs (Finset.mem_univ i₀) hv₀ hplus
  simpa only [Finset.sum_const_zero, forwardNodeWeight, forwardNodeRatioProduct,
    forwardNodeRatio, Finset.sum_attach] using h

/-- The value after a forward update, or zero at a non-addable row. -/
noncomputable def nextFrobeniusValue (μ : YoungDiagram) (k : ℕ) (r : Fin k) : ℚ :=
  if hr : addableRow μ r then frobeniusValue (nodes (addCorner μ hr) k) else 0

/-- **Forward Frobenius corner recurrence.** -/
theorem frobeniusValue_eq_sum_addCorner (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 < k) :
    ((μ.card + 1 : ℕ) : ℚ) * frobeniusValue (nodes μ k) =
      ∑ r : {r : Fin k // addableRow μ r},
        frobeniusValue (nodes (addCorner μ r.property) k) := by
  classical
  have hrec (r : Fin k) : nextFrobeniusValue μ k r =
      ((μ.card + 1 : ℕ) : ℚ) * forwardNodeWeight μ k r * frobeniusValue (nodes μ k) := by
    by_cases hr : addableRow μ r
    · rw [nextFrobeniusValue, dif_pos hr, forwardNodeWeight,
        frobeniusValue_addCorner μ hk r.isLt hr]
    · rw [nextFrobeniusValue, dif_neg hr,
        forwardNodeWeight_eq_zero_of_not_addable μ r.isLt hr]
      simp
  have hsub : (∑ r : {r : Fin k // addableRow μ r}, nextFrobeniusValue μ k r.1) =
      ∑ r : Fin k, nextFrobeniusValue μ k r := by
    calc
      (∑ r : {r : Fin k // addableRow μ r}, nextFrobeniusValue μ k r.1) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => addableRow μ r),
            nextFrobeniusValue μ k r := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun r : Fin k => addableRow μ r))
          (by simp) (nextFrobeniusValue μ k)
      _ = ∑ r : Fin k, nextFrobeniusValue μ k r := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r hr hnr
        have hnc : ¬ addableRow μ r := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnr
        simp [nextFrobeniusValue, hnc]
  calc
    ((μ.card + 1 : ℕ) : ℚ) * frobeniusValue (nodes μ k) =
        ((μ.card + 1 : ℕ) : ℚ) * frobeniusValue (nodes μ k) *
          ∑ r : Fin k, forwardNodeWeight μ k r := by rw [sum_forwardNodeWeight μ hk, mul_one]
    _ = ∑ r : Fin k, ((μ.card + 1 : ℕ) : ℚ) * forwardNodeWeight μ k r *
          frobeniusValue (nodes μ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ r : Fin k, nextFrobeniusValue μ k r := by
      apply Finset.sum_congr rfl
      intro r hr
      exact (hrec r).symm
    _ = ∑ r : {r : Fin k // addableRow μ r}, nextFrobeniusValue μ k r.1 := hsub.symm
    _ = ∑ r : {r : Fin k // addableRow μ r},
          frobeniusValue (nodes (addCorner μ r.property) k) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [nextFrobeniusValue, r.property]

/-- **Forward standard-tableau count recurrence.** -/
theorem standardTableauCount_mul_add_one_eq_sum_addCorner (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 < k) :
    (μ.card + 1) * StandardYoungTableau.count μ =
      ∑ r : {r : Fin k // addableRow μ r},
        StandardYoungTableau.count (addCorner μ r.property) := by
  classical
  have hF := frobeniusValue_eq_sum_addCorner μ hk
  rw [← standardTableauCount_eq_frobeniusValue μ hk.le] at hF
  have haddk (r : {r : Fin k // addableRow μ r}) :
      (addCorner μ r.property).colLen 0 ≤ k := by
    apply colLen_zero_le_of_rowLen_eq_zero
    rw [addCorner_rowLen_of_ne r.property (by omega : k ≠ (r : ℕ))]
    exact rowLen_eq_zero_of_ge_height μ hk.le
  have hcounts : (∑ r : {r : Fin k // addableRow μ r},
        frobeniusValue (nodes (addCorner μ r.property) k)) =
      ∑ r : {r : Fin k // addableRow μ r},
        (StandardYoungTableau.count (addCorner μ r.property) : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact (standardTableauCount_eq_frobeniusValue _ (haddk r)).symm
  rw [hcounts, ← Nat.cast_sum] at hF
  exact_mod_cast hF

end

end LargestTypicalDegrees
