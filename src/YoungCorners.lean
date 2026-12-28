import RowHookProduct
import FrobeniusUpdate

/-!
# Corner deletion and shifted nodes of a Young diagram
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- A row is a corner row when its length strictly exceeds the next row's. -/
def cornerRow (μ : YoungDiagram) (r : ℕ) : Prop := μ.rowLen (r + 1) < μ.rowLen r

theorem cornerRow_pos {μ : YoungDiagram} {r : ℕ} (hr : cornerRow μ r) :
    0 < μ.rowLen r := by
  have h : 0 ≤ μ.rowLen (r + 1) := Nat.zero_le _
  exact lt_of_le_of_lt h hr

/-- Delete the last cell of a corner row. -/
def removeCorner (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r) : YoungDiagram where
  cells := μ.cells.erase (r, μ.rowLen r - 1)
  isLowerSet := by
    rintro ⟨r', c'⟩ ⟨i, c⟩ hab hb
    change (r', c') ∈ μ.cells.erase (r, μ.rowLen r - 1) at hb
    change (i, c) ∈ μ.cells.erase (r, μ.rowLen r - 1)
    rw [Finset.mem_erase] at hb ⊢
    refine ⟨?_, μ.isLowerSet hab hb.2⟩
    intro ha
    apply hb.1
    cases ha
    apply Prod.ext
    · have hdrop : μ.rowLen (r + 1) < μ.rowLen r := hr
      by_contra hne
      have hri : r + 1 ≤ r' := by
        have hrle : r ≤ r' := hab.1
        omega
      have hlen := μ.rowLen_anti (r + 1) r' hri
      have hc : c' < μ.rowLen r' := μ.mem_iff_lt_rowLen.mp hb.2
      have hlast : μ.rowLen r - 1 ≤ c' := hab.2
      omega
    · have hlen : μ.rowLen r' ≤ μ.rowLen r := μ.rowLen_anti r r' hab.1
      have hc : c' < μ.rowLen r' := μ.mem_iff_lt_rowLen.mp hb.2
      have hlast : μ.rowLen r - 1 ≤ c' := hab.2
      omega

@[simp] theorem mem_removeCorner {μ : YoungDiagram} {r : ℕ}
    (hr : cornerRow μ r) {x : ℕ × ℕ} :
    x ∈ removeCorner μ hr ↔ x ≠ (r, μ.rowLen r - 1) ∧ x ∈ μ := by
  change (x ∈ μ.cells.erase (r, μ.rowLen r - 1)) ↔ _
  exact Finset.mem_erase

private theorem rowLen_eq_of_mem_iff (μ : YoungDiagram) (i n : ℕ)
    (h : ∀ c, (i, c) ∈ μ ↔ c < n) : μ.rowLen i = n := by
  have hr : Finset.range (μ.rowLen i) = Finset.range n := by
    ext c
    simp only [Finset.mem_range]
    rw [← μ.mem_iff_lt_rowLen, h]
  rw [μ.rowLen_eq_card, μ.row_eq_prod, hr]
  simp

@[simp] theorem removeCorner_rowLen_self {μ : YoungDiagram} {r : ℕ}
    (hr : cornerRow μ r) :
    (removeCorner μ hr).rowLen r = μ.rowLen r - 1 := by
  apply rowLen_eq_of_mem_iff
  intro c
  rw [mem_removeCorner, μ.mem_iff_lt_rowLen]
  have hp := cornerRow_pos hr
  constructor
  · rintro ⟨hne, hc⟩
    have hne' : c ≠ μ.rowLen r - 1 := by
      intro heq
      apply hne
      simp [heq]
    omega
  · intro hc
    refine ⟨?_, by omega⟩
    intro heq
    have hs := congrArg Prod.snd heq
    simp at hs
    omega

@[simp] theorem removeCorner_rowLen_of_ne {μ : YoungDiagram} {r i : ℕ}
    (hr : cornerRow μ r) (hi : i ≠ r) :
    (removeCorner μ hr).rowLen i = μ.rowLen i := by
  apply rowLen_eq_of_mem_iff
  intro c
  rw [mem_removeCorner, μ.mem_iff_lt_rowLen]
  constructor
  · exact And.right
  · intro hc
    refine ⟨?_, hc⟩
    intro heq
    have hr' := congrArg Prod.fst heq
    simp at hr'
    exact hi hr'

@[simp] theorem removeCorner_card {μ : YoungDiagram} {r : ℕ}
    (hr : cornerRow μ r) : (removeCorner μ hr).card = μ.card - 1 := by
  have hc : (r, μ.rowLen r - 1) ∈ μ := by
    rw [μ.mem_iff_lt_rowLen]
    exact Nat.sub_lt (cornerRow_pos hr) zero_lt_one
  exact Finset.card_erase_of_mem hc

/-- A zero row at index `k` certifies that the diagram has height at most `k`. -/
theorem colLen_zero_le_of_rowLen_eq_zero (μ : YoungDiagram) {k : ℕ}
    (h : μ.rowLen k = 0) : μ.colLen 0 ≤ k := by
  by_contra! hk
  have hc : (k, 0) ∈ μ := μ.mem_iff_lt_colLen.mpr (by omega)
  have hr := μ.mem_iff_lt_rowLen.mp hc
  omega

/-- Shifted rows regarded as nodes indexed by `Fin k`. -/
def nodes (μ : YoungDiagram) (k : ℕ) : Fin k → ℕ :=
  fun i => shiftedRow μ k i

theorem nodes_strictAnti (μ : YoungDiagram) (k : ℕ) : StrictAnti (nodes μ k) := by
  intro i j hij
  have hrow : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
  simp only [nodes, shiftedRow]
  omega

private theorem card_eq_sum_range_rowLen (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    ∑ r ∈ Finset.range k, μ.rowLen r = μ.card := by
  rw [card_eq_sum_rowLen]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
  intro r hrk hr
  rw [Finset.mem_range] at hrk hr
  rw [rowLen_eq_zero_of_ge_height μ (by omega)]

private theorem sum_range_sub_one (k : ℕ) :
    (∑ r ∈ Finset.range k, (k - r - 1)) = k.choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id k]
  simpa only [Nat.sub_sub, Nat.add_comm] using
    (Finset.sum_range_reflect (fun r => r) k)

theorem nodeSum_nodes (μ : YoungDiagram) {k : ℕ} (hk : μ.colLen 0 ≤ k) :
    nodeSum (nodes μ k) = μ.card + k.choose 2 := by
  rw [nodeSum]
  change (∑ i : Fin k, shiftedRow μ k i) = _
  rw [Fin.sum_univ_eq_sum_range (fun r => shiftedRow μ k r) k]
  simp only [shiftedRow, Finset.sum_add_distrib]
  rw [card_eq_sum_range_rowLen μ hk, sum_range_sub_one]

@[simp] theorem nodeSize_nodes (μ : YoungDiagram) {k : ℕ} (hk : μ.colLen 0 ≤ k) :
    nodeSize (nodes μ k) = μ.card := by
  rw [nodeSize, nodeSum_nodes μ hk]
  omega

theorem nodes_update_removeCorner (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 ≤ k) (hrk : r < k) (hr : cornerRow μ r) :
    Function.update (nodes μ k) ⟨r, hrk⟩ (nodes μ k ⟨r, hrk⟩ - 1) =
      nodes (removeCorner μ hr) k := by
  funext i
  by_cases hi : i = ⟨r, hrk⟩
  · subst i
    simp only [Function.update_self, nodes, removeCorner_rowLen_self, shiftedRow]
    have hp := cornerRow_pos hr
    omega
  · have hi' : (i : ℕ) ≠ r := by
      intro heq
      apply hi
      apply Fin.ext
      exact heq
    simp only [Function.update_of_ne hi, nodes, shiftedRow]
    rw [removeCorner_rowLen_of_ne hr hi']

/-- The multiplied recurrence specialized to deletion of one corner. -/
theorem mul_frobeniusValue_removeCorner (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 ≤ k) (hrk : r < k) (hr : cornerRow μ r) :
    (μ.card : ℚ) * frobeniusValue (nodes (removeCorner μ hr) k) =
      ((nodes μ k ⟨r, hrk⟩ : ℚ) * nodeRatioProduct (fun i => (nodes μ k i : ℚ)) ⟨r, hrk⟩) *
        frobeniusValue (nodes μ k) := by
  have hpos : k.choose 2 < nodeSum (nodes μ k) := by
    rw [nodeSum_nodes μ hk]
    have hc : 0 < μ.card := by
      apply Finset.card_pos.mpr
      refine ⟨(r, μ.rowLen r - 1), ?_⟩
      exact μ.mem_iff_lt_rowLen.mpr (Nat.sub_lt (cornerRow_pos hr) zero_lt_one)
    omega
  have hnode : 0 < nodes μ k ⟨r, hrk⟩ := by
    simp only [nodes, shiftedRow]
    have hp := cornerRow_pos hr
    omega
  have h := mul_frobeniusValue_update (nodes_strictAnti μ k) ⟨r, hrk⟩ hnode hpos
  rw [nodes_update_removeCorner μ hk hrk hr, nodeSize_nodes μ hk] at h
  exact h

/-- The shifted factor vanishes away from corner rows. -/
theorem nodeWeight_eq_zero_of_not_corner (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 ≤ k) (hrk : r < k) (hnc : ¬ cornerRow μ r) :
    (nodes μ k ⟨r, hrk⟩ : ℚ) * nodeRatioProduct (fun i => (nodes μ k i : ℚ)) ⟨r, hrk⟩ = 0 := by
  by_cases hnext : r + 1 < k
  · let s : Fin k := ⟨r + 1, hnext⟩
    have hrow : μ.rowLen (r + 1) = μ.rowLen r := by
      have ha := μ.rowLen_anti r (r + 1) (Nat.le_succ r)
      have hle : μ.rowLen r ≤ μ.rowLen (r + 1) := not_lt.mp hnc
      exact le_antisymm ha hle
    have hsr : s ≠ (⟨r, hrk⟩ : Fin k) := by
      intro h
      have := congrArg Fin.val h
      simp [s] at this
    have hz : nodeRatio (fun i => (nodes μ k i : ℚ)) ⟨r, hrk⟩ s = 0 := by
      rw [nodeRatio]
      have hval : nodes μ k s = nodes μ k ⟨r, hrk⟩ - 1 := by
        simp only [nodes, shiftedRow, s, hrow]
        omega
      rw [hval]
      have hp : 1 ≤ nodes μ k ⟨r, hrk⟩ := by
        simp only [nodes, shiftedRow]
        by_cases hp0 : μ.rowLen r = 0
        · simp only [hp0, Nat.zero_add]
          omega
        · omega
      rw [Nat.cast_sub hp]
      simp
    rw [nodeRatioProduct, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) hz,
      mul_zero]
  · have hlast : r + 1 = k := by omega
    have hzrow : μ.rowLen r = 0 := by
      have hz : μ.rowLen (r + 1) = 0 := by
        rw [hlast]
        exact rowLen_eq_zero_of_ge_height μ hk
      have ha : μ.rowLen r ≤ μ.rowLen (r + 1) := not_lt.mp hnc
      omega
    have hz : nodes μ k ⟨r, hrk⟩ = 0 := by
      simp only [nodes, shiftedRow, hzrow, Nat.zero_add]
      omega
    rw [hz]
    simp

/-- **Frobenius corner recurrence.**  The row-form value of a nonempty
Young diagram is the sum of its values after deleting each removable corner. -/
theorem frobeniusValue_eq_sum_removeCorner (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    frobeniusValue (nodes μ k) =
      ∑ r : {r : Fin k // cornerRow μ r},
        frobeniusValue (nodes (removeCorner μ r.property) k) := by
  let w : Fin k → ℚ := fun r =>
    (nodes μ k r : ℚ) * nodeRatioProduct (fun i => (nodes μ k i : ℚ)) r
  have hpos : k.choose 2 < nodeSum (nodes μ k) := by
    rw [nodeSum_nodes μ hk]
    omega
  have hzero (r : Fin k) (hnc : ¬ cornerRow μ r) : w r = 0 := by
    exact nodeWeight_eq_zero_of_not_corner μ hk r.isLt hnc
  have hsum : (∑ r : {r : Fin k // cornerRow μ r}, w r.1) = (μ.card : ℚ) := by
    calc
      (∑ r : {r : Fin k // cornerRow μ r}, w r.1) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => cornerRow μ r), w r := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun r : Fin k => cornerRow μ r) : Finset (Fin k))
          (by simp) w
      _ = ∑ r : Fin k, w r := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r hr hnr
        have hnc : ¬ cornerRow μ r := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnr
        exact hzero r hnc
      _ = (μ.card : ℚ) := by
        simpa only [w, nodeSize_nodes μ hk] using
          sum_nodeRatioProduct (nodes_strictAnti μ k) hpos
  have hrec (r : {r : Fin k // cornerRow μ r}) :
      (μ.card : ℚ) * frobeniusValue (nodes (removeCorner μ r.property) k) =
        w r.1 * frobeniusValue (nodes μ k) := by
    exact mul_frobeniusValue_removeCorner μ hk r.1.isLt r.property
  have hc0 : (μ.card : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  apply (mul_left_cancel₀ hc0)
  calc
    (μ.card : ℚ) * frobeniusValue (nodes μ k) =
        (∑ r : {r : Fin k // cornerRow μ r}, w r.1) * frobeniusValue (nodes μ k) := by
      rw [hsum]
    _ = ∑ r : {r : Fin k // cornerRow μ r},
        w r.1 * frobeniusValue (nodes μ k) := by
      rw [Finset.sum_mul]
    _ = ∑ r : {r : Fin k // cornerRow μ r},
        (μ.card : ℚ) * frobeniusValue (nodes (removeCorner μ r.property) k) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact (hrec r).symm
    _ = (μ.card : ℚ) * ∑ r : {r : Fin k // cornerRow μ r},
        frobeniusValue (nodes (removeCorner μ r.property) k) := by
      rw [Finset.mul_sum]

end LargestTypicalDegrees
