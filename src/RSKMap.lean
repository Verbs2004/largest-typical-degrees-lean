import RSKPatience
import StandardTableauSumSquares

/-!
# The actual RSK equivalence and first-row instance
-/

namespace LargestTypicalDegrees.RSK

open LargestTypicalDegrees
open LargestTypicalDegrees.SideLength
open scoped BigOperators

noncomputable section

/-- Permutation word in position order. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.range n).map (wordFun σ)

theorem ofFn_val (n : ℕ) : List.ofFn (fun i : Fin n => (i : ℕ)) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < n := by simpa using h₁
  simp [List.get_ofFn, List.get_eq_getElem, List.getElem_range, hi]

theorem word_eq_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    word σ = List.ofFn (fun i : Fin n => (σ i : ℕ)) := by
  apply List.ext_getElem (by simp [word])
  intro i h₁ h₂
  have hi : i < n := by simpa [word] using h₁
  simp [word, List.getElem_map, List.getElem_range, wordFun, hi,
    List.get_ofFn, List.get_eq_getElem]

theorem perm_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Perm (List.range n) := by
  rw [word_eq_ofFn, ← ofFn_val n]
  simpa [Function.comp_def] using
    (Equiv.Perm.ofFn_comp_perm σ (fun i : Fin n => (i : ℕ)))

theorem nodup_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Nodup :=
  (perm_word σ).nodup_iff.mpr List.nodup_range

/-- Actual RSK insertion tableau as a row-standard tableau. -/
def insertionRows {n : ℕ} (σ : Equiv.Perm (Fin n)) : RowStandard n where
  rows := (run (word σ)).p
  valid := (good_run (nodup_word σ)).validP
  nonempty := (good_run (nodup_word σ)).nonemptyP
  chain := chain_run_p (nodup_word σ)
  entries := (perm_run_p (word σ)).trans (perm_word σ)

/-- Actual RSK recording tableau as a row-standard tableau. -/
def recordingRows {n : ℕ} (σ : Equiv.Perm (Fin n)) : RowStandard n where
  rows := (run (word σ)).q
  valid := (good_run (nodup_word σ)).validQ
  nonempty := (good_run (nodup_word σ)).nonemptyQ
  chain := chain_run_q (nodup_word σ)
  entries := by
    simpa [word, time_run] using perm_run_q (word σ)

theorem sameShape_rows {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SameShape (insertionRows σ).rows (recordingRows σ).rows := sameShape_run (word σ)

/-- Natural entries do not depend on which equality of diagrams is used for
transport. -/
theorem entry_heq_of_diagram_eq {μ ν : YoungDiagram} (hd : μ = ν)
    {T : StandardYoungTableau μ} {U : StandardYoungTableau ν} (h : T ≍ U)
    {x : μ.cells} {y : ν.cells} (hx : x.1 = y.1) :
    (T.entry x : ℕ) = (U.entry y : ℕ) := by
  subst ν
  have h' : T = U := eq_of_heq h
  have hxy : x = y := Subtype.ext hx
  subst y
  exact congrArg (fun S : StandardYoungTableau μ => (S.entry x : ℕ)) h'

theorem heq_fst_of_diagram_eq {μ ν : YoungDiagram} (hd : μ = ν)
    {T Q : StandardYoungTableau μ} {U R : StandardYoungTableau ν}
    (h : (T, Q) ≍ (U, R)) : T ≍ U := by
  subst ν
  exact Eq.heq (congrArg Prod.fst (eq_of_heq h))

theorem heq_snd_of_diagram_eq {μ ν : YoungDiagram} (hd : μ = ν)
    {T Q : StandardYoungTableau μ} {U R : StandardYoungTableau ν}
    (h : (T, Q) ≍ (U, R)) : Q ≍ R := by
  subst ν
  exact Eq.heq (congrArg Prod.snd (eq_of_heq h))

namespace RowStandard

/-- The first row of the diagram is the first list row. -/
theorem rowLen_zero {n : ℕ} (T : RowStandard n) :
    T.diagram.rowLen 0 = (firstRow T.rows).length := by
  cases h : T.rows with
  | nil =>
      simp only [firstRow, List.head?_nil, Option.getD_none, List.length_nil]
      by_contra hn
      have hp : 0 < T.diagram.rowLen 0 := Nat.pos_of_ne_zero hn
      have hc : (0, 0) ∈ T.diagram := T.diagram.mem_iff_lt_rowLen.mpr hp
      have hm := YoungDiagram.mem_ofRowLens.mp hc
      simp [diagram, h] at hm
  | cons row rows =>
      have hi : 0 < (T.rows.map List.length).length := by simp [h]
      have hr := YoungDiagram.rowLen_ofRowLens
        (w := T.rows.map List.length) (hw := T.sortedGE_lengths) ⟨0, hi⟩
      simpa [diagram, firstRow, h, List.getElem_map] using hr

/-- Equal row-length sequences give equal packaged diagrams. -/
theorem diagramOf_eq_of_sameShape {n : ℕ} {T U : RowStandard n}
    (h : SameShape T.rows U.rows) : T.diagramOf = U.diagramOf := by
  apply Subtype.ext
  apply YoungDiagram.ext
  change YoungDiagram.cellsOfRowLens (T.rows.map List.length) =
    YoungDiagram.cellsOfRowLens (U.rows.map List.length)
  rw [h]

/-- Transport a constructed standard tableau along an equality of its packaged
shape with another fixed-rank diagram. -/
def toStandardOn {n : ℕ} (T : RowStandard n) (μ : YoungDiagramOf n)
    (h : T.diagramOf = μ) : StandardYoungTableau μ.1 := by
  subst μ
  exact T.toStandard

/-- Packaging into one fixed-shape standard tableau. -/
def toSigma {n : ℕ} (T : RowStandard n) :
    Σ μ : YoungDiagramOf n, StandardYoungTableau μ.1 := ⟨T.diagramOf, T.toStandard⟩

/-- Packaging is faithful on the underlying row lists. -/
theorem rows_eq_of_toSigma_eq {n : ℕ} {T U : RowStandard n}
    (h : T.toSigma = U.toSigma) : T.rows = U.rows := by
  have hd : T.diagramOf = U.diagramOf := congrArg Sigma.fst h
  have hdd : T.diagram = U.diagram := congrArg Subtype.val hd
  have hstd : T.toStandard ≍ U.toStandard := (Sigma.mk.inj_iff.mp h).2
  have hlengths : T.rows.map List.length = U.rows.map List.length := by
    have hl := congrArg YoungDiagram.rowLens hdd
    rw [diagram, YoungDiagram.rowLens_ofRowLens_eq_self T.pos_lengths,
      diagram, YoungDiagram.rowLens_ofRowLens_eq_self U.pos_lengths] at hl
    exact hl
  apply List.ext_getElem (by
    have := congrArg List.length hlengths
    simpa using this)
  intro i hiT hiU
  have hil : (T.rows[i]'hiT).length = (U.rows[i]'hiU).length := by
    have he := List.getElem_of_eq hlengths (by simpa using hiT)
    simpa [List.getElem_map] using he
  apply List.ext_getElem hil
  intro j hjT hjU
  let xT : T.diagram.cells :=
    ⟨(i, j), YoungDiagram.mem_ofRowLens.mpr ⟨by simpa using hiT,
      by simpa [List.getElem_map] using hjT⟩⟩
  let xU : U.diagram.cells :=
    ⟨(i, j), YoungDiagram.mem_ofRowLens.mpr ⟨by simpa using hiU,
      by simpa [List.getElem_map] using hjU⟩⟩
  have he := entry_heq_of_diagram_eq hdd hstd (x := xT) (y := xU) rfl
  simpa [toStandard, entryFin, entry, rowIndex, colIndex, xT, xU,
    List.get_eq_getElem] using he

theorem ext_rows {n : ℕ} {T U : RowStandard n} (h : T.rows = U.rows) : T = U := by
  cases T
  cases U
  cases h
  rfl

theorem toStandardOn_heq {n : ℕ} (T : RowStandard n) (μ : YoungDiagramOf n)
    (h : T.diagramOf = μ) : T.toStandardOn μ h ≍ T.toStandard := by
  subst μ
  rfl

end RowStandard

/-- Two row-standard tableaux with a common shape. -/
structure RowPair (n : ℕ) where
  p : RowStandard n
  q : RowStandard n
  shape : SameShape p.rows q.rows

/-- Package a row pair into the accepted target type. -/
def RowPair.toTarget {n : ℕ} (X : RowPair n) : RSKTableauPairs n :=
  ⟨X.p.diagramOf, X.p.toStandard,
    X.q.toStandardOn X.p.diagramOf
      (RowStandard.diagramOf_eq_of_sameShape X.shape.symm)⟩

/-- The actual RSK map into accepted standard-tableau pairs. -/
def rskPair {n : ℕ} (σ : Equiv.Perm (Fin n)) : RSKTableauPairs n :=
  (RowPair.mk (insertionRows σ) (recordingRows σ) (sameShape_rows σ)).toTarget

/-- Packaging row pairs is injective. -/
theorem RowPair.toTarget_injective {n : ℕ} : Function.Injective (@RowPair.toTarget n) := by
  intro X Y h
  have hd : X.p.diagramOf = Y.p.diagramOf := congrArg Sigma.fst h
  have hpq := (Sigma.mk.inj_iff.mp h).2
  have hdd : X.p.diagram = Y.p.diagram := congrArg Subtype.val hd
  have hp : X.p.toStandard ≍ Y.p.toStandard :=
    heq_fst_of_diagram_eq hdd hpq
  have hq : X.q.toStandardOn X.p.diagramOf _ ≍
      Y.q.toStandardOn Y.p.diagramOf _ := heq_snd_of_diagram_eq hdd hpq
  have hpSigma : X.p.toSigma = Y.p.toSigma := Sigma.ext hd hp
  have hdQ : X.q.diagramOf = Y.q.diagramOf :=
    (RowStandard.diagramOf_eq_of_sameShape X.shape.symm).trans
      (hd.trans (RowStandard.diagramOf_eq_of_sameShape Y.shape))
  have hqstd : X.q.toStandard ≍ Y.q.toStandard :=
    (RowStandard.toStandardOn_heq X.q X.p.diagramOf _).symm.trans
      (hq.trans (RowStandard.toStandardOn_heq Y.q Y.p.diagramOf _))
  have hqSigma : X.q.toSigma = Y.q.toSigma := Sigma.ext hdQ hqstd
  have hprows : X.p.rows = Y.p.rows := RowStandard.rows_eq_of_toSigma_eq hpSigma
  have hqrows : X.q.rows = Y.q.rows := RowStandard.rows_eq_of_toSigma_eq hqSigma
  cases X with
  | mk P Q hs =>
      cases Y with
      | mk P' Q' hs' =>
          have hp' : P = P' := RowStandard.ext_rows hprows
          have hq' : Q = Q' := RowStandard.ext_rows hqrows
          cases hp'
          cases hq'
          rfl

/-- Equality of run states from their three fields. -/
theorem run_state_ext {s t : State} (hp : s.p = t.p) (hq : s.q = t.q)
    (ht : s.time = t.time) : s = t := by
  cases s
  cases t
  simp_all

/-- The actual map is injective on permutations. -/
theorem rskPair_injective {n : ℕ} : Function.Injective (@rskPair n) := by
  intro σ τ h
  have hpq := RowPair.toTarget_injective h
  have hp : (run (word σ)).p = (run (word τ)).p :=
    congrArg (fun X : RowPair n => X.p.rows) hpq
  have hq : (run (word σ)).q = (run (word τ)).q :=
    congrArg (fun X : RowPair n => X.q.rows) hpq
  have hs : run (word σ) = run (word τ) := by
    apply run_state_ext hp hq
    simp [word]
  have hw : word σ = word τ := run_injective (nodup_word σ) (nodup_word τ) hs
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hf : (fun i : Fin n => (σ i : ℕ)) = (fun i : Fin n => (τ i : ℕ)) := by
    apply List.ofFn_injective
    rw [← word_eq_ofFn σ, ← word_eq_ofFn τ]
    exact hw
  exact congrFun hf i

/-- Cardinality of the accepted standard-tableau pair type. -/
theorem card_rskPairs (n : ℕ) : Fintype.card (RSKTableauPairs n) = Nat.factorial n := by
  classical
  calc
    Fintype.card (RSKTableauPairs n) =
        ∑ μ : YoungDiagramOf n,
          Fintype.card (StandardYoungTableau μ.1 × StandardYoungTableau μ.1) :=
      Fintype.card_sigma
    _ = ∑ μ : YoungDiagramOf n, StandardYoungTableau.count μ.1 ^ 2 := by
      apply Finset.sum_congr rfl
      intro μ hμ
      simp [StandardYoungTableau.count, pow_two]
    _ = Nat.factorial n := sum_standardTableauCount_sq n

/-- The actual Robinson--Schensted equivalence. -/
def rskEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ RSKTableauPairs n :=
  Equiv.ofBijective (@rskPair n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rskPair_injective, by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact (card_rskPairs n).symm⟩)

/-- The packaged shape is exactly the insertion tableau's shape. -/
@[simp] theorem rskPair_shape {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rskPair σ).1 = (insertionRows σ).diagramOf := rfl

@[simp] theorem rskEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rskEquiv n σ = rskPair σ := rfl

theorem rskPair_rowLen {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rskPair σ).1.1.rowLen 0 = (firstRow (run (word σ)).p).length := by
  change (insertionRows σ).diagram.rowLen 0 = _
  rw [RowStandard.rowLen_zero]
  rfl

/-- The complete exact interface required by the Plancherel side-length lemma. -/
def actualRSKFirstRowEquivalence : RSKFirstRowEquivalence where
  rsk := rskEquiv
  firstRow := by
    intro n σ k
    change k ≤ (rskPair σ).1.1.rowLen 0 ↔ HasIncreasingSubsequence σ k
    rw [rskPair_rowLen]
    exact firstRow_length_iff σ k

end

end LargestTypicalDegrees.RSK
