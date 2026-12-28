import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.ByContra

/-!
# Maya coordinates of a finite Young diagram

We use zero-based rows and columns.  The `r`-th beta number is
`rowLen r - r - 1`, so the vacuum beta numbers are `-1, -2, ...`.
The main constructions in this file identify the cells of a Young diagram
with particle--hole inversions and identify hooks with their distances.
-/

namespace LargestTypicalDegrees

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The zero-based beta numbers of a Young diagram. -/
def beta (μ : YoungDiagram) (r : ℕ) : ℤ :=
  (μ.rowLen r : ℤ) - (r : ℤ) - 1

/-- The column analogue of `beta`; it enumerates holes in column coordinates. -/
def gamma (μ : YoungDiagram) (c : ℕ) : ℤ :=
  (c : ℤ) - (μ.colLen c : ℤ)

/-- A site is a particle when it occurs among the beta numbers. -/
def particle (μ : YoungDiagram) (i : ℤ) : Prop := ∃ r : ℕ, beta μ r = i

/-- A hole is a site which is not a particle. -/
def hole (μ : YoungDiagram) (i : ℤ) : Prop := ¬ particle μ i

/-- The ordinary hook length, in zero-based arm/leg coordinates. -/
def hookLength (μ : YoungDiagram) (r c : ℕ) : ℕ :=
  (μ.rowLen r - (c + 1)) + (μ.colLen c - (r + 1)) + 1

/-- The pair of integer coordinates attached to a cell. -/
def cellPair (μ : YoungDiagram) (rc : ℕ × ℕ) : ℤ × ℤ :=
  (beta μ rc.1, gamma μ rc.2)

/-- Particle--hole inversions: a particle strictly to the right of a hole. -/
def MayaPair (μ : YoungDiagram) : Type :=
  {p : ℤ × ℤ // p.2 < p.1 ∧ particle μ p.1 ∧ hole μ p.2}

/-- Beta numbers strictly decrease, including all the zero rows at the end. -/
theorem beta_strictAnti (μ : YoungDiagram) : StrictAnti (beta μ) := by
  intro r s hrs
  have hrows := μ.rowLen_anti r s (Nat.le_of_lt hrs)
  dsimp [beta]
  omega

/-- The hole coordinates strictly increase. -/
theorem gamma_strictMono (μ : YoungDiagram) : StrictMono (gamma μ) := by
  intro c d hcd
  have hcols := μ.colLen_anti c d (Nat.le_of_lt hcd)
  dsimp [gamma]
  omega

/-- Rows at or beyond the height of a diagram are empty. -/
theorem rowLen_eq_zero_of_ge_height (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) : μ.rowLen r = 0 := by
  have hn : (r, 0) ∉ μ := by
    rw [μ.mem_iff_lt_colLen]
    omega
  rw [μ.mem_iff_lt_rowLen] at hn
  omega

/-- Eventually the beta numbers are exactly the vacuum beta numbers. -/
theorem beta_eq_vacuum (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) : beta μ r = -(r : ℤ) - 1 := by
  simp [beta, rowLen_eq_zero_of_ge_height μ hr]

/-- Every integer lies strictly above some beta number. -/
theorem exists_beta_lt (μ : YoungDiagram) (j : ℤ) : ∃ r : ℕ, beta μ r < j := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-(j + 1) : ℤ)
  let r := μ.colLen 0 + n
  have hr : μ.colLen 0 ≤ r := by dsimp [r]; omega
  refine ⟨r, ?_⟩
  rw [beta_eq_vacuum μ hr]
  dsimp [r]
  omega

/-- The image of a cell is a particle--hole inversion. -/
theorem cellPair_mem (μ : YoungDiagram) {rc : ℕ × ℕ} (hrc : rc ∈ μ) :
    (cellPair μ rc).2 < (cellPair μ rc).1 ∧
      particle μ (cellPair μ rc).1 ∧ hole μ (cellPair μ rc).2 := by
  rcases rc with ⟨r, c⟩
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  refine ⟨?_, ⟨r, rfl⟩, ?_⟩
  · dsimp [cellPair, beta, gamma]
    omega
  · rintro ⟨s, hs⟩
    change beta μ s = gamma μ c at hs
    by_cases hsc : s < μ.colLen c
    · have hrows : c < μ.rowLen s :=
        μ.mem_iff_lt_rowLen.mp (μ.mem_iff_lt_colLen.mpr hsc)
      dsimp [beta, gamma] at hs
      omega
    · have hcs : μ.colLen c ≤ s := by omega
      have hrows : μ.rowLen s ≤ c := by
        by_contra! hmem
        have := μ.mem_iff_lt_colLen.mp (μ.mem_iff_lt_rowLen.mpr hmem)
        omega
      dsimp [beta, gamma] at hs
      omega

/-- The cell-to-inversion map, packaged with its validity proof. -/
def cellToMayaPair (μ : YoungDiagram) (rc : μ.cells) : MayaPair μ :=
  ⟨cellPair μ rc.1, cellPair_mem μ rc.2⟩

/-- The cell-to-inversion map is injective. -/
theorem cellToMayaPair_injective (μ : YoungDiagram) :
    Function.Injective (cellToMayaPair μ) := by
  rintro ⟨⟨r, c⟩, hrc⟩ ⟨⟨r', c'⟩, hrc'⟩ heq
  have hp : (beta μ r, gamma μ c) = (beta μ r', gamma μ c') := congrArg Subtype.val heq
  have hβ : beta μ r = beta μ r' := congrArg Prod.fst hp
  have hγ : gamma μ c = gamma μ c' := congrArg Prod.snd hp
  have hrr : r = r' := (beta_strictAnti μ).injective hβ
  have hcc : c = c' := (gamma_strictMono μ).injective hγ
  cases hrr
  cases hcc
  rfl

/-- Hook length is exactly the distance between the particle and the hole. -/
theorem hookLength_eq_pairDistance (μ : YoungDiagram) {r c : ℕ}
    (hrc : (r, c) ∈ μ) :
    (hookLength μ r c : ℤ) = (cellPair μ (r, c)).1 - (cellPair μ (r, c)).2 := by
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  dsimp [hookLength, cellPair, beta, gamma]
  omega

/-- The first row whose beta number lies below `j`. -/
noncomputable def cutoff (μ : YoungDiagram) (j : ℤ) : ℕ :=
  Nat.find (exists_beta_lt μ j)

@[simp] theorem beta_cutoff_lt (μ : YoungDiagram) (j : ℤ) :
    beta μ (cutoff μ j) < j :=
  Nat.find_spec (exists_beta_lt μ j)

theorem beta_lt_iff_cutoff_le (μ : YoungDiagram) (j : ℤ) (r : ℕ) :
    beta μ r < j ↔ cutoff μ j ≤ r := by
  constructor
  · intro hr
    by_contra! hlt
    exact Nat.find_min (exists_beta_lt μ j) hlt hr
  · intro hr
    exact lt_of_le_of_lt ((beta_strictAnti μ).antitone hr) (beta_cutoff_lt μ j)

/-- Before the cutoff, all beta numbers are strictly above a hole. -/
theorem lt_beta_iff_lt_cutoff (μ : YoungDiagram) {j : ℤ} (hj : hole μ j)
    (r : ℕ) : j < beta μ r ↔ r < cutoff μ j := by
  constructor
  · intro hr
    by_contra! hle
    have := (beta_lt_iff_cutoff_le μ j r).mpr hle
    omega
  · intro hr
    have hle : j ≤ beta μ r := le_of_not_gt (Nat.find_min (exists_beta_lt μ j) hr)
    have hne : beta μ r ≠ j := by
      intro heq
      exact hj ⟨r, heq⟩
    omega

/-- Every particle--hole inversion comes from a unique cell. -/
theorem cellToMayaPair_surjective (μ : YoungDiagram) :
    Function.Surjective (cellToMayaPair μ) := by
  rintro ⟨⟨i, j⟩, hij, ⟨r, hr⟩, hj⟩
  let s := cutoff μ j
  have hs : beta μ s < j := beta_cutoff_lt μ j
  have hir : j < beta μ r := by rw [hr]; exact hij
  have hrs : r < s := (lt_beta_iff_lt_cutoff μ hj r).mp hir
  have hc_nonneg : 0 ≤ j + (s : ℤ) := by
    dsimp [beta] at hs
    omega
  let c : ℕ := (j + (s : ℤ)).toNat
  have hc_cast : (c : ℤ) = j + (s : ℤ) := Int.toNat_of_nonneg hc_nonneg
  have hrow_s : μ.rowLen s ≤ c := by
    dsimp [beta] at hs
    omega
  have hrows : ∀ t : ℕ, c < μ.rowLen t ↔ t < s := by
    intro t
    constructor
    · intro hct
      by_contra! hst
      have hanti := μ.rowLen_anti s t hst
      omega
    · intro hts
      have hts' : t ≤ s - 1 := by omega
      have hanti := μ.rowLen_anti t (s - 1) hts'
      have hpred : j < beta μ (s - 1) :=
        (lt_beta_iff_lt_cutoff μ hj (s - 1)).mpr (by dsimp [s]; omega)
      dsimp [beta] at hpred
      omega
  have hcol : μ.colLen c = s := by
    have hiff : ∀ t : ℕ, t < μ.colLen c ↔ t < s := by
      intro t
      rw [← μ.mem_iff_lt_colLen, μ.mem_iff_lt_rowLen]
      exact hrows t
    have hleft : ¬ μ.colLen c < s := by
      intro hlt
      exact (lt_irrefl _ ((hiff (μ.colLen c)).mpr hlt))
    have hright : ¬ s < μ.colLen c := by
      intro hlt
      exact (lt_irrefl _ ((hiff s).mp hlt))
    omega
  have hmem : (r, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr ((hrows r).mpr hrs)
  refine ⟨⟨(r, c), hmem⟩, ?_⟩
  apply Subtype.ext
  change (beta μ r, gamma μ c) = (i, j)
  have hg : gamma μ c = j := by
    dsimp [gamma]
    rw [hcol]
    omega
  exact Prod.ext hr hg

/-- The finite Young diagram/Maya inversion bijection. -/
noncomputable def cellsEquivMayaPairs (μ : YoungDiagram) : μ.cells ≃ MayaPair μ :=
  Equiv.ofBijective (cellToMayaPair μ)
    ⟨cellToMayaPair_injective μ, cellToMayaPair_surjective μ⟩

/-- Finiteness of the inversion type, transported from the cells. -/
noncomputable instance mayaPairFintype (μ : YoungDiagram) : Fintype (MayaPair μ) :=
  Fintype.ofEquiv μ.cells (cellsEquivMayaPairs μ)

/-- The positive distance associated with a particle--hole inversion. -/
def mayaPairDistance {μ : YoungDiagram} (p : MayaPair μ) : ℕ :=
  (p.1.1 - p.1.2).toNat

@[simp] theorem cellToMayaPair_distance {μ : YoungDiagram} (rc : μ.cells) :
    mayaPairDistance (cellToMayaPair μ rc) = hookLength μ rc.1.1 rc.1.2 := by
  have hlt := (cellPair_mem μ rc.2).1
  apply Int.ofNat.inj
  change (((cellPair μ rc.1).1 - (cellPair μ rc.1).2).toNat : ℤ) =
    (hookLength μ rc.1.1 rc.1.2 : ℤ)
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
  exact (hookLength_eq_pairDistance μ rc.2).symm

/-- Any multiplicative statistic of the hook lengths can be summed over
particle--hole inversions instead. -/
theorem prod_cells_eq_prod_mayaPairs {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∏ rc : μ.cells, f (hookLength μ rc.1.1 rc.1.2)) =
      ∏ p : MayaPair μ, f (mayaPairDistance p) := by
  rw [← Equiv.prod_comp (cellsEquivMayaPairs μ) (fun p => f (mayaPairDistance p))]
  apply Finset.prod_congr rfl
  intro rc _
  change f (hookLength μ rc.1.1 rc.1.2) = f (mayaPairDistance (cellToMayaPair μ rc))
  rw [cellToMayaPair_distance]

/-- Additive counterpart of `prod_cells_eq_prod_mayaPairs`. -/
theorem sum_cells_eq_sum_mayaPairs {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∑ rc : μ.cells, f (hookLength μ rc.1.1 rc.1.2)) =
      ∑ p : MayaPair μ, f (mayaPairDistance p) := by
  rw [← Equiv.sum_comp (cellsEquivMayaPairs μ) (fun p => f (mayaPairDistance p))]
  apply Finset.sum_congr rfl
  intro rc _
  change f (hookLength μ rc.1.1 rc.1.2) = f (mayaPairDistance (cellToMayaPair μ rc))
  rw [cellToMayaPair_distance]

/-- The product of all hooks is the product of all inversion distances. -/
theorem prod_hookLength_eq_prod_mayaPairDistance (μ : YoungDiagram) :
    (∏ rc : μ.cells, hookLength μ rc.1.1 rc.1.2) =
      ∏ p : MayaPair μ, mayaPairDistance p :=
  prod_cells_eq_prod_mayaPairs μ id

/-- The logarithmic hook energy in Maya coordinates. -/
theorem sum_log_hookLength_eq_sum_log_mayaPairDistance (μ : YoungDiagram) :
    (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2)) =
      ∑ p : MayaPair μ, Real.log (mayaPairDistance p) :=
  sum_cells_eq_sum_mayaPairs μ (fun h => Real.log h)

/-- The number of inversions is the number of boxes. -/
theorem card_mayaPairs (μ : YoungDiagram) :
    Fintype.card (MayaPair μ) = μ.card := by
  rw [← Fintype.card_congr (cellsEquivMayaPairs μ)]
  exact Fintype.card_coe μ.cells

/-- A row decomposition of the size of a Young diagram. -/
theorem card_eq_sum_rowLen (μ : YoungDiagram) :
    μ.card = ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r := by
  classical
  have H : (μ.cells : Set (ℕ × ℕ)).MapsTo Prod.fst
      (Finset.range (μ.colLen 0)) := by
    intro rc hrc
    have hcol : rc.1 < μ.colLen rc.2 := μ.mem_iff_lt_colLen.mp hrc
    have hanti := μ.colLen_anti 0 rc.2 (Nat.zero_le _)
    simpa only [Finset.coe_range, Set.mem_Iio] using
      (show rc.1 < μ.colLen 0 by omega)
  change μ.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro r _
  simpa [YoungDiagram.row] using (μ.rowLen_eq_card (i := r)).symm

/-- Exact size identity in row-indexed Maya coordinates. -/
theorem maya_size_beta (μ : YoungDiagram) :
    (μ.card : ℤ) = ∑ r ∈ Finset.range (μ.colLen 0), (beta μ r + (r : ℤ) + 1) := by
  rw [card_eq_sum_rowLen]
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  dsimp [beta]
  ring

/-- Real-valued form of `maya_size_beta`: each moved particle contributes its
change of weight `i + 1/2` relative to its vacuum particle. -/
theorem maya_size_weighted (μ : YoungDiagram) :
    (μ.card : ℝ) = ∑ r ∈ Finset.range (μ.colLen 0),
      ((((beta μ r : ℝ) + 1 / 2)) - (((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 / 2)) := by
  rw [card_eq_sum_rowLen]
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  dsimp [beta]
  push_cast
  ring

/-- A symmetric finite box of integer sites. -/
noncomputable def siteBox (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Every row and column length is bounded by the size of the diagram. -/
theorem rowLen_le_card (μ : YoungDiagram) (r : ℕ) : μ.rowLen r ≤ μ.card := by
  rw [μ.rowLen_eq_card]
  apply Finset.card_le_card
  intro rc hrc
  exact (YoungDiagram.mem_row_iff.mp hrc).1

theorem colLen_le_card (μ : YoungDiagram) (c : ℕ) : μ.colLen c ≤ μ.card := by
  rw [μ.colLen_eq_card]
  apply Finset.card_le_card
  intro rc hrc
  exact (YoungDiagram.mem_col_iff.mp hrc).1

/-- Both coordinates of a cell inversion lie in the box of radius `μ.card`. -/
theorem cellPair_mem_siteBox_card (μ : YoungDiagram) {rc : ℕ × ℕ}
    (hrc : rc ∈ μ) : cellPair μ rc ∈ siteBox μ.card ×ˢ siteBox μ.card := by
  rcases rc with ⟨r, c⟩
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  have hrl := rowLen_le_card μ r
  have hcl := colLen_le_card μ c
  simp only [Finset.mem_product, siteBox, Finset.mem_Icc]
  dsimp [cellPair, beta, gamma]
  omega

/-- Uniform finite support for all particle--hole inversions. -/
theorem mayaPair_mem_siteBox_card (μ : YoungDiagram) (p : MayaPair μ) :
    p.1 ∈ siteBox μ.card ×ˢ siteBox μ.card := by
  obtain ⟨rc, hrc⟩ := cellToMayaPair_surjective μ p
  rw [← hrc]
  exact cellPair_mem_siteBox_card μ rc.2

/-- All valid inversions whose two sites lie in a given finite box. -/
noncomputable def inversionFinset (μ : YoungDiagram) (N : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((siteBox N) ×ˢ (siteBox N)).filter fun p =>
    p.2 < p.1 ∧ particle μ p.1 ∧ hole μ p.2

@[simp] theorem mem_inversionFinset {μ : YoungDiagram} {N : ℕ} {p : ℤ × ℤ} :
    p ∈ inversionFinset μ N ↔
      p ∈ siteBox N ×ˢ siteBox N ∧
        (p.2 < p.1 ∧ particle μ p.1 ∧ hole μ p.2) := by
  classical
  simp [inversionFinset]

/-- At radius `μ.card`, the finite inversion set is the exact subtype
`MayaPair μ`, with no spurious or omitted pairs. -/
theorem mem_inversionFinset_card {μ : YoungDiagram} (p : ℤ × ℤ) :
    p ∈ inversionFinset μ μ.card ↔
      p.2 < p.1 ∧ particle μ p.1 ∧ hole μ p.2 := by
  constructor
  · intro hp
    exact (mem_inversionFinset.mp hp).2
  · intro hp
    apply mem_inversionFinset.mpr
    refine ⟨?_, hp⟩
    exact mayaPair_mem_siteBox_card μ ⟨p, hp⟩

/-- Additive hook statistics as an explicitly filtered finite integer sum. -/
theorem sum_mayaPairs_eq_inversionFinset {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∑ p : MayaPair μ, f (mayaPairDistance p)) =
      ∑ p ∈ inversionFinset μ μ.card, f ((p.1 - p.2).toNat) := by
  classical
  symm
  refine Finset.sum_bij
    (fun p hp => (⟨p, (mem_inversionFinset_card p).mp hp⟩ : MayaPair μ)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_univ _
  · intro p hp q hq heq
    exact congrArg Subtype.val heq
  · intro q hq
    exact ⟨q.1, (mem_inversionFinset_card q.1).mpr q.2, rfl⟩
  · intro p hp
    rfl

/-- Multiplicative hook statistics as an explicitly filtered finite integer product. -/
theorem prod_mayaPairs_eq_inversionFinset {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∏ p : MayaPair μ, f (mayaPairDistance p)) =
      ∏ p ∈ inversionFinset μ μ.card, f ((p.1 - p.2).toNat) := by
  classical
  symm
  refine Finset.prod_bij
    (fun p hp => (⟨p, (mem_inversionFinset_card p).mp hp⟩ : MayaPair μ)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_univ _
  · intro p hp q hq heq
    exact congrArg Subtype.val heq
  · intro q hq
    exact ⟨q.1, (mem_inversionFinset_card q.1).mpr q.2, rfl⟩
  · intro p hp
    rfl

/-- Expand an inversion statistic into a double sum over integer sites. -/
theorem sum_inversionFinset_eq_box {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (F : ℤ × ℤ → M) :
    (∑ p ∈ inversionFinset μ μ.card, F p) =
      ∑ i ∈ siteBox μ.card, ∑ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j then F (i, j) else 0 := by
  classical
  simp only [inversionFinset, Finset.sum_filter, Finset.sum_product]

/-- Expand an inversion statistic into a double product over integer sites. -/
theorem prod_inversionFinset_eq_box {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (F : ℤ × ℤ → M) :
    (∏ p ∈ inversionFinset μ μ.card, F p) =
      ∏ i ∈ siteBox μ.card, ∏ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j then F (i, j) else 1 := by
  classical
  simp only [inversionFinset, Finset.prod_filter, Finset.prod_product]

/-- Cell-indexed additive hook statistics as finite Maya-coordinate sums. -/
theorem sum_cells_eq_mayaBox {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∑ rc : μ.cells, f (hookLength μ rc.1.1 rc.1.2)) =
      ∑ i ∈ siteBox μ.card, ∑ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j then f ((i - j).toNat) else 0 := by
  rw [sum_cells_eq_sum_mayaPairs, sum_mayaPairs_eq_inversionFinset]
  exact sum_inversionFinset_eq_box μ (fun p => f ((p.1 - p.2).toNat))

/-- Cell-indexed multiplicative hook statistics as finite Maya-coordinate products. -/
theorem prod_cells_eq_mayaBox {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    (∏ rc : μ.cells, f (hookLength μ rc.1.1 rc.1.2)) =
      ∏ i ∈ siteBox μ.card, ∏ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j then f ((i - j).toNat) else 1 := by
  rw [prod_cells_eq_prod_mayaPairs, prod_mayaPairs_eq_inversionFinset]
  exact prod_inversionFinset_eq_box μ (fun p => f ((p.1 - p.2).toNat))

/-- The binary Maya configuration as an integer-valued function. -/
noncomputable def eta (μ : YoungDiagram) (i : ℤ) : ℤ :=
  if particle μ i then 1 else 0

/-- The vacuum Maya configuration. -/
noncomputable def vacuum (i : ℤ) : ℤ := if i < 0 then 1 else 0

@[simp] theorem eta_eq_one_of_particle {μ : YoungDiagram} {i : ℤ}
    (hi : particle μ i) : eta μ i = 1 := by simp [eta, hi]

@[simp] theorem eta_eq_zero_of_hole {μ : YoungDiagram} {i : ℤ}
    (hi : hole μ i) : eta μ i = 0 := by
  change ¬ particle μ i at hi
  simp [eta, hi]

theorem eta_eq_zero_or_one (μ : YoungDiagram) (i : ℤ) : eta μ i = 0 ∨ eta μ i = 1 := by
  by_cases hi : particle μ i
  · exact Or.inr (eta_eq_one_of_particle hi)
  · exact Or.inl (eta_eq_zero_of_hole hi)

/-- All particles lie strictly to the left of the first-row bound. -/
theorem particle_lt_rowLen_zero {μ : YoungDiagram} {i : ℤ}
    (hi : particle μ i) : i < (μ.rowLen 0 : ℤ) := by
  obtain ⟨r, rfl⟩ := hi
  have hanti := μ.rowLen_anti 0 r (Nat.zero_le r)
  dsimp [beta]
  omega

/-- Far to the left, every vacuum site is still a particle. -/
theorem particle_of_lt_neg_height {μ : YoungDiagram} {i : ℤ}
    (hi : i < -(μ.colLen 0 : ℤ)) : particle μ i := by
  let r : ℕ := (-i - 1).toNat
  have hnonneg : 0 ≤ -i - 1 := by
    have hH : (0 : ℤ) ≤ (μ.colLen 0 : ℤ) := by positivity
    omega
  have hr : (r : ℤ) = -i - 1 := Int.toNat_of_nonneg hnonneg
  have hheight : μ.colLen 0 ≤ r := by
    have hle : (μ.colLen 0 : ℤ) ≤ (r : ℤ) := by rw [hr]; omega
    exact_mod_cast hle
  refine ⟨r, ?_⟩
  rw [beta_eq_vacuum μ hheight]
  omega

/-- The Maya configuration equals vacuum to the right of the diagram. -/
theorem eta_eq_vacuum_of_rowLen_zero_le {μ : YoungDiagram} {i : ℤ}
    (hi : (μ.rowLen 0 : ℤ) ≤ i) : eta μ i = vacuum i := by
  have hh : hole μ i := by
    intro hp
    have := particle_lt_rowLen_zero hp
    omega
  have hi0 : ¬ i < 0 := by
    have : (0 : ℤ) ≤ (μ.rowLen 0 : ℤ) := by positivity
    omega
  rw [eta_eq_zero_of_hole hh]
  simp [vacuum, hi0]

/-- The Maya configuration equals vacuum far to the left of the diagram. -/
theorem eta_eq_vacuum_of_lt_neg_height {μ : YoungDiagram} {i : ℤ}
    (hi : i < -(μ.colLen 0 : ℤ)) : eta μ i = vacuum i := by
  have hp := particle_of_lt_neg_height hi
  have hi0 : i < 0 := by
    have : (0 : ℤ) ≤ (μ.colLen 0 : ℤ) := by positivity
    omega
  rw [eta_eq_one_of_particle hp]
  simp [vacuum, hi0]

/-- Hooks of actual cells have positive length. -/
theorem hookLength_pos (μ : YoungDiagram) {r c : ℕ} (hrc : (r, c) ∈ μ) :
    0 < hookLength μ r c := by
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  dsimp [hookLength]
  omega

/-- A cell has hook length one exactly when it is simultaneously at the end of
its row and its column (a removable corner). -/
theorem hookLength_eq_one_iff (μ : YoungDiagram) {r c : ℕ} (hrc : (r, c) ∈ μ) :
    hookLength μ r c = 1 ↔ μ.rowLen r = c + 1 ∧ μ.colLen c = r + 1 := by
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  dsimp [hookLength]
  omega

theorem log_toNat_sub_of_lt {i j : ℤ} (hij : j < i) :
    Real.log (((i - j).toNat : ℕ) : ℝ) = Real.log ((i : ℝ) - (j : ℝ)) := by
  have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr hij.le)
  congr 1
  exact_mod_cast hcast

/-- Exact finite real logarithmic hook energy in Maya coordinates. -/
theorem sum_log_hookLength_eq_mayaBox (μ : YoungDiagram) :
    (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2)) =
      ∑ i ∈ siteBox μ.card, ∑ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j then
          Real.log ((i : ℝ) - (j : ℝ)) else 0 := by
  rw [sum_cells_eq_mayaBox μ (fun h => Real.log h)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j < i ∧ particle μ i ∧ hole μ j
  · rw [if_pos h, if_pos h]
    exact log_toNat_sub_of_lt h.1
  · rw [if_neg h, if_neg h]

/-- The same logarithmic hook energy, written with binary Maya indicators. -/
theorem sum_log_hookLength_eq_etaBox (μ : YoungDiagram) :
    (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2)) =
      ∑ i ∈ siteBox μ.card, ∑ j ∈ siteBox μ.card,
        if j < i then
          Real.log ((i : ℝ) - (j : ℝ)) * (eta μ i : ℝ) * (1 - (eta μ j : ℝ))
        else 0 := by
  rw [sum_log_hookLength_eq_mayaBox]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : j < i
  · by_cases hp : particle μ i <;> by_cases hj : particle μ j <;>
      simp [hij, hp, hj, eta, hole]
  · simp [hij]

/-- The particles in a finite site box. -/
noncomputable def particleFinset (μ : YoungDiagram) (N : ℕ) : Finset ℤ := by
  classical
  exact (siteBox N).filter (particle μ)

/-- The negative (vacuum-particle) sites in a finite site box. -/
noncomputable def vacuumSites (N : ℕ) : Finset ℤ := by
  classical
  exact (siteBox N).filter fun i => i < 0

/-- At radius `μ.card`, particles are enumerated by the first `μ.card` beta
numbers.  Later rows contribute only vacuum particles outside the box. -/
theorem particleFinset_card_eq_image (μ : YoungDiagram) :
    particleFinset μ μ.card = (Finset.range μ.card).image (beta μ) := by
  classical
  ext i
  simp only [particleFinset, Finset.mem_filter, siteBox, Finset.mem_Icc,
    particle, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, r, hr⟩
    refine ⟨r, ?_, hr⟩
    by_contra! hnr
    have hheight : μ.colLen 0 ≤ r := (colLen_le_card μ 0).trans hnr
    rw [beta_eq_vacuum μ hheight] at hr
    omega
  · rintro ⟨r, hr, rfl⟩
    have hrl := rowLen_le_card μ 0
    have hanti := μ.rowLen_anti 0 r (Nat.zero_le r)
    have hnonneg : 0 ≤ μ.rowLen r := Nat.zero_le _
    refine ⟨⟨?_, ?_⟩, r, rfl⟩ <;> dsimp [beta] <;> omega

/-- At radius `N`, vacuum particles are enumerated by the first `N` vacuum
beta numbers. -/
theorem vacuumSites_eq_image (N : ℕ) :
    vacuumSites N = (Finset.range N).image (fun r : ℕ => -(r : ℤ) - 1) := by
  classical
  ext i
  simp only [vacuumSites, Finset.mem_filter, siteBox, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hi⟩
    let r : ℕ := (-i - 1).toNat
    have hnonneg : 0 ≤ -i - 1 := by omega
    have hr : (r : ℤ) = -i - 1 := Int.toNat_of_nonneg hnonneg
    refine ⟨r, ?_, ?_⟩
    · have hrN : (r : ℤ) < (N : ℤ) := by omega
      exact_mod_cast hrN
    · omega
  · rintro ⟨r, hr, rfl⟩
    have hrN : (r : ℤ) < (N : ℤ) := by exact_mod_cast hr
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Away from the radius-`μ.card` box, the Maya configuration is vacuum. -/
theorem eta_eq_vacuum_of_notMem_siteBox_card {μ : YoungDiagram} {i : ℤ}
    (hi : i ∉ siteBox μ.card) : eta μ i = vacuum i := by
  by_cases hlo : -(μ.card : ℤ) ≤ i
  · have hhi : (μ.card : ℤ) < i := by
      by_contra! hle
      exact hi (by simp [siteBox, hlo, hle])
    apply eta_eq_vacuum_of_rowLen_zero_le
    have := rowLen_le_card μ 0
    omega
  · apply eta_eq_vacuum_of_lt_neg_height
    have := colLen_le_card μ 0
    omega

/-- Reindex any weighted finite Maya-minus-vacuum sum by rows. -/
theorem sum_eta_sub_vacuum_eq_rows (μ : YoungDiagram) (w : ℤ → ℝ) :
    (∑ i ∈ siteBox μ.card, w i * ((eta μ i : ℝ) - (vacuum i : ℝ))) =
      ∑ r ∈ Finset.range μ.card,
        (w (beta μ r) - w (-(r : ℤ) - 1)) := by
  classical
  have hleft :
      (∑ i ∈ siteBox μ.card, w i * ((eta μ i : ℝ) - (vacuum i : ℝ))) =
        (∑ i ∈ particleFinset μ μ.card, w i) - ∑ i ∈ vacuumSites μ.card, w i := by
    simp only [particleFinset, vacuumSites, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : particle μ i <;> by_cases hv : i < 0 <;>
      simp [eta, vacuum, hp, hv]
  rw [hleft, particleFinset_card_eq_image, vacuumSites_eq_image]
  rw [Finset.sum_image (fun r _ s _ h => (beta_strictAnti μ).injective h)]
  rw [Finset.sum_image (fun r _ s _ h => by omega)]
  exact (Finset.sum_sub_distrib _ _).symm

/-- The finite Maya configuration has zero net charge. -/
theorem maya_netCharge_etaBox (μ : YoungDiagram) :
    (∑ i ∈ siteBox μ.card, ((eta μ i : ℝ) - (vacuum i : ℝ))) = 0 := by
  simpa using sum_eta_sub_vacuum_eq_rows μ (fun _ => 1)

/-- The paper's exact size formula, as an actual finite sum over integer sites. -/
theorem maya_size_etaBox (μ : YoungDiagram) :
    (∑ i ∈ siteBox μ.card,
      ((i : ℝ) + 1 / 2) * ((eta μ i : ℝ) - (vacuum i : ℝ))) = (μ.card : ℝ) := by
  rw [sum_eta_sub_vacuum_eq_rows]
  have hsize := maya_size_weighted μ
  rw [hsize]
  have hsub : Finset.range (μ.colLen 0) ⊆ Finset.range μ.card :=
    Finset.range_subset_range.mpr (colLen_le_card μ 0)
  symm
  apply Finset.sum_subset hsub
  intro r hrCard hrHeight
  simp only [Finset.mem_range, not_lt] at hrHeight
  rw [beta_eq_vacuum μ hrHeight]
  ring

end LargestTypicalDegrees
