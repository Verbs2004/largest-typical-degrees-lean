/-
The column coordinate `gamma` enumerates all holes of a Maya diagram.

The cutoff argument is the same one used for the cell/inversion bijection in
`Maya.lean`, but no particle to the right of the hole is needed.
-/
import RowHookProduct

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- A beta coordinate and a gamma coordinate can never coincide. -/
theorem beta_ne_gamma (μ : YoungDiagram) (r c : ℕ) : beta μ r ≠ gamma μ c := by
  intro h
  by_cases hr : r < μ.colLen c
  · have hmem : (r, c) ∈ μ := μ.mem_iff_lt_colLen.mpr hr
    have hc : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hmem
    dsimp [beta, gamma] at h
    omega
  · have hle : μ.rowLen r ≤ c := by
      by_contra! hc
      exact hr (μ.mem_iff_lt_colLen.mp (μ.mem_iff_lt_rowLen.mpr hc))
    dsimp [beta, gamma] at h
    omega

/-- Every gamma coordinate is a hole. -/
theorem hole_gamma (μ : YoungDiagram) (c : ℕ) : hole μ (gamma μ c) := by
  rintro ⟨r, hr⟩
  exact beta_ne_gamma μ r c hr

/-- Every hole occurs as a column gamma coordinate. -/
theorem exists_gamma_of_hole (μ : YoungDiagram) {j : ℤ} (hj : hole μ j) :
    ∃ c : ℕ, gamma μ c = j := by
  let s := cutoff μ j
  have hs : beta μ s < j := beta_cutoff_lt μ j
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
      exact lt_irrefl _ ((hiff (μ.colLen c)).mpr hlt)
    have hright : ¬ s < μ.colLen c := by
      intro hlt
      exact lt_irrefl _ ((hiff s).mp hlt)
    omega
  refine ⟨c, ?_⟩
  dsimp [gamma]
  rw [hcol]
  omega

/-- Hole membership has an exact column-coordinate characterization. -/
theorem hole_iff_exists_gamma (μ : YoungDiagram) (j : ℤ) :
    hole μ j ↔ ∃ c : ℕ, gamma μ c = j := by
  constructor
  · exact exists_gamma_of_hole μ
  · rintro ⟨c, rfl⟩
    exact hole_gamma μ c

/-- The first absent diagonal cell. -/
noncomputable def durfeeSize (μ : YoungDiagram) : ℕ :=
  Nat.find (show ∃ r : ℕ, (r, r) ∉ μ by
    refine ⟨μ.card, ?_⟩
    have hz : μ.rowLen μ.card = 0 :=
      rowLen_eq_zero_of_ge_height μ (colLen_le_card μ 0)
    rw [μ.mem_iff_lt_rowLen, hz]
    omega)

@[simp] theorem notMem_durfeeSize (μ : YoungDiagram) :
    (durfeeSize μ, durfeeSize μ) ∉ μ := by
  unfold durfeeSize
  exact Nat.find_spec (p := fun r : ℕ => (r, r) ∉ μ) _

theorem mem_diag_of_lt_durfeeSize {μ : YoungDiagram} {i : ℕ}
    (hi : i < durfeeSize μ) : (i, i) ∈ μ := by
  by_contra hiμ
  exact Nat.find_min _ hi hiμ

theorem notMem_diag_of_durfeeSize_le {μ : YoungDiagram} {i : ℕ}
    (hi : durfeeSize μ ≤ i) : (i, i) ∉ μ := by
  intro hiμ
  exact notMem_durfeeSize μ (μ.up_left_mem hi hi hiμ)

@[simp] theorem mem_diag_iff_lt_durfeeSize (μ : YoungDiagram) (i : ℕ) :
    (i, i) ∈ μ ↔ i < durfeeSize μ := by
  constructor
  · intro hi
    by_contra! h
    exact notMem_diag_of_durfeeSize_le h hi
  · exact mem_diag_of_lt_durfeeSize

/-- The Frobenius arm at a row index, extended by zero off the Durfee square. -/
def frobeniusArm (μ : YoungDiagram) (i : ℕ) : ℕ := (beta μ i).toNat

/-- The Frobenius leg at a column index, extended by zero off the Durfee square. -/
def frobeniusLeg (μ : YoungDiagram) (i : ℕ) : ℕ := (-gamma μ i - 1).toNat

theorem beta_nonneg_of_lt_durfeeSize {μ : YoungDiagram} {i : ℕ}
    (hi : i < durfeeSize μ) : 0 ≤ beta μ i := by
  have hm := mem_diag_of_lt_durfeeSize hi
  rw [μ.mem_iff_lt_rowLen] at hm
  dsimp [beta]
  omega

theorem gamma_neg_of_lt_durfeeSize {μ : YoungDiagram} {i : ℕ}
    (hi : i < durfeeSize μ) : gamma μ i < 0 := by
  have hm := mem_diag_of_lt_durfeeSize hi
  rw [μ.mem_iff_lt_colLen] at hm
  dsimp [gamma]
  omega

theorem beta_neg_of_durfeeSize_le {μ : YoungDiagram} {i : ℕ}
    (hi : durfeeSize μ ≤ i) : beta μ i < 0 := by
  have hm := notMem_diag_of_durfeeSize_le hi
  rw [μ.mem_iff_lt_rowLen] at hm
  dsimp [beta]
  omega

theorem beta_eq_frobeniusArm_of_lt {μ : YoungDiagram} {i : ℕ}
    (hi : i < durfeeSize μ) : beta μ i = (frobeniusArm μ i : ℤ) := by
  exact (Int.toNat_of_nonneg (beta_nonneg_of_lt_durfeeSize hi)).symm

theorem gamma_eq_neg_frobeniusLeg_sub_one_of_lt {μ : YoungDiagram} {i : ℕ}
    (hi : i < durfeeSize μ) : gamma μ i = -(frobeniusLeg μ i : ℤ) - 1 := by
  have hnonneg : 0 ≤ -gamma μ i - 1 := by
    have := gamma_neg_of_lt_durfeeSize hi
    omega
  have h := Int.toNat_of_nonneg hnonneg
  dsimp only [frobeniusLeg]
  omega

theorem frobeniusArm_strictAnti {μ : YoungDiagram} {i j : ℕ}
    (hij : i < j) (hjd : j < durfeeSize μ) :
    frobeniusArm μ j < frobeniusArm μ i := by
  have hid : i < durfeeSize μ := lt_trans hij hjd
  have h := beta_strictAnti μ hij
  rw [beta_eq_frobeniusArm_of_lt hid, beta_eq_frobeniusArm_of_lt hjd] at h
  exact_mod_cast h

theorem frobeniusLeg_strictAnti {μ : YoungDiagram} {i j : ℕ}
    (hij : i < j) (hjd : j < durfeeSize μ) :
    frobeniusLeg μ j < frobeniusLeg μ i := by
  have hid : i < durfeeSize μ := lt_trans hij hjd
  have h := gamma_strictMono μ hij
  rw [gamma_eq_neg_frobeniusLeg_sub_one_of_lt hid,
    gamma_eq_neg_frobeniusLeg_sub_one_of_lt hjd] at h
  omega

@[simp] theorem durfeeSize_transpose (μ : YoungDiagram) :
    durfeeSize μ.transpose = durfeeSize μ := by
  apply le_antisymm
  · by_contra! h
    have hm : (durfeeSize μ, durfeeSize μ) ∈ μ.transpose :=
      mem_diag_of_lt_durfeeSize h
    have hm' := YoungDiagram.mem_transpose.mp hm
    exact notMem_durfeeSize μ hm'
  · by_contra! h
    have hm := mem_diag_of_lt_durfeeSize (μ := μ) h
    have hm' : (durfeeSize μ.transpose, durfeeSize μ.transpose) ∈ μ.transpose := by
      exact YoungDiagram.mem_transpose.mpr (by simpa using hm)
    exact notMem_durfeeSize μ.transpose hm'

@[simp] theorem frobeniusArm_transpose (μ : YoungDiagram) (i : ℕ) :
    frobeniusArm μ.transpose i = frobeniusLeg μ i := by
  simp only [frobeniusArm, frobeniusLeg, beta, gamma, μ.rowLen_transpose]
  congr 2 <;> omega

@[simp] theorem frobeniusLeg_transpose (μ : YoungDiagram) (i : ℕ) :
    frobeniusLeg μ.transpose i = frobeniusArm μ i := by
  rw [← frobeniusArm_transpose, YoungDiagram.transpose_transpose]

@[simp] theorem hookLength_transpose (μ : YoungDiagram) (r c : ℕ) :
    hookLength μ.transpose r c = hookLength μ c r := by
  simp only [hookLength, μ.rowLen_transpose, μ.colLen_transpose]
  omega

end LargestTypicalDegrees
