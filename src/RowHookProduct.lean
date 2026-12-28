import Maya

/-!
# Row hook products in Frobenius form

For a fixed row, hook lengths are the integers in an initial interval with the
differences to lower-row beta numbers deleted.  This gives a division-free
version of the classical row form of the hook-length product.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- Shifted row length `λᵣ + k - r - 1`, for zero-based rows. -/
def shiftedRow (μ : YoungDiagram) (k r : ℕ) : ℕ :=
  μ.rowLen r + (k - r - 1)

/-- The positive difference of two shifted row lengths, for `r < s`. -/
def rowDifference (μ : YoungDiagram) (r s : ℕ) : ℕ :=
  (μ.rowLen r - μ.rowLen s) + (s - r)

@[simp] theorem shiftedRow_cast {μ : YoungDiagram} {k r : ℕ} (hr : r < k) :
    (shiftedRow μ k r : ℤ) = beta μ r + (k : ℤ) := by
  have hkr : ((k - r - 1 : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - r), Nat.cast_sub hr.le]
    simp
  simp only [shiftedRow, beta, Nat.cast_add, hkr]
  ring

@[simp] theorem rowDifference_cast {μ : YoungDiagram} {r s : ℕ} (hrs : r < s) :
    (rowDifference μ r s : ℤ) = beta μ r - beta μ s := by
  have hrows : μ.rowLen s ≤ μ.rowLen r := μ.rowLen_anti r s hrs.le
  simp only [rowDifference, beta, Nat.cast_add, Nat.cast_sub hrows,
    Nat.cast_sub hrs.le]
  ring

theorem rowDifference_pos {μ : YoungDiagram} {r s : ℕ} (hrs : r < s) :
    0 < rowDifference μ r s := by
  have h := (beta_strictAnti μ) hrs
  have hc := rowDifference_cast (μ := μ) hrs
  exact_mod_cast (show (0 : ℤ) < (rowDifference μ r s : ℤ) by omega)

theorem rowDifference_injective_of_lt {μ : YoungDiagram} {r s t : ℕ}
    (hrs : r < s) (hrt : r < t) (hst : rowDifference μ r s = rowDifference μ r t) : s = t := by
  have hc := congrArg (fun n : ℕ => (n : ℤ)) hst
  rw [rowDifference_cast hrs, rowDifference_cast hrt] at hc
  have hβ : beta μ s = beta μ t := by omega
  exact (beta_strictAnti μ).injective hβ

/-- Hook lengths in one row are precisely the initial interval minus the
shifted differences to lower rows. -/
theorem rowHooks_eq_complement (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 ≤ k) (hr : r < k) :
    (Finset.range (μ.rowLen r)).image (hookLength μ r) =
      (Finset.Icc 1 (shiftedRow μ k r)) \
        ((Finset.Ico (r + 1) k).image (rowDifference μ r)) := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
    rw [Finset.mem_range] at hc
    have hrc : (r, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr hc
    have hpos := hookLength_pos μ hrc
    have hcol : μ.colLen c ≤ k := by
      exact (μ.colLen_anti 0 c (Nat.zero_le c)).trans hk
    have hupper : hookLength μ r c ≤ shiftedRow μ k r := by
      have hrcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
      simp only [hookLength, shiftedRow]
      omega
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hupper⟩, ?_⟩
    intro hex
    rcases Finset.mem_image.mp hex with ⟨s, hs, hsd⟩
    rw [Finset.mem_Ico] at hs
    have hrs : r < s := by omega
    have hcast : (rowDifference μ r s : ℤ) = (hookLength μ r c : ℤ) := by
      exact_mod_cast hsd
    rw [rowDifference_cast hrs, hookLength_eq_pairDistance μ hrc] at hcast
    have hcell := cellPair_mem μ hrc
    have hp : particle μ (gamma μ c) := by
      refine ⟨s, ?_⟩
      dsimp [cellPair] at hcast
      omega
    exact hcell.2.2 hp
  · intro hd
    rcases Finset.mem_sdiff.mp hd with ⟨hdI, hnot⟩
    rw [Finset.mem_Icc] at hdI
    let j : ℤ := beta μ r - (d : ℤ)
    have hjlt : j < beta μ r := by
      dsimp [j]
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdI.1
      omega
    have hjlow : -(k : ℤ) ≤ j := by
      have hdu : (d : ℤ) ≤ (shiftedRow μ k r : ℤ) := by exact_mod_cast hdI.2
      rw [shiftedRow_cast hr] at hdu
      dsimp [j]
      omega
    by_cases hp : particle μ j
    · rcases hp with ⟨s, hs⟩
      have hrs : r < s := by
        by_contra! hsr
        have hle := (beta_strictAnti μ).antitone hsr
        rw [hs] at hle
        exact (not_le_of_gt hjlt) hle
      have hsk : s < k := by
        by_contra! hks
        have hle := (beta_strictAnti μ).antitone hks
        rw [beta_eq_vacuum μ hk, hs] at hle
        omega
      exfalso
      apply hnot
      apply Finset.mem_image.mpr
      refine ⟨s, Finset.mem_Ico.mpr ⟨by omega, hsk⟩, ?_⟩
      apply Int.ofNat.inj
      change (rowDifference μ r s : ℤ) = (d : ℤ)
      rw [rowDifference_cast hrs]
      dsimp [j] at hs
      rw [hs]
      ring
    · have hpair : ((beta μ r, j) : ℤ × ℤ) ∈
          {p : ℤ × ℤ | p.2 < p.1 ∧ particle μ p.1 ∧ hole μ p.2} := by
        exact ⟨hjlt, ⟨r, rfl⟩, hp⟩
      let p : MayaPair μ := ⟨(beta μ r, j), hpair⟩
      obtain ⟨rc, hrc⟩ := cellToMayaPair_surjective μ p
      have hpval : cellPair μ rc.1 = (beta μ r, j) := congrArg Subtype.val hrc
      have hfst := congrArg Prod.fst hpval
      have hsnd := congrArg Prod.snd hpval
      have hrow : rc.1.1 = r := by
        apply (beta_strictAnti μ).injective
        exact hfst
      change gamma μ rc.1.2 = j at hsnd
      apply Finset.mem_image.mpr
      refine ⟨rc.1.2, ?_, ?_⟩
      · rw [Finset.mem_range, ← hrow]
        exact μ.mem_iff_lt_rowLen.mp rc.2
      · have hh := hookLength_eq_pairDistance μ rc.2
        rw [hrow] at hh
        apply Int.ofNat.inj
        change (hookLength μ r rc.1.2 : ℤ) = (d : ℤ)
        rw [hh]
        change beta μ r - gamma μ rc.1.2 = (d : ℤ)
        rw [hsnd]
        dsimp [j, p] at *
        simp

/-- Hook lengths are injective on any fixed row. -/
theorem hookLength_injOn_row (μ : YoungDiagram) (r : ℕ) :
    Set.InjOn (hookLength μ r) ↑(Finset.range (μ.rowLen r)) := by
  intro c hc d hd hcd
  rw [Finset.coe_range, Set.mem_Iio] at hc hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hg := gamma_strictMono μ hlt
    have hcc : (r, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr hc
    have hdc : (r, d) ∈ μ := μ.mem_iff_lt_rowLen.mpr hd
    have hc' := hookLength_eq_pairDistance μ hcc
    have hd' := hookLength_eq_pairDistance μ hdc
    have heq := congrArg (fun n : ℕ => (n : ℤ)) hcd
    rw [hc', hd'] at heq
    dsimp [cellPair] at heq hg
    omega
  · have hg := gamma_strictMono μ hgt
    have hcc : (r, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr hc
    have hdc : (r, d) ∈ μ := μ.mem_iff_lt_rowLen.mpr hd
    have hc' := hookLength_eq_pairDistance μ hcc
    have hd' := hookLength_eq_pairDistance μ hdc
    have heq := congrArg (fun n : ℕ => (n : ℤ)) hcd
    rw [hc', hd'] at heq
    dsimp [cellPair] at heq hg
    omega

/-- The lower-row shifted differences are injective on the lower-row interval. -/
theorem rowDifference_injOn (μ : YoungDiagram) (r k : ℕ) :
    Set.InjOn (rowDifference μ r) ↑(Finset.Ico (r + 1) k) := by
  intro s hs t ht hst
  rw [Finset.coe_Ico, Set.mem_Ico] at hs ht
  exact rowDifference_injective_of_lt (by omega) (by omega) hst

/-- The shifted lower-row differences lie in the corresponding initial interval. -/
theorem rowDifferences_subset (μ : YoungDiagram) {k r : ℕ} (hr : r < k) :
    ((Finset.Ico (r + 1) k).image (rowDifference μ r)) ⊆
      Finset.Icc 1 (shiftedRow μ k r) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
  rw [Finset.mem_Ico] at hs
  have hrs : r < s := by omega
  have hrows : μ.rowLen s ≤ μ.rowLen r := μ.rowLen_anti r s hrs.le
  rw [Finset.mem_Icc]
  refine ⟨rowDifference_pos hrs, ?_⟩
  simp only [rowDifference, shiftedRow]
  omega

/-- Division-free row form of the hook product. -/
theorem rowHooks_mul_rowDifferences (μ : YoungDiagram) {k r : ℕ}
    (hk : μ.colLen 0 ≤ k) (hr : r < k) :
    (∏ c ∈ Finset.range (μ.rowLen r), hookLength μ r c) *
        (∏ s ∈ Finset.Ico (r + 1) k, rowDifference μ r s) =
      Nat.factorial (shiftedRow μ k r) := by
  have hset := rowHooks_eq_complement μ hk hr
  have hprod := Finset.prod_sdiff (f := fun d : ℕ => d) (rowDifferences_subset μ hr)
  rw [← hset] at hprod
  rw [Finset.prod_image (hookLength_injOn_row μ r),
    Finset.prod_image (rowDifference_injOn μ r k)] at hprod
  have hfact : (∏ d ∈ Finset.Icc 1 (shiftedRow μ k r), d) = Nat.factorial (shiftedRow μ k r) := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    simpa using Finset.prod_Ico_id_eq_factorial (shiftedRow μ k r)
  rw [hfact] at hprod
  exact hprod

/-- Product of all hook lengths in a Young diagram. -/
def hookProduct (μ : YoungDiagram) : ℕ :=
  ∏ rc ∈ μ.cells, hookLength μ rc.1 rc.2

/-- The diagram hook product is the product of its row hook products. -/
theorem hookProduct_eq_prod_rows (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    hookProduct μ = ∏ r ∈ Finset.range k,
      ∏ c ∈ Finset.range (μ.rowLen r), hookLength μ r c := by
  have H : ∀ rc ∈ μ.cells, rc.1 ∈ Finset.range k := by
    intro rc hrc
    have hcol : rc.1 < μ.colLen rc.2 := μ.mem_iff_lt_colLen.mp hrc
    have hanti := μ.colLen_anti 0 rc.2 (Nat.zero_le _)
    rw [Finset.mem_range]
    omega
  rw [hookProduct, ← Finset.prod_fiberwise_of_maps_to H
    (fun rc => hookLength μ rc.1 rc.2)]
  apply Finset.prod_congr rfl
  intro r hr
  have hfiber : (μ.cells.filter fun rc => rc.1 = r) = μ.row r := by
    ext rc
    simp [YoungDiagram.mem_row_iff]
  rw [hfiber, μ.row_eq_prod, Finset.prod_product]
  simp

/-- **Frobenius row product, division-free form.**  The full hook product
times all shifted row differences is the product of shifted-row factorials. -/
theorem hookProduct_mul_rowDifferences (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    hookProduct μ *
        (∏ r ∈ Finset.range k, ∏ s ∈ Finset.Ico (r + 1) k, rowDifference μ r s) =
      ∏ r ∈ Finset.range k, Nat.factorial (shiftedRow μ k r) := by
  rw [hookProduct_eq_prod_rows μ hk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  exact rowHooks_mul_rowDifferences μ hk hr

end LargestTypicalDegrees
