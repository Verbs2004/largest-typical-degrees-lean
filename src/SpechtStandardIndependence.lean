import SpechtStandardTableaux

/-!
# Linear independence of standard polytabloids

A standard row tabloid is lexicographically largest, after reversing the labels
in each row and using colexicographic order on finite sets, in its column
orbit.  This gives a triangular coefficient argument for the standard
polytabloids.  No spanning or dimension assertion is made in this file.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The reversed-label row sets of a row tabloid, ordered lexicographically by
row and colexicographically within each row. -/
def rowTabloidKey {μ : YoungDiagram} (A : RowTabloid μ) :
    Lex (ℕ → Colex (Finset (Fin μ.card))) :=
  toLex fun r => toColex ((A.labels r).image Fin.rev)

@[simp] theorem rowTabloidKey_apply {μ : YoungDiagram} (A : RowTabloid μ) (r : ℕ) :
    ofLex (rowTabloidKey A) r = toColex ((A.labels r).image Fin.rev) := rfl

/-- Reversed-label row keys are faithful. -/
theorem rowTabloidKey_injective {μ : YoungDiagram} :
    Function.Injective (@rowTabloidKey μ) := by
  intro A B h
  apply SliceTabloid.ext
  funext r
  have hr := congrArg (fun k : Lex (ℕ → Colex (Finset (Fin μ.card))) =>
    ofColex (ofLex k r)) h
  exact Finset.image_injective Fin.rev_injective hr

/-- The cells in one row, ordered by column, with their entries under `T`. -/
def standardRowFill {μ : YoungDiagram} (T : StandardYoungTableau μ) (r : ℕ) :
    Fin (μ.rowLen r) ↪o Fin μ.card :=
  OrderEmbedding.ofStrictMono
    (fun c => T.entry ⟨(r, c.1), μ.mem_iff_lt_rowLen.mpr c.2⟩)
    (by
      intro a b hab
      apply lt_of_le_of_ne
      · exact T.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hab.le⟩)
      · intro he
        have hc := T.entry_injective he
        have hv := congrArg (fun x : μ.cells => x.1.2) hc
        exact (Fin.ne_of_lt hab) (Fin.ext hv))

/-- Membership in a row-label set is membership in the range of the row
filling. -/
theorem mem_standardRowFill_range {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (r : ℕ) (y : Fin μ.card) :
    y ∈ Set.range (standardRowFill T r) ↔ y ∈ sliceLabels μ Prod.fst (YoungTableau.ofStandard T) r := by
  constructor
  · rintro ⟨c, rfl⟩
    exact mem_sliceLabels.mpr ⟨⟨(r, c.1), μ.mem_iff_lt_rowLen.mpr c.2⟩, rfl, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_sliceLabels.mp hy
    let c : Fin (μ.rowLen r) := ⟨x.1.2, by
      rw [← hx]
      exact μ.mem_iff_lt_rowLen.mp x.2⟩
    refine ⟨c, ?_⟩
    apply congrArg T.entry
    apply Subtype.ext
    apply Prod.ext
    · exact hx.symm
    · rfl

/-- A standard tableau is determined by its row tabloid. -/
theorem standard_eq_of_rowTabloid_eq {μ : YoungDiagram} {T S : StandardYoungTableau μ}
    (h : rowTabloidOf (YoungTableau.ofStandard T) =
      rowTabloidOf (YoungTableau.ofStandard S)) : T = S := by
  apply StandardYoungTableau.ext
  funext x
  let r := x.1.1
  have hr : sliceLabels μ Prod.fst (YoungTableau.ofStandard T) r =
      sliceLabels μ Prod.fst (YoungTableau.ofStandard S) r := by
    exact congrArg (fun A : RowTabloid μ => A.labels r) h
  have hrange : Set.range (standardRowFill T r) = Set.range (standardRowFill S r) := by
    ext y
    rw [mem_standardRowFill_range, mem_standardRowFill_range, hr]
  have he := OrderEmbedding.range_eq_iff.mp hrange
  let c : Fin (μ.rowLen r) := ⟨x.1.2, μ.mem_iff_lt_rowLen.mp x.2⟩
  have hc := DFunLike.congr_fun he c
  exact hc

/-- If a column permutation fixes the column tabloid, then it preserves the
column of every individual entry. -/
theorem column_eq_of_entry_eq_smul_entry {μ : YoungDiagram} {T : YoungTableau μ}
    {σ : Sym μ.card} (hσ : σ ∈ columnStabilizer T) (x y : μ.cells)
    (h : σ (T.entry x) = T.entry y) : x.1.2 = y.1.2 := by
  have hc : σ • columnTabloidOf T = columnTabloidOf T := hσ
  have hx : T.entry x ∈ sliceLabels μ Prod.snd T x.1.2 :=
    mem_sliceLabels.mpr ⟨x, rfl, rfl⟩
  have him : σ (T.entry x) ∈ (σ • columnTabloidOf T).labels x.1.2 := by
    change σ (T.entry x) ∈ (sliceLabels μ Prod.snd T x.1.2).image σ
    exact Finset.mem_image.mpr ⟨T.entry x, hx, rfl⟩
  rw [hc, h] at him
  obtain ⟨z, hz, hzy⟩ := mem_sliceLabels.mp him
  have hy : z = y := T.bijective.1 (hzy.trans rfl)
  subst z
  exact hz.symm

/-- Column tabloids are unchanged by a permutation in the column stabilizer. -/
theorem columnTabloid_smul_of_mem {μ : YoungDiagram} {T : YoungTableau μ}
    {σ : Sym μ.card} (hσ : σ ∈ columnStabilizer T) :
    columnTabloidOf (σ • T) = columnTabloidOf T := by
  rw [columnTabloidOf_smul]
  exact hσ

/-- A standard row tabloid majorizes every member of its column orbit in the
reversed-label lexicographic order. -/
theorem standard_column_orbit_key_le {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (σ : columnStabilizer (YoungTableau.ofStandard T)) :
    rowTabloidKey (rowTabloidOf (σ.1 • YoungTableau.ofStandard T)) ≤
      rowTabloidKey (rowTabloidOf (YoungTableau.ofStandard T)) := by
  apply le_of_not_gt
  intro hlt
  change Pi.Lex (· < ·) (· < ·)
    (fun r => toColex (((rowTabloidOf (YoungTableau.ofStandard T)).labels r).image Fin.rev))
    (fun r => toColex (((rowTabloidOf (σ.1 • YoungTableau.ofStandard T)).labels r).image Fin.rev)) at hlt
  obtain ⟨r, hr, hrow⟩ := hlt
  obtain ⟨u, huB, huA, hu⟩ :=
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp hrow
  obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp huB
  change a ∈ sliceLabels μ Prod.fst (σ.1 • YoungTableau.ofStandard T) r at haB
  have haA : a ∉ sliceLabels μ Prod.fst (YoungTableau.ofStandard T) r := by
    intro ha
    exact huA (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hmin : ∀ b ∈ sliceLabels μ Prod.fst (YoungTableau.ofStandard T) r,
      b ∉ sliceLabels μ Prod.fst (σ.1 • YoungTableau.ofStandard T) r → a < b := by
    intro b hbA hbB
    have hbrevA : b.rev ∈ ((rowTabloidOf (YoungTableau.ofStandard T)).labels r).image Fin.rev :=
      Finset.mem_image.mpr ⟨b, hbA, rfl⟩
    have hbrevB : b.rev ∉ ((rowTabloidOf (σ.1 • YoungTableau.ofStandard T)).labels r).image Fin.rev := by
      intro hb
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hb
      have hcb' : c = b := Fin.rev_injective hcb
      subst c
      exact hbB hc
    exact Fin.rev_lt_rev.mp (hu b.rev hbrevA hbrevB)
  have hprev (j : ℕ) (hj : j < r) :
      sliceLabels μ Prod.fst (YoungTableau.ofStandard T) j =
        sliceLabels μ Prod.fst (σ.1 • YoungTableau.ofStandard T) j := by
    have hh := congrArg ofColex (hr j hj)
    exact Finset.image_injective Fin.rev_injective hh
  obtain ⟨y, hyr, hya⟩ := mem_sliceLabels.mp haB
  let b := T.entry y
  have hba : σ.1 b = a := hya
  have hbA : b ∈ sliceLabels μ Prod.fst (YoungTableau.ofStandard T) r :=
    mem_sliceLabels.mpr ⟨y, hyr, rfl⟩
  have hyb : b ∈ sliceLabels μ Prod.snd (YoungTableau.ofStandard T) y.1.2 :=
    mem_sliceLabels.mpr ⟨y, rfl, rfl⟩
  have hcol : σ.1 • columnTabloidOf (YoungTableau.ofStandard T) =
      columnTabloidOf (YoungTableau.ofStandard T) := σ.property
  have him : σ.1 b ∈ (σ.1 • columnTabloidOf (YoungTableau.ofStandard T)).labels y.1.2 := by
    change σ.1 b ∈ (sliceLabels μ Prod.snd (YoungTableau.ofStandard T) y.1.2).image σ.1
    exact Finset.mem_image.mpr ⟨b, hyb, rfl⟩
  rw [hcol, hba] at him
  obtain ⟨z, hzcol, hza⟩ := mem_sliceLabels.mp him
  have hzr : z.1.1 ≠ r := by
    intro hz
    apply haA
    rw [← hz]
    exact mem_sliceLabels.mpr ⟨z, rfl, hza⟩
  have haBz : a ∉ sliceLabels μ Prod.fst (σ.1 • YoungTableau.ofStandard T) z.1.1 := by
    intro ha
    obtain ⟨w, hwrow, hwa⟩ := mem_sliceLabels.mp ha
    have hwy : w = y := (σ.1 • YoungTableau.ofStandard T).bijective.1 (hwa.trans hya.symm)
    apply hzr
    calc
      z.1.1 = w.1.1 := hwrow.symm
      _ = y.1.1 := congrArg (fun q : μ.cells => q.1.1) hwy
      _ = r := hyr
  have hznotlt : ¬ z.1.1 < r := by
    intro hz
    have heq := hprev z.1.1 hz
    apply haBz
    rw [← heq]
    exact mem_sliceLabels.mpr ⟨z, rfl, hza⟩
  have hyz : y ≤ z := Prod.mk_le_mk.mpr
    ⟨hyr.le.trans (Nat.le_of_not_gt hznotlt), hzcol.symm.le⟩
  have hb_le : b ≤ a := by
    change T.entry y ≤ a
    rw [← hza]
    exact T.monotone hyz
  have hb_ne : b ≠ a := by
    intro hb
    apply haA
    rwa [← hb]
  have hb_lt : b < a := lt_of_le_of_ne hb_le hb_ne
  have hbB : b ∈ sliceLabels μ Prod.fst (σ.1 • YoungTableau.ofStandard T) r := by
    by_contra hn
    exact (not_lt_of_ge hb_le) (hmin b hbA hn)
  obtain ⟨w, hwrow, hwb⟩ := mem_sliceLabels.mp hbB
  have hcolBT : columnTabloidOf (σ.1 • YoungTableau.ofStandard T) =
      columnTabloidOf (YoungTableau.ofStandard T) := columnTabloid_smul_of_mem σ.property
  have hbcolB : b ∈ sliceLabels μ Prod.snd (σ.1 • YoungTableau.ofStandard T) y.1.2 := by
    have heq := congrArg (fun A : ColumnTabloid μ => A.labels y.1.2) hcolBT
    change b ∈ (columnTabloidOf (σ.1 • YoungTableau.ofStandard T)).labels y.1.2
    rw [heq]
    exact hyb
  obtain ⟨v, hvcol, hvb⟩ := mem_sliceLabels.mp hbcolB
  have hvw : v = w := (σ.1 • YoungTableau.ofStandard T).bijective.1 (hvb.trans hwb.symm)
  have hwcol : w.1.2 = y.1.2 := by
    rw [← hvw]
    exact hvcol
  have hwy : w = y := by
    apply Subtype.ext
    apply Prod.ext
    · exact hwrow.trans hyr.symm
    · exact hwcol
  apply hb_ne
  calc
    b = (σ.1 • YoungTableau.ofStandard T).entry w := hwb.symm
    _ = (σ.1 • YoungTableau.ofStandard T).entry y := congrArg _ hwy
    _ = a := hya


/-- A standard tabloid occurring in another standard polytabloid has a smaller
key. -/
theorem rowTabloidKey_le_of_standard_coeff_ne_zero (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} {S T : StandardYoungTableau μ}
    (h : (standardPolytabloid 𝕜 S).coeff
      (rowTabloidOf (YoungTableau.ofStandard T)) ≠ 0) :
    rowTabloidKey (rowTabloidOf (YoungTableau.ofStandard T)) ≤
      rowTabloidKey (rowTabloidOf (YoungTableau.ofStandard S)) := by
  classical
  have hex : ∃ σ : columnStabilizer (YoungTableau.ofStandard S),
      σ.1 • rowTabloidOf (YoungTableau.ofStandard S) =
        rowTabloidOf (YoungTableau.ofStandard T) := by
    by_contra hn
    push Not at hn
    apply h
    simp only [standardPolytabloid, polytabloid, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro σ hσ
    exact if_neg (hn σ)
  obtain ⟨σ, hσ⟩ := hex
  rw [← hσ, ← rowTabloidOf_smul]
  exact standard_column_orbit_key_le S σ

/-- The standard polytabloids are linearly independent over every commutative
ring. -/
theorem standardPolytabloid_linearIndependent (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} : LinearIndependent 𝕜 (standardPolytabloid 𝕜 (μ := μ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  by_contra hgT
  let s := Finset.univ.filter fun S : StandardYoungTableau μ => g S ≠ 0
  have hs : s.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgT⟩⟩
  obtain ⟨S, hSs, hmax⟩ := s.exists_max_image
    (fun U => rowTabloidKey (rowTabloidOf (YoungTableau.ofStandard U))) hs
  have hc : ∑ U, g U * (standardPolytabloid 𝕜 U).coeff
      (rowTabloidOf (YoungTableau.ofStandard S)) = 0 := by
    have hh := congrArg
      (fun v : MonoidAlgebra 𝕜 (RowTabloid μ) =>
        v.coeff (rowTabloidOf (YoungTableau.ofStandard S))) hg
    simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hh
  rw [Finset.sum_eq_single S] at hc
  · have hself : (standardPolytabloid 𝕜 S).coeff
        (rowTabloidOf (YoungTableau.ofStandard S)) = 1 :=
      polytabloid_coeff_self 𝕜 (YoungTableau.ofStandard S)
    rw [hself, mul_one] at hc
    exact (Finset.mem_filter.mp hSs).2 hc
  · intro U hU hUS
    by_cases hgU : g U = 0
    · simp [hgU]
    · have hcoef : (standardPolytabloid 𝕜 U).coeff
          (rowTabloidOf (YoungTableau.ofStandard S)) = 0 := by
        by_contra hn
        have hle := rowTabloidKey_le_of_standard_coeff_ne_zero 𝕜 hn
        have hge := hmax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgU⟩)
        have hkey := le_antisymm hle hge
        have hrow := rowTabloidKey_injective hkey
        exact hUS (standard_eq_of_rowTabloid_eq hrow).symm
      simp [hcoef]
  · intro hS
    simp at hS

/-- The standard vectors in the Specht submodule are linearly independent. -/
theorem standardSpechtVector_linearIndependent (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} : LinearIndependent 𝕜 (standardSpechtVector 𝕜 (μ := μ)) := by
  apply LinearIndependent.of_comp (spechtSubmodule 𝕜 μ).subtype
  change LinearIndependent 𝕜 (standardPolytabloid 𝕜 (μ := μ))
  exact standardPolytabloid_linearIndependent 𝕜

/-- The standard-tableau count is a lower bound for the complex Specht
finrank. -/
theorem standardTableauCount_le_finrank_spechtSubmodule (μ : YoungDiagram) :
    StandardYoungTableau.count μ ≤ Module.finrank ℂ (spechtSubmodule ℂ μ) := by
  have h := (standardSpechtVector_linearIndependent ℂ (μ := μ)).fintype_card_le_finrank
  simpa only [StandardYoungTableau.count] using h


/-- Standard polytabloids form a basis of their own span.  The span is not
asserted to be the whole Specht submodule. -/
noncomputable def standardPolytabloidSpanBasis (𝕜 : Type*) [CommRing 𝕜]
    {μ : YoungDiagram} : Module.Basis (StandardYoungTableau μ) 𝕜
      (Submodule.span 𝕜 (Set.range (standardPolytabloid 𝕜 (μ := μ)))) :=
  Module.Basis.span (standardPolytabloid_linearIndependent 𝕜)

/-- The standard-polytabloid span has exactly the standard-tableau dimension. -/
theorem finrank_standardPolytabloidSpan (μ : YoungDiagram) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (standardPolytabloid ℂ (μ := μ)))) =
      StandardYoungTableau.count μ := by
  exact Module.finrank_eq_card_basis (standardPolytabloidSpanBasis ℂ)

end

end LargestTypicalDegrees
