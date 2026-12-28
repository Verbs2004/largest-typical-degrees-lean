/-
Hook products in Durfee/Frobenius coordinates.

The hooks to the right of the Durfee square in row `i` are the integers in
`Icc 1 (arm i)` with the differences `arm i - arm j` (`i < j < d`) deleted.
The bottom half follows by transposition.  These are division-free identities.
-/
import MayaHoleEnumeration
import HookLengthFormula

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- Hooks in row `i` lying to the right of the Durfee square. -/
noncomputable def outerArmHooks (μ : YoungDiagram) (i : ℕ) : Finset ℕ :=
  (Finset.Ico (durfeeSize μ) (μ.rowLen i)).image (hookLength μ i)

/-- Differences of arms used to delete the non-outer hooks. -/
noncomputable def outerArmDifferences (μ : YoungDiagram) (i : ℕ) : Finset ℕ :=
  (Finset.Ico (i + 1) (durfeeSize μ)).image (fun j => frobeniusArm μ i - frobeniusArm μ j)

/-- Exact set of outer-arm hook lengths in one row. -/
theorem outerArmHooks_eq_complement (μ : YoungDiagram) {i : ℕ}
    (hi : i < durfeeSize μ) :
    outerArmHooks μ i =
      (Finset.Icc 1 (frobeniusArm μ i)) \ outerArmDifferences μ i := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
    rw [Finset.mem_Ico] at hc
    have hmem : (i, c) ∈ μ := μ.mem_iff_lt_rowLen.mpr hc.2
    have hpos := hookLength_pos μ hmem
    have hcc : μ.colLen c ≤ c := by
      by_contra! hcc
      have hdiag : (c, c) ∈ μ := μ.mem_iff_lt_colLen.mpr (by omega)
      exact notMem_diag_of_durfeeSize_le hc.1 hdiag
    have hgamma : 0 ≤ gamma μ c := by
      dsimp [gamma]
      omega
    have hh := hookLength_eq_pairDistance μ hmem
    dsimp [cellPair] at hh
    rw [beta_eq_frobeniusArm_of_lt hi] at hh
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, ?_⟩
    intro hdiff
    rcases Finset.mem_image.mp hdiff with ⟨j, hj, heq⟩
    rw [Finset.mem_Ico] at hj
    have hle : frobeniusArm μ j ≤ frobeniusArm μ i :=
      (frobeniusArm_strictAnti hj.1 hj.2).le
    have heqZ : ((frobeniusArm μ i - frobeniusArm μ j : ℕ) : ℤ) =
        (hookLength μ i c : ℤ) := by exact_mod_cast heq
    rw [Nat.cast_sub hle] at heqZ
    have hh' : (hookLength μ i c : ℤ) =
        (frobeniusArm μ i : ℤ) - gamma μ c := by
      exact hh
    have hbg' : (frobeniusArm μ j : ℤ) = gamma μ c := by
      omega
    exact beta_ne_gamma μ j c ((beta_eq_frobeniusArm_of_lt hj.2).trans hbg')
  · intro hd
    rcases Finset.mem_sdiff.mp hd with ⟨hdI, hdnot⟩
    rw [Finset.mem_Icc] at hdI
    let j : ℤ := (frobeniusArm μ i : ℤ) - (d : ℤ)
    have hj0 : 0 ≤ j := by dsimp [j]; omega
    have hjlt : j < beta μ i := by
      rw [beta_eq_frobeniusArm_of_lt hi]
      dsimp [j]
      omega
    have hjhole : hole μ j := by
      rintro ⟨r, hr⟩
      have hrnonneg : 0 ≤ beta μ r := by rw [hr]; exact hj0
      have hrd : r < durfeeSize μ := by
        by_contra! hrd
        have hneg := beta_neg_of_durfeeSize_le hrd
        omega
      rcases lt_trichotomy r i with hri | hri | hir
      · have hb := beta_strictAnti μ hri
        rw [hr, beta_eq_frobeniusArm_of_lt hi] at hb
        omega
      · subst r
        rw [hr] at hjlt
        exact lt_irrefl _ hjlt
      · apply hdnot
        apply Finset.mem_image.mpr
        refine ⟨r, Finset.mem_Ico.mpr ⟨by omega, hrd⟩, ?_⟩
        have hle : frobeniusArm μ r ≤ frobeniusArm μ i :=
          (frobeniusArm_strictAnti hir hrd).le
        apply Int.ofNat.inj
        change ((frobeniusArm μ i - frobeniusArm μ r : ℕ) : ℤ) = (d : ℤ)
        rw [Nat.cast_sub hle, ← beta_eq_frobeniusArm_of_lt hi,
          ← beta_eq_frobeniusArm_of_lt hrd, hr]
        have hbeta := beta_eq_frobeniusArm_of_lt hi
        dsimp [j]
        omega
    obtain ⟨c, hc⟩ := exists_gamma_of_hole μ hjhole
    have hcd : durfeeSize μ ≤ c := by
      by_contra! hcd
      have hneg := gamma_neg_of_lt_durfeeSize hcd
      rw [hc] at hneg
      omega
    let p : MayaPair μ := ⟨(beta μ i, j), hjlt, ⟨i, rfl⟩, hjhole⟩
    obtain ⟨rc, hrc⟩ := cellToMayaPair_surjective μ p
    have hpval : cellPair μ rc.1 = (beta μ i, j) := congrArg Subtype.val hrc
    have hfst := congrArg Prod.fst hpval
    have hsnd := congrArg Prod.snd hpval
    have hri : rc.1.1 = i := (beta_strictAnti μ).injective hfst
    have hcc : rc.1.2 = c := (gamma_strictMono μ).injective (hsnd.trans hc.symm)
    have hmem := rc.2
    change (rc.1.1, rc.1.2) ∈ μ at hmem
    rw [hri, hcc] at hmem
    change d ∈ (Finset.Ico (durfeeSize μ) (μ.rowLen i)).image (hookLength μ i)
    apply Finset.mem_image.mpr
    refine ⟨c, Finset.mem_Ico.mpr ⟨hcd, μ.mem_iff_lt_rowLen.mp hmem⟩, ?_⟩
    apply Int.ofNat.inj
    change (hookLength μ i c : ℤ) = (d : ℤ)
    rw [hookLength_eq_pairDistance μ hmem]
    dsimp [cellPair]
    rw [beta_eq_frobeniusArm_of_lt hi, hc]
    dsimp [j]
    ring

/-- Arm differences are injective on their interval. -/
theorem outerArmDifferences_injOn (μ : YoungDiagram) (i : ℕ) :
    Set.InjOn (fun j => frobeniusArm μ i - frobeniusArm μ j)
      ↑(Finset.Ico (i + 1) (durfeeSize μ)) := by
  intro j hj k hk heq
  rw [Finset.coe_Ico, Set.mem_Ico] at hj hk
  have hjl : frobeniusArm μ j ≤ frobeniusArm μ i :=
    (frobeniusArm_strictAnti (by omega) hj.2).le
  have hkl : frobeniusArm μ k ≤ frobeniusArm μ i :=
    (frobeniusArm_strictAnti (by omega) hk.2).le
  change frobeniusArm μ i - frobeniusArm μ j =
    frobeniusArm μ i - frobeniusArm μ k at heq
  have hval : frobeniusArm μ j = frobeniusArm μ k := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have hlt := frobeniusArm_strictAnti hjk hk.2
    omega
  · have hlt := frobeniusArm_strictAnti hkj hj.2
    omega

/-- Every arm difference lies in the initial interval of the first arm. -/
theorem outerArmDifferences_subset (μ : YoungDiagram) {i : ℕ}
    (hi : i < durfeeSize μ) :
    outerArmDifferences μ i ⊆ Finset.Icc 1 (frobeniusArm μ i) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
  rw [Finset.mem_Ico] at hj
  have hlt := frobeniusArm_strictAnti hj.1 hj.2
  rw [Finset.mem_Icc]
  omega

/-- **Outer-arm hook product.** -/
theorem outerArmHooks_mul_differences (μ : YoungDiagram) {i : ℕ}
    (hi : i < durfeeSize μ) :
    (∏ c ∈ Finset.Ico (durfeeSize μ) (μ.rowLen i), hookLength μ i c) *
        (∏ j ∈ Finset.Ico (i + 1) (durfeeSize μ),
          (frobeniusArm μ i - frobeniusArm μ j)) =
      Nat.factorial (frobeniusArm μ i) := by
  have hset := outerArmHooks_eq_complement μ hi
  have hprod := Finset.prod_sdiff (f := fun d : ℕ => d)
    (outerArmDifferences_subset μ hi)
  rw [← hset] at hprod
  have hhook : Set.InjOn (hookLength μ i)
      ↑(Finset.Ico (durfeeSize μ) (μ.rowLen i)) := by
    intro c hc d hd heq
    have hc' : c ∈ ↑(Finset.range (μ.rowLen i)) := by
      rw [Finset.coe_Ico, Set.mem_Ico] at hc
      exact Finset.mem_range.mpr hc.2
    have hd' : d ∈ ↑(Finset.range (μ.rowLen i)) := by
      rw [Finset.coe_Ico, Set.mem_Ico] at hd
      exact Finset.mem_range.mpr hd.2
    exact hookLength_injOn_row μ i hc' hd' heq
  have hdiff := outerArmDifferences_injOn μ i
  rw [outerArmHooks, outerArmDifferences, Finset.prod_image hhook,
    Finset.prod_image hdiff] at hprod
  have hfact : (∏ d ∈ Finset.Icc 1 (frobeniusArm μ i), d) =
      Nat.factorial (frobeniusArm μ i) := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    simpa using Finset.prod_Ico_id_eq_factorial (frobeniusArm μ i)
  rw [hfact] at hprod
  exact hprod

/-- The transpose form: outer-leg hook product. -/
theorem outerLegHooks_mul_differences (μ : YoungDiagram) {i : ℕ}
    (hi : i < durfeeSize μ) :
    (∏ r ∈ Finset.Ico (durfeeSize μ) (μ.colLen i), hookLength μ r i) *
        (∏ j ∈ Finset.Ico (i + 1) (durfeeSize μ),
          (frobeniusLeg μ i - frobeniusLeg μ j)) =
      Nat.factorial (frobeniusLeg μ i) := by
  have hi' : i < durfeeSize μ.transpose := by simpa using hi
  have h := outerArmHooks_mul_differences μ.transpose hi'
  simpa only [durfeeSize_transpose, μ.rowLen_transpose, hookLength_transpose,
    frobeniusArm_transpose] using h

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The full Durfee square as a finset of cells. -/
noncomputable def durfeeInnerCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (durfeeSize μ)) ×ˢ (Finset.range (durfeeSize μ))

/-- Cells to the right of the Durfee square. -/
noncomputable def outerArmCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter (fun rc => rc.1 < durfeeSize μ ∧ durfeeSize μ ≤ rc.2)

/-- Cells below the Durfee square. -/
noncomputable def outerLegCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter (fun rc => durfeeSize μ ≤ rc.1 ∧ rc.2 < durfeeSize μ)

lemma mem_durfeeInnerCells {μ : YoungDiagram} {r c : ℕ}
    (hr : r < durfeeSize μ) (hc : c < durfeeSize μ) : (r, c) ∈ μ := by
  rcases le_total r c with hrc | hcr
  · exact μ.up_left_mem hrc le_rfl (mem_diag_of_lt_durfeeSize hc)
  · exact μ.up_left_mem le_rfl hcr (mem_diag_of_lt_durfeeSize hr)

lemma hookLength_eq_frobenius_of_lt {μ : YoungDiagram} {r c : ℕ}
    (hr : r < durfeeSize μ) (hc : c < durfeeSize μ) :
    hookLength μ r c = frobeniusArm μ r + frobeniusLeg μ c + 1 := by
  have hmem := mem_durfeeInnerCells hr hc
  have h := hookLength_eq_pairDistance μ hmem
  dsimp [cellPair] at h
  rw [beta_eq_frobeniusArm_of_lt hr,
    gamma_eq_neg_frobeniusLeg_sub_one_of_lt hc] at h
  exact_mod_cast (show (hookLength μ r c : ℤ) =
    (frobeniusArm μ r : ℤ) + (frobeniusLeg μ c : ℤ) + 1 by omega)

lemma durfeeCells_partition (μ : YoungDiagram) :
    (durfeeInnerCells μ ∪ outerArmCells μ) ∪ outerLegCells μ = μ.cells := by
  ext ⟨r, c⟩
  simp only [durfeeInnerCells, outerArmCells, outerLegCells, Finset.mem_union,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ((⟨hr, hc⟩ | ⟨hmem, hr, hc⟩) | ⟨hmem, hr, hc⟩)
    · exact mem_durfeeInnerCells hr hc
    · exact hmem
    · exact hmem
  · intro hmem
    by_cases hr : r < durfeeSize μ
    · by_cases hc : c < durfeeSize μ
      · exact Or.inl (Or.inl ⟨hr, hc⟩)
      · exact Or.inl (Or.inr ⟨hmem, hr, by omega⟩)
    · by_cases hc : c < durfeeSize μ
      · exact Or.inr ⟨hmem, by omega, hc⟩
      · exact (notMem_durfeeSize μ (μ.up_left_mem (by omega) (by omega) hmem)).elim

lemma disjoint_durfeeInner_outerArm (μ : YoungDiagram) :
    Disjoint (durfeeInnerCells μ) (outerArmCells μ) := by
  rw [Finset.disjoint_left]
  rintro ⟨r, c⟩ hi ho
  simp only [durfeeInnerCells, Finset.mem_product, Finset.mem_range] at hi
  simp only [outerArmCells, Finset.mem_filter] at ho
  omega

lemma disjoint_durfeeInner_outerArm_outerLeg (μ : YoungDiagram) :
    Disjoint (durfeeInnerCells μ ∪ outerArmCells μ) (outerLegCells μ) := by
  rw [Finset.disjoint_left]
  rintro ⟨r, c⟩ hi ho
  simp only [durfeeInnerCells, outerArmCells, Finset.mem_union, Finset.mem_product,
    Finset.mem_range, Finset.mem_filter] at hi
  simp only [outerLegCells, Finset.mem_filter] at ho
  omega

/-- The hook product splits into the three Durfee regions. -/
theorem hookProduct_eq_durfee_regions (μ : YoungDiagram) :
    hookProduct μ =
      (∏ rc ∈ durfeeInnerCells μ, hookLength μ rc.1 rc.2) *
      (∏ rc ∈ outerArmCells μ, hookLength μ rc.1 rc.2) *
      (∏ rc ∈ outerLegCells μ, hookLength μ rc.1 rc.2) := by
  rw [hookProduct, ← durfeeCells_partition μ,
    Finset.prod_union (disjoint_durfeeInner_outerArm_outerLeg μ),
    Finset.prod_union (disjoint_durfeeInner_outerArm μ)]

/-- Evaluation of the inner Durfee-square hook product. -/
theorem prod_durfeeInnerCells (μ : YoungDiagram) :
    (∏ rc ∈ durfeeInnerCells μ, hookLength μ rc.1 rc.2) =
      ∏ r ∈ Finset.range (durfeeSize μ), ∏ c ∈ Finset.range (durfeeSize μ),
        (frobeniusArm μ r + frobeniusLeg μ c + 1) := by
  rw [durfeeInnerCells, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro r hr
  apply Finset.prod_congr rfl
  intro c hc
  rw [Finset.mem_range] at hr hc
  exact hookLength_eq_frobenius_of_lt hr hc

/-- Evaluation of the right-exterior hook product. -/
theorem prod_outerArmCells (μ : YoungDiagram) :
    (∏ rc ∈ outerArmCells μ, hookLength μ rc.1 rc.2) =
      ∏ r ∈ Finset.range (durfeeSize μ),
        ∏ c ∈ Finset.Ico (durfeeSize μ) (μ.rowLen r), hookLength μ r c := by
  symm
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun rc _ => (rc.1, rc.2)) ?_ ?_ ?_ ?_
  · intro ⟨r, c⟩ hrc
    rw [Finset.mem_sigma] at hrc
    rw [Finset.mem_range] at hrc
    rw [outerArmCells, Finset.mem_filter]
    refine ⟨?_, hrc.1, ?_⟩
    · exact μ.mem_iff_lt_rowLen.mpr (Finset.mem_Ico.mp hrc.2).2
    · exact (Finset.mem_Ico.mp hrc.2).1
  · intro ⟨a, b⟩ _ ⟨c, d⟩ _ hab
    cases hab
    rfl
  · intro ⟨r, c⟩ hrc
    rw [outerArmCells, Finset.mem_filter] at hrc
    refine ⟨⟨r, c⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.mpr hrc.2.1, Finset.mem_Ico.mpr ⟨hrc.2.2, ?_⟩⟩
    exact μ.mem_iff_lt_rowLen.mp hrc.1
  · intro _ _
    rfl

/-- Evaluation of the bottom-exterior hook product. -/
theorem prod_outerLegCells (μ : YoungDiagram) :
    (∏ rc ∈ outerLegCells μ, hookLength μ rc.1 rc.2) =
      ∏ c ∈ Finset.range (durfeeSize μ),
        ∏ r ∈ Finset.Ico (durfeeSize μ) (μ.colLen c), hookLength μ r c := by
  symm
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun rc _ => (rc.2, rc.1)) ?_ ?_ ?_ ?_
  · intro ⟨c, r⟩ hcr
    rw [Finset.mem_sigma, Finset.mem_range] at hcr
    rw [outerLegCells, Finset.mem_filter]
    refine ⟨?_, ?_, hcr.1⟩
    · exact μ.mem_iff_lt_colLen.mpr (Finset.mem_Ico.mp hcr.2).2
    · exact (Finset.mem_Ico.mp hcr.2).1
  · intro ⟨a, b⟩ _ ⟨c, d⟩ _ hab
    simp_all
  · intro ⟨r, c⟩ hrc
    rw [outerLegCells, Finset.mem_filter] at hrc
    refine ⟨⟨c, r⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.mpr hrc.2.2, Finset.mem_Ico.mpr ⟨hrc.2.1, ?_⟩⟩
    exact μ.mem_iff_lt_colLen.mp hrc.1
  · intro _ _
    rfl

/-- Vandermonde product of the Frobenius arms. -/
noncomputable def armVandermonde (μ : YoungDiagram) : ℕ :=
  ∏ r ∈ Finset.range (durfeeSize μ), ∏ s ∈ Finset.Ico (r + 1) (durfeeSize μ),
    (frobeniusArm μ r - frobeniusArm μ s)

/-- Vandermonde product of the Frobenius legs. -/
noncomputable def legVandermonde (μ : YoungDiagram) : ℕ :=
  ∏ r ∈ Finset.range (durfeeSize μ), ∏ s ∈ Finset.Ico (r + 1) (durfeeSize μ),
    (frobeniusLeg μ r - frobeniusLeg μ s)

/-- Product of all Cauchy-denominator factors in the Durfee square. -/
noncomputable def durfeeCauchyProduct (μ : YoungDiagram) : ℕ :=
  ∏ r ∈ Finset.range (durfeeSize μ), ∏ c ∈ Finset.range (durfeeSize μ),
    (frobeniusArm μ r + frobeniusLeg μ c + 1)

/-- Product of all arm factorials. -/
noncomputable def armFactorialProduct (μ : YoungDiagram) : ℕ :=
  ∏ r ∈ Finset.range (durfeeSize μ), Nat.factorial (frobeniusArm μ r)

/-- Product of all leg factorials. -/
noncomputable def legFactorialProduct (μ : YoungDiagram) : ℕ :=
  ∏ c ∈ Finset.range (durfeeSize μ), Nat.factorial (frobeniusLeg μ c)

/-- **Division-free Frobenius-coordinate hook-product formula.** -/
theorem hookProduct_mul_armVandermonde_mul_legVandermonde (μ : YoungDiagram) :
    hookProduct μ * armVandermonde μ * legVandermonde μ =
      durfeeCauchyProduct μ * armFactorialProduct μ * legFactorialProduct μ := by
  have hA : (∏ rc ∈ outerArmCells μ, hookLength μ rc.1 rc.2) * armVandermonde μ =
      armFactorialProduct μ := by
    rw [prod_outerArmCells, armVandermonde, armFactorialProduct,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    exact outerArmHooks_mul_differences μ hr
  have hL : (∏ rc ∈ outerLegCells μ, hookLength μ rc.1 rc.2) * legVandermonde μ =
      legFactorialProduct μ := by
    rw [prod_outerLegCells, legVandermonde, legFactorialProduct,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    exact outerLegHooks_mul_differences μ hc
  rw [hookProduct_eq_durfee_regions, prod_durfeeInnerCells]
  change (∏ r ∈ Finset.range (durfeeSize μ), ∏ c ∈ Finset.range (durfeeSize μ),
      (frobeniusArm μ r + frobeniusLeg μ c + 1)) * _ * _ * _ * _ = _
  rw [← hA, ← hL]
  simp only [durfeeCauchyProduct]
  ring

lemma armVandermonde_pos (μ : YoungDiagram) : 0 < armVandermonde μ := by
  apply Finset.prod_pos
  intro r hr
  apply Finset.prod_pos
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hrd : s < durfeeSize μ := hs.2
  have hle : frobeniusArm μ s ≤ frobeniusArm μ r :=
    (frobeniusArm_strictAnti (by omega) hrd).le
  have hlt : frobeniusArm μ s < frobeniusArm μ r :=
    frobeniusArm_strictAnti (μ := μ) (i := r) (j := s) (by omega) hrd
  change 0 < frobeniusArm μ r - frobeniusArm μ s
  omega

lemma legVandermonde_pos (μ : YoungDiagram) : 0 < legVandermonde μ := by
  apply Finset.prod_pos
  intro r hr
  apply Finset.prod_pos
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hrd : s < durfeeSize μ := hs.2
  have hle : frobeniusLeg μ s ≤ frobeniusLeg μ r :=
    (frobeniusLeg_strictAnti (by omega) hrd).le
  have hlt : frobeniusLeg μ s < frobeniusLeg μ r :=
    frobeniusLeg_strictAnti (μ := μ) (i := r) (j := s) (by omega) hrd
  change 0 < frobeniusLeg μ r - frobeniusLeg μ s
  omega

lemma durfeeCauchyProduct_pos (μ : YoungDiagram) : 0 < durfeeCauchyProduct μ := by
  apply Finset.prod_pos
  intro r hr
  apply Finset.prod_pos
  intro c hc
  omega

lemma armFactorialProduct_pos (μ : YoungDiagram) : 0 < armFactorialProduct μ := by
  apply Finset.prod_pos
  intro r hr
  exact Nat.factorial_pos _

lemma legFactorialProduct_pos (μ : YoungDiagram) : 0 < legFactorialProduct μ := by
  apply Finset.prod_pos
  intro c hc
  exact Nat.factorial_pos _

/-- **Frobenius-coordinate degree formula.** -/
theorem standardTableauCount_div_factorial_eq_frobenius (μ : YoungDiagram) :
    (StandardYoungTableau.count μ : ℚ) / (Nat.factorial μ.card : ℚ) =
      ((armVandermonde μ : ℚ) * (legVandermonde μ : ℚ)) /
        ((durfeeCauchyProduct μ : ℚ) * (armFactorialProduct μ : ℚ) *
          (legFactorialProduct μ : ℚ)) := by
  have hcount := standardTableauCount_mul_hookProduct μ (k := μ.colLen 0) le_rfl
  have hfull := hookProduct_mul_armVandermonde_mul_legVandermonde μ
  have hcountQ := congrArg (fun n : ℕ => (n : ℚ)) hcount
  have hfullQ := congrArg (fun n : ℕ => (n : ℚ)) hfull
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcountQ hfullQ
  have hH : (hookProduct μ : ℚ) ≠ 0 := by
    have hp : 0 < hookProduct μ := by
      apply Finset.prod_pos
      intro rc hrc
      exact hookLength_pos μ hrc
    exact_mod_cast hp.ne'
  have hA : (armVandermonde μ : ℚ) ≠ 0 := by exact_mod_cast (armVandermonde_pos μ).ne'
  have hL : (legVandermonde μ : ℚ) ≠ 0 := by exact_mod_cast (legVandermonde_pos μ).ne'
  have hC : (durfeeCauchyProduct μ : ℚ) ≠ 0 := by
    exact_mod_cast (durfeeCauchyProduct_pos μ).ne'
  have hFA : (armFactorialProduct μ : ℚ) ≠ 0 := by
    exact_mod_cast (armFactorialProduct_pos μ).ne'
  have hFL : (legFactorialProduct μ : ℚ) ≠ 0 := by
    exact_mod_cast (legFactorialProduct_pos μ).ne'
  have hF : (Nat.factorial μ.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos μ.card).ne'
  field_simp
  linear_combination ((armVandermonde μ : ℚ) * (legVandermonde μ : ℚ)) * hcountQ -
    (StandardYoungTableau.count μ : ℚ) * hfullQ

end LargestTypicalDegrees
