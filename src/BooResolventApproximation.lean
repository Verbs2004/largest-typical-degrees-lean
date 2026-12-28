import BooSquareSummability
import FiniteSkewResolventError
import InfiniteSumCauchySchwarz

/-!
# Finite-window approximation of the bilateral BOO resolvent

We compare the genuine finite skew resolvents of BOO's `L` kernel with the
compression of its proved bilateral resolvent.  The error satisfies a finite
skew-resolvent equation whose right-hand side contains only bilateral tails.
Squared `ℓ²` bounds then give entrywise convergence along all finite site sets.
-/

noncomputable section

open scoped BigOperators Matrix Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The full BOO correlation kernel packaged as a matrix on integer sites. -/
noncomputable def booCorrelationMatrix (t : ℝ) : Matrix ℤ ℤ ℝ := booCorrelationSite t

/-- BOO's `L` kernel compressed to a finite site set. -/
noncomputable def booLWindow (t : ℝ) (F : Finset ℤ) : Matrix F F ℝ :=
  (booLSiteMatrix t).submatrix Subtype.val Subtype.val

/-- The genuine finite skew resolvent on a finite site set. -/
noncomputable def booFiniteResolvent (t : ℝ) (F : Finset ℤ) : Matrix F F ℝ :=
  booLWindow t F * (1 + booLWindow t F)⁻¹

/-- The compression of the proved bilateral BOO resolvent. -/
noncomputable def booCompressedCorrelation (t : ℝ) (F : Finset ℤ) : Matrix F F ℝ :=
  (booCorrelationMatrix t).submatrix Subtype.val Subtype.val

/-- Squared row summability of the bilateral BOO correlation kernel. -/
lemma summable_booCorrelation_sq (i : ℤ) (t : ℝ) :
    Summable (fun j : ℤ => booCorrelationSite t i j ^ 2) := by
  have h := (summable_one_sub_booCorrelation_sq i t).update i
    (booCorrelationSite t i i ^ 2)
  apply h.congr
  intro j
  by_cases hij : i = j
  · subst j
    simp
  · rw [Function.update_of_ne (Ne.symm hij)]
    simp [hij]

/-- Squared summability of one column of BOO's `L` kernel. -/
lemma summable_booLSite_column_sq (j : ℤ) (t : ℝ) :
    Summable (fun k : ℤ => booLSite t k j ^ 2) := by
  have h := (summable_booLSite_sq t).comp_injective
    (i := fun k : ℤ => (k, j)) (by intro a b hab; cases hab; rfl)
  simpa only [Function.comp_def] using h

/-- One bilateral resolvent product is summable. -/
lemma summable_booCorrelation_mul_booLSite (t : ℝ) (i j : ℤ) :
    Summable (fun k : ℤ => booCorrelationSite t i k * booLSite t k j) :=
  summable_mul_of_summable_sq (summable_booCorrelation_sq i t)
    (summable_booLSite_column_sq j t)

/-- Correlation-row squared tail outside a finite site set. -/
noncomputable def booCorrelationRowTail (t : ℝ) (i : ℤ) (F : Finset ℤ) : ℝ :=
  ∑' k : {k : ℤ // k ∉ F}, booCorrelationSite t i k.1 ^ 2

/-- `L`-column squared tail outside a finite site set. -/
noncomputable def booLColumnTail (t : ℝ) (j : ℤ) (F : Finset ℤ) : ℝ :=
  ∑' k : {k : ℤ // k ∉ F}, booLSite t k.1 j ^ 2

/-- Squared tail of the whole `L` array outside `F × F`, with the row/column
order arranged for iterated summation. -/
noncomputable def booLArrayTail (t : ℝ) (F : Finset ℤ) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ∉ F ×ˢ F}, booLSite t p.1.2 p.1.1 ^ 2

/-- One residual entry, with the column allowed to range over all integers. -/
noncomputable def booResolventResidualEntry (t : ℝ) (F : Finset ℤ) (i : F) (j : ℤ) : ℝ :=
  ∑' k : {k : ℤ // k ∉ F}, booCorrelationSite t i.1 k.1 * booLSite t k.1 j

/-- The residual in the finite-window resolvent comparison. -/
noncomputable def booResolventResidual (t : ℝ) (F : Finset ℤ) : Matrix F F ℝ :=
  fun i j => booResolventResidualEntry t F i j.1

lemma summable_booResolventResidualEntry (t : ℝ) (F : Finset ℤ) (i : F) (j : ℤ) :
    Summable (fun k : {k : ℤ // k ∉ F} =>
      booCorrelationSite t i.1 k.1 * booLSite t k.1 j) := by
  exact (summable_booCorrelation_mul_booLSite t i.1 j).subtype _

/-- The finite error satisfies the same skew-resolvent equation with only the
bilateral residual on its right-hand side. -/
theorem booResolvent_error_equation (t : ℝ) (F : Finset ℤ) :
    let D := booFiniteResolvent t F - booCompressedCorrelation t F
    D + D * booLWindow t F = booResolventResidual t F := by
  dsimp only
  have hskew : (booLWindow t F)ᵀ = -booLWindow t F := booLSite_submatrix_transpose F t
  have hfin := skewResolvent_add_mul (booLWindow t F) hskew
  dsimp only at hfin
  ext i j
  have hf : booFiniteResolvent t F i j +
      (∑ k : F, booFiniteResolvent t F i k * booLWindow t F k j) =
        booLWindow t F i j := by
    simpa only [Matrix.add_apply, Matrix.mul_apply, booFiniteResolvent] using
      congrFun (congrFun hfin i) j
  have ht := booCorrelation_add_mul_booL_sub_booL t i.1 j.1
  have hsplit := (summable_booCorrelation_mul_booLSite t i.1 j.1).sum_add_tsum_subtype_compl F
  rw [← hsplit] at ht
  have ht' : booCorrelationSite t i.1 j.1 +
      (∑ k ∈ F, booCorrelationSite t i.1 k * booLSite t k j.1) +
        booResolventResidual t F i j = booLSite t i.1 j.1 := by
    simpa only [booResolventResidual, booResolventResidualEntry, add_assoc] using
      sub_eq_zero.mp ht
  rw [Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun k => booCorrelationSite t i.1 k * booLSite t k j.1)] at ht'
  change booFiniteResolvent t F i j - booCorrelationSite t i.1 j.1 +
    (∑ k : F, (booFiniteResolvent t F i k - booCorrelationSite t i.1 k.1) *
      booLSite t k.1 j.1) = booResolventResidual t F i j
  change booFiniteResolvent t F i j +
    (∑ k : F, booFiniteResolvent t F i k * booLSite t k.1 j.1) =
      booLSite t i.1 j.1 at hf
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  linear_combination hf - ht'

/-- Each residual entry is bounded by the two bilateral squared tails. -/
lemma booResolventResidual_entry_sq_le (t : ℝ) (F : Finset ℤ) (i j : F) :
    booResolventResidual t F i j ^ 2 ≤
      booCorrelationRowTail t i.1 F * booLColumnTail t j.1 F := by
  exact tsum_mul_sq_le_tsum_sq_mul_tsum_sq
    ((summable_booCorrelation_sq i.1 t).subtype _)
    ((summable_booLSite_column_sq j.1 t).subtype _)

/-- The sum of the column tails in one finite row is bounded by the tail of
the full square array outside the corresponding finite square. -/
lemma sum_booLColumnTail_le_arrayTail (t : ℝ) (F : Finset ℤ) :
    ∑ j ∈ F, booLColumnTail t j F ≤ booLArrayTail t F := by
  let g : ℤ × ℤ → ℝ := fun p => booLSite t p.2 p.1 ^ 2
  let col : ℤ → ℝ := fun j => ∑' k : ℤ, g (j, k)
  have hg : Summable g := by
    apply (summable_booLSite_sq t).prod_symm.congr
    intro p
    rcases p with ⟨a, b⟩
    rfl
  have hcol : Summable col := by
    exact hg.prod
  have hcolumn (j : ℤ) : Summable (fun k => g (j, k)) := by
    have h := hg.comp_injective (i := fun k : ℤ => (j, k))
      (by intro a b hab; cases hab; rfl)
    simpa only [Function.comp_def] using h
  have htail (j : ℤ) : booLColumnTail t j F = col j - ∑ k ∈ F, g (j, k) := by
    have h := (hcolumn j).sum_add_tsum_subtype_compl F
    dsimp only [booLColumnTail, col, g]
    linarith
  have harray : booLArrayTail t F = (∑' p, g p) - ∑ p ∈ F ×ˢ F, g p := by
    have h := hg.sum_add_tsum_subtype_compl (F ×ˢ F)
    dsimp only [booLArrayTail, g]
    linarith
  calc
    ∑ j ∈ F, booLColumnTail t j F =
        ∑ j ∈ F, (col j - ∑ k ∈ F, g (j, k)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact htail j
    _ = (∑ j ∈ F, col j) - ∑ p ∈ F ×ˢ F, g p := by
      rw [Finset.sum_sub_distrib, Finset.sum_product]
    _ = (∑ j ∈ F, col j) - ∑ p ∈ F ×ˢ F, g p := rfl
    _ ≤ (∑' j, col j) - ∑ p ∈ F ×ˢ F, g p := by
      apply sub_le_sub_right
      exact hcol.sum_le_tsum F (fun j _ => tsum_nonneg (fun k => sq_nonneg _))
    _ = (∑' p, g p) - ∑ p ∈ F ×ˢ F, g p := by rw [hg.tsum_prod]
    _ = booLArrayTail t F := harray.symm

/-- Uniform squared-row estimate for the residual. -/
lemma booResolventResidual_row_sq_sum_le (t : ℝ) (F : Finset ℤ) (i : F) :
    ∑ j, booResolventResidual t F i j ^ 2 ≤
      booCorrelationRowTail t i.1 F * booLArrayTail t F := by
  change (∑ j : F, booResolventResidualEntry t F i j.1 ^ 2) ≤ _
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun j => booResolventResidualEntry t F i j ^ 2)]
  calc
    ∑ j ∈ F, booResolventResidualEntry t F i j ^ 2 ≤
        ∑ j ∈ F, booCorrelationRowTail t i.1 F * booLColumnTail t j F := by
      apply Finset.sum_le_sum
      intro j hj
      exact booResolventResidual_entry_sq_le t F i ⟨j, hj⟩
    _ = booCorrelationRowTail t i.1 F * ∑ j ∈ F, booLColumnTail t j F := by
      rw [Finset.mul_sum]
    _ ≤ booCorrelationRowTail t i.1 F * booLArrayTail t F := by
      apply mul_le_mul_of_nonneg_left (sum_booLColumnTail_le_arrayTail t F)
      exact tsum_nonneg (fun k => sq_nonneg _)

/-- Explicit entrywise error bound for finite BOO resolvents. -/
theorem booFiniteResolvent_error_sq_le (t : ℝ) (F : Finset ℤ) (i j : F) :
    (booFiniteResolvent t F i j - booCorrelationSite t i.1 j.1) ^ 2 ≤
      booCorrelationRowTail t i.1 F * booLArrayTail t F := by
  have hD := booResolvent_error_equation t F
  dsimp only at hD
  calc
    (booFiniteResolvent t F i j - booCorrelationSite t i.1 j.1) ^ 2 ≤
        ∑ k, booResolventResidual t F i k ^ 2 := by
      apply entry_sq_le_of_add_mul_eq (booLSite_submatrix_transpose F t) hD
    _ ≤ booCorrelationRowTail t i.1 F * booLArrayTail t F :=
      booResolventResidual_row_sq_sum_le t F i

/-- The correlation-row tail vanishes along finite-set inclusion. -/
theorem tendsto_booCorrelationRowTail (t : ℝ) (i : ℤ) :
    Tendsto (booCorrelationRowTail t i) atTop (𝓝 0) := by
  exact tendsto_tsum_compl_atTop_zero (fun k : ℤ => booCorrelationSite t i k ^ 2)

/-- Finite squares are cofinal among all finite sets of pairs. -/
lemma tendsto_finset_square_atTop :
    Tendsto (fun F : Finset ℤ => F ×ˢ F) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro Q
  let F := Q.image Prod.fst ∪ Q.image Prod.snd
  refine ⟨F, ?_⟩
  intro G hFG p hp
  have hpF : p.1 ∈ F ∧ p.2 ∈ F := by
    constructor
    · apply Finset.mem_union_left _ 
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hpG : p.1 ∈ G ∧ p.2 ∈ G := ⟨hFG hpF.1, hFG hpF.2⟩
  exact Finset.mem_product.mpr hpG

/-- The full `L`-array tail vanishes along finite-set inclusion. -/
theorem tendsto_booLArrayTail (t : ℝ) :
    Tendsto (booLArrayTail t) atTop (𝓝 0) := by
  exact (tendsto_tsum_compl_atTop_zero
    (fun p : ℤ × ℤ => booLSite t p.2 p.1 ^ 2)).comp tendsto_finset_square_atTop

/-- Adding two prescribed sites preserves cofinal convergence of finite sets. -/
lemma tendsto_union_pair_atTop (i j : ℤ) :
    Tendsto (fun F : Finset ℤ => F ∪ {i, j}) atTop atTop := by
  exact tendsto_atTop_mono (fun F => (Finset.subset_union_left : F ⊆ F ∪ {i, j})) tendsto_id

/-- **Finite-window BOO resolvent convergence.** -/
theorem tendsto_booFiniteResolvent (t : ℝ) (i j : ℤ) :
    Tendsto (fun F : Finset ℤ =>
      booFiniteResolvent t (F ∪ {i, j}) ⟨i, by simp⟩ ⟨j, by simp⟩)
      atTop (𝓝 (booCorrelationSite t i j)) := by
  let D : Finset ℤ → ℝ := fun F =>
    booFiniteResolvent t (F ∪ {i, j}) ⟨i, by simp⟩ ⟨j, by simp⟩ -
      booCorrelationSite t i j
  have hbound (F : Finset ℤ) :
      (D F) ^ 2 ≤ booCorrelationRowTail t i (F ∪ {i, j}) *
        booLArrayTail t (F ∪ {i, j}) := by
    exact booFiniteResolvent_error_sq_le t (F ∪ {i, j}) ⟨i, by simp⟩ ⟨j, by simp⟩
  have hprod : Tendsto (fun F : Finset ℤ =>
      booCorrelationRowTail t i (F ∪ {i, j}) * booLArrayTail t (F ∪ {i, j}))
      atTop (𝓝 0) := by
    have hK := (tendsto_booCorrelationRowTail t i).comp (tendsto_union_pair_atTop i j)
    have hL := (tendsto_booLArrayTail t).comp (tendsto_union_pair_atTop i j)
    simpa using hK.mul hL
  have hsq : Tendsto (fun F => (D F) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun F => sq_nonneg (D F)) hbound
    exact hprod
  have habs : Tendsto (fun F => |D F|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  have hzero : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero D).2
    simpa only [Function.comp_def] using habs
  have hconst : Tendsto (fun _ : Finset ℤ => booCorrelationSite t i j) atTop
      (𝓝 (booCorrelationSite t i j)) := tendsto_const_nhds
  simpa only [D, sub_add_cancel, zero_add] using hzero.add hconst

end LargestTypicalDegrees
