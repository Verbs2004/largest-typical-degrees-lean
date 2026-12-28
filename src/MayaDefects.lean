/-
Modified Frobenius coordinates as finite Maya vacuum defects.
-/
import DurfeeHookProduct

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- The finite set of sites where the Maya configuration differs from vacuum. -/
noncomputable def mayaDefectSites (μ : YoungDiagram) : Finset ℤ :=
  ((Finset.range (durfeeSize μ)).image (beta μ)) ∪
    ((Finset.range (durfeeSize μ)).image (gamma μ))

@[simp] theorem mem_mayaDefectSites {μ : YoungDiagram} {i : ℤ} :
    i ∈ mayaDefectSites μ ↔
      (∃ r < durfeeSize μ, beta μ r = i) ∨
      (∃ c < durfeeSize μ, gamma μ c = i) := by
  simp [mayaDefectSites]

/-- The defect set is exactly the support of `eta - vacuum` in the canonical
Maya box. -/
theorem filter_eta_ne_vacuum_eq_mayaDefectSites (μ : YoungDiagram) :
    (siteBox μ.card).filter (fun i => eta μ i ≠ vacuum i) = mayaDefectSites μ := by
  ext i
  simp only [Finset.mem_filter, mem_mayaDefectSites]
  constructor
  · rintro ⟨hbox, hne⟩
    by_cases hi : 0 ≤ i
    · have hp : particle μ i := by
        by_contra hn
        exact hne (by simp [eta, vacuum, hn, hi])
      obtain ⟨r, hr⟩ := hp
      have hrd : r < durfeeSize μ := by
        by_contra! hrd
        have hneg := beta_neg_of_durfeeSize_le hrd
        rw [hr] at hneg
        omega
      exact Or.inl ⟨r, hrd, hr⟩
    · have hh : hole μ i := by
        intro hp
        exact hne (by simp [eta, vacuum, hp, hi])
      obtain ⟨c, hc⟩ := exists_gamma_of_hole μ hh
      have hcd : c < durfeeSize μ := by
        by_contra! hcd
        have hdiag := notMem_diag_of_durfeeSize_le hcd
        rw [μ.mem_iff_lt_colLen] at hdiag
        dsimp [gamma] at hc
        omega
      exact Or.inr ⟨c, hcd, hc⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩)
    · have hb := beta_nonneg_of_lt_durfeeSize hr
      have hrow := rowLen_le_card μ r
      have hp : particle μ (beta μ r) := ⟨r, rfl⟩
      refine ⟨?_, by simp [eta, vacuum, hp, hb]⟩
      simp only [siteBox, Finset.mem_Icc]
      dsimp [beta] at hb hrow ⊢
      omega
    · have hg := gamma_neg_of_lt_durfeeSize hc
      have hcol := colLen_le_card μ c
      have hp : ¬ particle μ (gamma μ c) := hole_gamma μ c
      refine ⟨?_, by simp [eta, vacuum, hp, hg]⟩
      simp only [siteBox, Finset.mem_Icc]
      dsimp [gamma] at hg hcol ⊢
      omega

lemma disjoint_beta_gamma_images (μ : YoungDiagram) :
    Disjoint ((Finset.range (durfeeSize μ)).image (beta μ))
      ((Finset.range (durfeeSize μ)).image (gamma μ)) := by
  rw [Finset.disjoint_left]
  intro i hi
  rw [Finset.mem_image] at hi
  obtain ⟨r, hr, rfl⟩ := hi
  rw [Finset.mem_image]
  rintro ⟨c, hc, h⟩
  exact beta_ne_gamma μ r c h.symm

/-- The summand in the Maya weighted-size identity. -/
noncomputable def mayaSizeDefectTerm (μ : YoungDiagram) (i : ℤ) : ℝ :=
  ((i : ℝ) + 1 / 2) * ((eta μ i : ℝ) - (vacuum i : ℝ))

lemma mayaSizeDefectTerm_beta {μ : YoungDiagram} {r : ℕ}
    (hr : r < durfeeSize μ) :
    mayaSizeDefectTerm μ (beta μ r) = (beta μ r : ℝ) + 1 / 2 := by
  have hp : particle μ (beta μ r) := ⟨r, rfl⟩
  have hb := beta_nonneg_of_lt_durfeeSize hr
  have hb' : ¬ beta μ r < 0 := not_lt_of_ge hb
  simp [mayaSizeDefectTerm, eta, vacuum, hp, hb']

lemma mayaSizeDefectTerm_gamma {μ : YoungDiagram} {c : ℕ}
    (hc : c < durfeeSize μ) :
    mayaSizeDefectTerm μ (gamma μ c) = -((gamma μ c : ℝ) + 1 / 2) := by
  have hp : ¬ particle μ (gamma μ c) := hole_gamma μ c
  have hg := gamma_neg_of_lt_durfeeSize hc
  simp [mayaSizeDefectTerm, eta, vacuum, hp, hg]

/-- Weighted size evaluated as a sum over modified Frobenius coordinates. -/
theorem maya_size_eq_sum_defects (μ : YoungDiagram) :
    (μ.card : ℝ) =
      (∑ r ∈ Finset.range (durfeeSize μ), ((beta μ r : ℝ) + 1 / 2)) -
      ∑ c ∈ Finset.range (durfeeSize μ), ((gamma μ c : ℝ) + 1 / 2) := by
  rw [← maya_size_etaBox μ]
  change (∑ i ∈ siteBox μ.card, mayaSizeDefectTerm μ i) = _
  have hsum : (∑ i ∈ siteBox μ.card, mayaSizeDefectTerm μ i) =
      ∑ i ∈ mayaDefectSites μ, mayaSizeDefectTerm μ i := by
    rw [← filter_eta_ne_vacuum_eq_mayaDefectSites μ, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : eta μ i = vacuum i
    · simp [mayaSizeDefectTerm, h]
    · simp [h]
  rw [hsum, mayaDefectSites, Finset.sum_union (disjoint_beta_gamma_images μ)]
  have hb : (∑ i ∈ (Finset.range (durfeeSize μ)).image (beta μ),
      mayaSizeDefectTerm μ i) =
      ∑ r ∈ Finset.range (durfeeSize μ), ((beta μ r : ℝ) + 1 / 2) := by
    rw [Finset.sum_image (fun r _ s _ h => (beta_strictAnti μ).injective h)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    exact mayaSizeDefectTerm_beta hr
  have hg : (∑ i ∈ (Finset.range (durfeeSize μ)).image (gamma μ),
      mayaSizeDefectTerm μ i) =
      ∑ c ∈ Finset.range (durfeeSize μ), -((gamma μ c : ℝ) + 1 / 2) := by
    rw [Finset.sum_image (fun c _ d _ h => (gamma_strictMono μ).injective h)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    exact mayaSizeDefectTerm_gamma hc
  rw [hb, hg, Finset.sum_neg_distrib]
  ring

/-- The cardinality formula in Frobenius coordinates. -/
theorem maya_card_eq_durfeeSize_add_sum_arm_add_sum_leg (μ : YoungDiagram) :
    μ.card = durfeeSize μ +
      (∑ r ∈ Finset.range (durfeeSize μ), frobeniusArm μ r) +
      ∑ c ∈ Finset.range (durfeeSize μ), frobeniusLeg μ c := by
  have h := maya_size_eq_sum_defects μ
  have hb : (∑ r ∈ Finset.range (durfeeSize μ), ((beta μ r : ℝ) + 1 / 2)) =
      (∑ r ∈ Finset.range (durfeeSize μ), (frobeniusArm μ r : ℝ)) +
        (durfeeSize μ : ℝ) / 2 := by
    calc
      _ = ∑ r ∈ Finset.range (durfeeSize μ), ((frobeniusArm μ r : ℝ) + 1 / 2) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        rw [beta_eq_frobeniusArm_of_lt hr]
        norm_cast
      _ = (∑ r ∈ Finset.range (durfeeSize μ), (frobeniusArm μ r : ℝ)) +
          ∑ r ∈ Finset.range (durfeeSize μ), (1 / 2 : ℝ) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by simp [div_eq_mul_inv]
  have hg : (∑ c ∈ Finset.range (durfeeSize μ), ((gamma μ c : ℝ) + 1 / 2)) =
      -(∑ c ∈ Finset.range (durfeeSize μ), (frobeniusLeg μ c : ℝ)) -
        (durfeeSize μ : ℝ) / 2 := by
    calc
      _ = ∑ c ∈ Finset.range (durfeeSize μ), (-(frobeniusLeg μ c : ℝ) - 1 / 2) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.mem_range] at hc
        rw [gamma_eq_neg_frobeniusLeg_sub_one_of_lt hc]
        push_cast
        ring
      _ = -(∑ c ∈ Finset.range (durfeeSize μ), (frobeniusLeg μ c : ℝ)) -
          ∑ c ∈ Finset.range (durfeeSize μ), (1 / 2 : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      _ = _ := by simp [div_eq_mul_inv]
  rw [hb, hg] at h
  have h' : (μ.card : ℝ) = (durfeeSize μ : ℝ) +
      (∑ r ∈ Finset.range (durfeeSize μ), (frobeniusArm μ r : ℝ)) +
      ∑ c ∈ Finset.range (durfeeSize μ), (frobeniusLeg μ c : ℝ) := by
    calc
      _ = _ := h
      _ = _ := by ring
  exact_mod_cast h'

end LargestTypicalDegrees
