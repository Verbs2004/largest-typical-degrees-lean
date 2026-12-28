/-
Finite Strassen monotone coupling for real weights.

The proof is a finite-dimensional convex separation argument.  If the target
pair of marginals is not in the compact convex image of relation-supported
normalized transport plans, a separating linear functional supplies two
potentials.  Their finite lower-envelope supremum is a monotone test function
which contradicts stochastic order.
-/
import Mathlib

open scoped BigOperators
open Set

namespace LargestTypicalDegrees.Concentration.Phase9

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The simplex of real weights supported on a relation. -/
def supportedSimplex (r : α → α → Prop) : Set ((α × α) → ℝ) :=
  stdSimplex ℝ (α × α) ∩ {π | ∀ z, ¬ r z.1 z.2 → π z = 0}

lemma convex_supportedSimplex (r : α → α → Prop) :
    Convex ℝ (supportedSimplex r) := by
  apply (convex_stdSimplex ℝ (α × α)).inter
  intro π hπ σ hσ a b ha hb hab z hz
  simp only [Pi.add_apply, Pi.smul_apply, hπ z hz, hσ z hz, smul_zero, add_zero]

lemma isClosed_supportedSimplex_support (r : α → α → Prop) :
    IsClosed {π : (α × α) → ℝ | ∀ z, ¬ r z.1 z.2 → π z = 0} := by
  rw [show {π : (α × α) → ℝ | ∀ z, ¬ r z.1 z.2 → π z = 0} =
      ⋂ z, ⋂ (_hz : ¬ r z.1 z.2), {π : (α × α) → ℝ | π z = 0} by
    ext π
    simp]
  exact isClosed_iInter fun z => isClosed_iInter fun _hz =>
    isClosed_eq (continuous_apply z) continuous_const

lemma isCompact_supportedSimplex (r : α → α → Prop) :
    IsCompact (supportedSimplex r) := by
  exact (isCompact_stdSimplex ℝ (α × α)).inter_right
    (isClosed_supportedSimplex_support r)

/-- The two marginal projections of a weight on pairs. -/
def marginalMap : ((α × α) → ℝ) →ₗ[ℝ] (α → ℝ) × (α → ℝ) where
  toFun π := (fun x => ∑ y, π (x, y), fun y => ∑ x, π (x, y))
  map_add' π σ := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c π := by
    ext <;> simp [Finset.mul_sum, mul_comm]

lemma continuous_marginalMap : Continuous (marginalMap (α := α)) := by
  exact LinearMap.continuous_of_finiteDimensional marginalMap

lemma convex_image_marginalMap (r : α → α → Prop) :
    Convex ℝ (marginalMap '' supportedSimplex r) := by
  exact (convex_supportedSimplex r).linear_image marginalMap

lemma isCompact_image_marginalMap (r : α → α → Prop) :
    IsCompact (marginalMap '' supportedSimplex r) := by
  exact (isCompact_supportedSimplex r).image continuous_marginalMap

/-- A continuous linear functional on a finite function space is its weighted
sum of coordinates. -/
lemma dual_apply_eq_sum (F : StrongDual ℝ (α → ℝ)) (a : α → ℝ) :
    F a = ∑ x, a x * F (Pi.single x 1) := by
  conv_lhs => rw [pi_eq_sum_univ' a]
  simp [map_sum, map_smul, smul_eq_mul]

lemma dual_prod_apply_eq_sum (F : StrongDual ℝ ((α → ℝ) × (α → ℝ)))
    (a b : α → ℝ) :
    F (a, b) = (∑ x, a x * F (Pi.single x 1, 0)) +
      ∑ y, b y * F (0, Pi.single y 1) := by
  let F₁ : StrongDual ℝ (α → ℝ) :=
    F.comp (ContinuousLinearMap.inl ℝ (α → ℝ) (α → ℝ))
  let F₂ : StrongDual ℝ (α → ℝ) :=
    F.comp (ContinuousLinearMap.inr ℝ (α → ℝ) (α → ℝ))
  have h₁ : F (a, 0) = ∑ x, a x * F (Pi.single x 1, 0) := by
    exact dual_apply_eq_sum F₁ a
  have h₂ : F (0, b) = ∑ y, b y * F (0, Pi.single y 1) := by
    exact dual_apply_eq_sum F₂ b
  calc
    F (a, b) = F ((a, 0) + (0, b)) := by simp
    _ = F (a, 0) + F (0, b) := map_add F _ _
    _ = _ := by rw [h₁, h₂]

@[simp] lemma marginalMap_apply_fst (π : (α × α) → ℝ) (x : α) :
    (marginalMap π).1 x = ∑ y, π (x, y) := rfl

@[simp] lemma marginalMap_apply_snd (π : (α × α) → ℝ) (y : α) :
    (marginalMap π).2 y = ∑ x, π (x, y) := rfl

lemma marginalMap_single (x y : α) :
    marginalMap (Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ)) =
      (Pi.single x 1, Pi.single y 1) := by
  apply Prod.ext
  · funext z
    rw [marginalMap_apply_fst]
    by_cases hzx : z = x
    · subst z
      have hsum : (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (x, w)) = (1 : ℝ) := by
        calc
          (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (x, w)) =
              Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (x, y) := by
            apply Finset.sum_eq_single y
            · intro w _hw hwy
              apply Pi.single_eq_of_ne
              simp [Prod.ext_iff, hwy]
            · simp
          _ = 1 := by simp
      simp [hsum]
    · have hsum : (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (z, w)) = (0 : ℝ) := by
        apply Finset.sum_eq_zero
        intro w _hw
        apply Pi.single_eq_of_ne
        simp [Prod.ext_iff, hzx]
      simp [hsum, Pi.single_eq_of_ne hzx]
  · funext z
    rw [marginalMap_apply_snd]
    by_cases hzy : z = y
    · subst z
      have hsum : (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (w, y)) = (1 : ℝ) := by
        calc
          (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (w, y)) =
              Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (x, y) := by
            apply Finset.sum_eq_single x
            · intro w _hw hwx
              apply Pi.single_eq_of_ne
              simp [Prod.ext_iff, hwx]
            · simp
          _ = 1 := by simp
      simp [hsum]
    · have hsum : (∑ w, Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ) (w, z)) = (0 : ℝ) := by
        apply Finset.sum_eq_zero
        intro w _hw
        apply Pi.single_eq_of_ne
        simp [Prod.ext_iff, hzy]
      simp [hsum, Pi.single_eq_of_ne hzy]

lemma single_mem_supportedSimplex {r : α → α → Prop} {z : α × α}
    (hz : r z.1 z.2) : Pi.single z (1 : ℝ) ∈ supportedSimplex r := by
  refine ⟨single_mem_stdSimplex ℝ z, ?_⟩
  intro w hw
  apply Pi.single_eq_of_ne
  intro h
  subst w
  exact hw hz

/-- The lower cone below a point of a preorder. -/
noncomputable def lowerCone [Preorder α] (x : α) : Finset α := by
  classical
  exact Finset.univ.filter fun y => y ≤ x

lemma lowerCone_nonempty [Preorder α] (x : α) : (lowerCone x).Nonempty := by
  exact ⟨x, by simp [lowerCone]⟩

lemma mem_lowerCone [Preorder α] {x y : α} : y ∈ lowerCone x ↔ y ≤ x := by
  simp [lowerCone]

/-- The finite supremum of `-v` over the lower cone of `x`. -/
noncomputable def lowerEnvelope [Preorder α] (v : α → ℝ) (x : α) : ℝ :=
  (lowerCone x).sup' (lowerCone_nonempty x) (fun y => -v y)

lemma monotone_lowerEnvelope [Preorder α] (v : α → ℝ) :
    Monotone (lowerEnvelope v) := by
  intro x₁ x₂ hx
  apply Finset.sup'_mono (fun y => -v y) _ (lowerCone_nonempty x₁)
  intro y hy
  rw [mem_lowerCone] at hy ⊢
  exact hy.trans hx

lemma neg_le_lowerEnvelope [Preorder α] (v : α → ℝ) (x : α) :
    -v x ≤ lowerEnvelope v x := by
  exact Finset.le_sup' (fun y => -v y) (by simp [mem_lowerCone])

lemma lowerEnvelope_le [Preorder α] {u v : α → ℝ}
    (huv : ∀ x y, y ≤ x → 0 ≤ u x + v y) (x : α) :
    lowerEnvelope v x ≤ u x := by
  apply Finset.sup'_le
  intro y hy
  have h := huv x y (mem_lowerCone.mp hy)
  linarith

/-- **Finite Strassen monotone-coupling theorem for real weights.**  Here `μ`
is the upper law, `ν` the lower law, and a transport atom `(x,y)` is allowed
when `y ≤ x`.  No nonnegativity or monotonicity of test functions themselves
is required beyond monotonicity. -/
theorem exists_supported_marginals_of_monotone_expectations [Preorder α]
    (μ ν : α → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hν0 : ∀ x, 0 ≤ ν x)
    (hμsum : ∑ x, μ x = 1) (hνsum : ∑ x, ν x = 1)
    (hst : ∀ f : α → ℝ, Monotone f →
      (∑ x, ν x * f x) ≤ ∑ x, μ x * f x) :
    ∃ π : (α × α) → ℝ,
      (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧
      (∀ z, ¬ z.2 ≤ z.1 → π z = 0) ∧
      (∀ x, ∑ y, π (x, y) = μ x) ∧
      (∀ y, ∑ x, π (x, y) = ν y) := by
  classical
  let b : (α → ℝ) × (α → ℝ) := (μ, ν)
  let K : Set ((α × α) → ℝ) := supportedSimplex (fun x y => y ≤ x)
  by_cases hb : b ∈ marginalMap '' K
  · obtain ⟨π, hπK, hπ⟩ := hb
    refine ⟨π, hπK.1.1, hπK.1.2, hπK.2, ?_, ?_⟩
    · intro x
      exact congrFun (congrArg Prod.fst hπ) x
    · intro y
      exact congrFun (congrArg Prod.snd hπ) y
  · have hcompact : IsCompact (marginalMap '' K) := isCompact_image_marginalMap _
    have hclosed : IsClosed (marginalMap '' K) := hcompact.isClosed
    obtain ⟨F, c, hFb, hsep⟩ := geometric_hahn_banach_point_closed
      (convex_image_marginalMap _) hclosed hb
    let u : α → ℝ := fun x => F (Pi.single x 1, 0) - c / 2
    let v : α → ℝ := fun y => F (0, Pi.single y 1) - c / 2
    have huv : ∀ x y, y ≤ x → 0 ≤ u x + v y := by
      intro x y hyx
      have hsingle := hsep (marginalMap (Pi.single (M := fun _ : α × α => ℝ) (x, y) (1 : ℝ)))
        ⟨Pi.single (x, y) 1, single_mem_supportedSimplex hyx, rfl⟩
      rw [marginalMap_single] at hsingle
      have hadd : F (Pi.single x 1, Pi.single y 1) =
          F (Pi.single x 1, 0) + F (0, Pi.single y 1) := by
        calc
          F (Pi.single x 1, Pi.single y 1) =
              F ((Pi.single x 1, 0) + (0, Pi.single y 1)) := by simp
          _ = _ := map_add F _ _
      dsimp [u, v]
      linarith
    let f : α → ℝ := lowerEnvelope v
    have hf : Monotone f := monotone_lowerEnvelope v
    have hfu : ∀ x, f x ≤ u x := lowerEnvelope_le huv
    have hvf : ∀ x, -v x ≤ f x := neg_le_lowerEnvelope v
    have hμf : (∑ x, μ x * f x) ≤ ∑ x, μ x * u x := by
      apply Finset.sum_le_sum
      intro x _hx
      exact mul_le_mul_of_nonneg_left (hfu x) (hμ0 x)
    have hνf : (∑ x, ν x * (-v x)) ≤ ∑ x, ν x * f x := by
      apply Finset.sum_le_sum
      intro x _hx
      exact mul_le_mul_of_nonneg_left (hvf x) (hν0 x)
    have hνneg : (∑ x, ν x * (-v x)) = -∑ x, ν x * v x := by
      simp [mul_neg, Finset.sum_neg_distrib]
    have hnonneg : 0 ≤ (∑ x, μ x * u x) + ∑ x, ν x * v x := by
      have hordered := hst f hf
      rw [hνneg] at hνf
      linarith
    have htarget : F b = (∑ x, μ x * u x) + c + ∑ y, ν y * v y := by
      change F (μ, ν) = _
      rw [dual_prod_apply_eq_sum]
      have hfirst : (∑ x, μ x * F (Pi.single x 1, 0)) =
          (∑ x, μ x * u x) + c / 2 := by
        calc
          (∑ x, μ x * F (Pi.single x 1, 0)) =
              ∑ x, (μ x * u x + μ x * (c / 2)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            dsimp [u]
            ring
          _ = (∑ x, μ x * u x) + ∑ x, μ x * (c / 2) := Finset.sum_add_distrib
          _ = (∑ x, μ x * u x) + c / 2 := by
            rw [← Finset.sum_mul, hμsum, one_mul]
      have hsecond : (∑ y, ν y * F (0, Pi.single y 1)) =
          (∑ y, ν y * v y) + c / 2 := by
        calc
          (∑ y, ν y * F (0, Pi.single y 1)) =
              ∑ y, (ν y * v y + ν y * (c / 2)) := by
            apply Finset.sum_congr rfl
            intro y _hy
            dsimp [v]
            ring
          _ = (∑ y, ν y * v y) + ∑ y, ν y * (c / 2) := Finset.sum_add_distrib
          _ = (∑ y, ν y * v y) + c / 2 := by
            rw [← Finset.sum_mul, hνsum, one_mul]
      rw [hfirst, hsecond]
      ring
    dsimp [u, v] at hnonneg ⊢
    linarith

end LargestTypicalDegrees.Concentration.Phase9
