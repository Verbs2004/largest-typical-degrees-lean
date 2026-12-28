/-
Exact analytic and algebraic ingredients for the smoothed arcsine profile.
This module is independent of the project's main file so that it can be
compiled and reused while the discrete constructions are developed.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter intervalIntegral

namespace LargestTypicalDegrees

/-- The limiting particle density, extended by the vacuum values outside `[-2,2]`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ :=
  if x ≤ -2 then 1 else if 2 ≤ x then 0 else Real.arccos (x / 2) / Real.pi

@[simp] theorem arcsineDensity_neg_two : arcsineDensity (-2) = 1 := by
  simp [arcsineDensity]

@[simp] theorem arcsineDensity_two : arcsineDensity 2 = 0 := by
  simp [arcsineDensity]

@[simp] theorem arcsineDensity_zero : arcsineDensity 0 = 1 / 2 := by
  norm_num [arcsineDensity, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]

theorem arcsineDensity_of_le_neg_two {x : ℝ} (hx : x ≤ -2) :
    arcsineDensity x = 1 := by simp [arcsineDensity, hx]

theorem arcsineDensity_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    arcsineDensity x = 0 := by
  simp [arcsineDensity, hx, show ¬ x ≤ -2 by linarith]

theorem arcsineDensity_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2) 2) :
    arcsineDensity x = Real.arccos (x / 2) / Real.pi := by
  simp [arcsineDensity, not_le.mpr hx.1, not_le.mpr hx.2]

theorem arcsineDensity_neg (x : ℝ) :
    arcsineDensity (-x) = 1 - arcsineDensity x := by
  by_cases hx : x ≤ -2
  · have hnx : 2 ≤ -x := by linarith
    rw [arcsineDensity_of_le_neg_two hx, arcsineDensity_of_two_le hnx]
    norm_num
  by_cases hx' : 2 ≤ x
  · have hnx : -x ≤ -2 := by linarith
    rw [arcsineDensity_of_two_le hx', arcsineDensity_of_le_neg_two hnx]
    norm_num
  have hnx₁ : ¬ -x ≤ -2 := not_le.mpr (by linarith)
  have hnx₂ : ¬ 2 ≤ -x := not_le.mpr (by linarith)
  simp only [arcsineDensity, hx, hx', hnx₁, hnx₂, if_false, neg_div,
    Real.arccos_neg]
  field_simp [Real.pi_ne_zero]

theorem arcsineDensity_nonneg (x : ℝ) : 0 ≤ arcsineDensity x := by
  by_cases hx : x ≤ -2
  · simp [arcsineDensity, hx]
  by_cases hx' : 2 ≤ x
  · simp [arcsineDensity, hx, hx']
  · simp only [arcsineDensity, hx, hx', if_false]
    exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le

theorem arcsineDensity_le_one (x : ℝ) : arcsineDensity x ≤ 1 := by
  by_cases hx : x ≤ -2
  · simp [arcsineDensity, hx]
  by_cases hx' : 2 ≤ x
  · simp [arcsineDensity, hx, hx']
  · simp only [arcsineDensity, hx, hx', if_false]
    rw [div_le_one Real.pi_pos]
    exact Real.arccos_le_pi _

theorem arcsineDensity_mem (x : ℝ) : arcsineDensity x ∈ Set.Icc 0 1 :=
  ⟨arcsineDensity_nonneg x, arcsineDensity_le_one x⟩

theorem antitone_arcsineDensity : Antitone arcsineDensity := by
  intro x y hxy
  by_cases hx : x ≤ -2
  · rw [arcsineDensity_of_le_neg_two hx]
    exact arcsineDensity_le_one y
  by_cases hy : 2 ≤ y
  · rw [arcsineDensity_of_two_le hy]
    exact arcsineDensity_nonneg x
  have hdiv : x / 2 ≤ y / 2 := by linarith
  have hcos : Real.arccos (y / 2) ≤ Real.arccos (x / 2) :=
    Real.arccos_le_arccos hdiv
  by_cases hyneg : y ≤ -2
  · exact (hx (hxy.trans hyneg)).elim
  by_cases hx2 : 2 ≤ x
  · exact (hy (hx2.trans hxy)).elim
  simp only [arcsineDensity, hx, hy, hx2, hyneg, if_false]
  exact div_le_div_of_nonneg_right hcos Real.pi_pos.le

/-- Unit-cell smoothing of the arcsine density at scale `t`. -/
noncomputable def smoothedArcsine (t : ℝ) (i : ℤ) : ℝ :=
  ∫ y in (i : ℝ)..((i : ℝ) + 1), arcsineDensity (y / t)

/-- The finite-lag potential occurring in the first variation. -/
noncomputable def truncPotential (t : ℝ) (L : ℕ) (rho : ℤ → ℝ) (i : ℤ) : ℝ :=
  ((i : ℝ) + 1 / 2) * Real.log t +
    ∑ k ∈ Icc 1 L,
      (rho (i + (k : ℤ)) + rho (i - (k : ℤ)) - 1) * Real.log k

/-- Exact first difference of the truncated potential.  No summability or
vacuum hypothesis is needed. -/
theorem truncPotential_sub (t : ℝ) (L : ℕ) (rho : ℤ → ℝ) (i : ℤ) :
    truncPotential t L rho i - truncPotential t L rho (i - 1) =
      Real.log t - ∑ k ∈ Icc 1 L,
        ((rho (i + (k : ℤ) - 1) - rho (i + (k : ℤ))) +
          (rho (i - (k : ℤ) - 1) - rho (i - (k : ℤ)))) * Real.log k := by
  unfold truncPotential
  have hc : ((i : ℝ) + 1 / 2) * Real.log t -
      (((i - 1 : ℤ) : ℝ) + 1 / 2) * Real.log t = Real.log t := by
    push_cast
    ring
  calc
    _ = (((i : ℝ) + 1 / 2) * Real.log t -
        (((i - 1 : ℤ) : ℝ) + 1 / 2) * Real.log t) +
        ∑ k ∈ Icc 1 L,
          ((rho (i + (k : ℤ)) + rho (i - (k : ℤ)) - 1) * Real.log k -
            (rho (i - 1 + (k : ℤ)) + rho (i - 1 - (k : ℤ)) - 1) * Real.log k) := by
      rw [sum_sub_distrib]
      ring
    _ = Real.log t - ∑ k ∈ Icc 1 L,
        ((rho (i + (k : ℤ) - 1) - rho (i + (k : ℤ))) +
          (rho (i - (k : ℤ) - 1) - rho (i - (k : ℤ)))) * Real.log k := by
      rw [hc]
      congr 1
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      have hp : i - 1 + (k : ℤ) = i + (k : ℤ) - 1 := by ring
      have hm : i - 1 - (k : ℤ) = i - (k : ℤ) - 1 := by ring
      rw [hp, hm]
      ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The vacuum Maya profile. -/
noncomputable def vacuumProfile (i : ℤ) : ℝ := if i < 0 then 1 else 0

/-- Logarithmic distance on integer sites, with `log 0 = 0`. -/
noncomputable def logDist (i j : ℤ) : ℝ := Real.log |(i : ℝ) - (j : ℝ)|

@[simp] theorem logDist_self (i : ℤ) : logDist i i = 0 := by
  simp [logDist]

theorem logDist_comm (i j : ℤ) : logDist i j = logDist j i := by
  unfold logDist
  rw [show (i : ℝ) - (j : ℝ) = -((j : ℝ) - (i : ℝ)) by ring, abs_neg]

/-- Sum over ordered pairs `j < i`. -/
noncomputable def lowerInteraction (s : Finset ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if j < i then F i j else 0

/-- Sum over ordered pairs `i < j`. -/
noncomputable def upperInteraction (s : Finset ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then F i j else 0

theorem lowerInteraction_congr {s : Finset ℤ} {F G : ℤ → ℤ → ℝ}
    (h : ∀ i j, F i j = G i j) : lowerInteraction s F = lowerInteraction s G := by
  unfold lowerInteraction
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h]

theorem upperInteraction_congr {s : Finset ℤ} {F G : ℤ → ℤ → ℝ}
    (h : ∀ i j, F i j = G i j) : upperInteraction s F = upperInteraction s G := by
  unfold upperInteraction
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h]

theorem lowerInteraction_add (s : Finset ℤ) (F G : ℤ → ℤ → ℝ) :
    lowerInteraction s (fun i j => F i j + G i j) =
      lowerInteraction s F + lowerInteraction s G := by
  unfold lowerInteraction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j < i <;> simp [h]

theorem lowerInteraction_neg (s : Finset ℤ) (F : ℤ → ℤ → ℝ) :
    lowerInteraction s (fun i j => -F i j) = -lowerInteraction s F := by
  unfold lowerInteraction
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j < i <;> simp [h]

theorem upperInteraction_add (s : Finset ℤ) (F G : ℤ → ℤ → ℝ) :
    upperInteraction s (fun i j => F i j + G i j) =
      upperInteraction s F + upperInteraction s G := by
  unfold upperInteraction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : i < j <;> simp [h]

/-- Reversing the two summation indices turns an upper-triangular sum into a
lower-triangular sum. -/
theorem upperInteraction_eq_lower_flip (s : Finset ℤ) (F : ℤ → ℤ → ℝ) :
    upperInteraction s F = lowerInteraction s (fun i j => F j i) := by
  unfold upperInteraction lowerInteraction
  calc
    (∑ i ∈ s, ∑ j ∈ s, if i < j then F i j else 0) =
        ∑ j ∈ s, ∑ i ∈ s, if i < j then F i j else 0 := sum_comm
    _ = ∑ i ∈ s, ∑ j ∈ s, if j < i then F j i else 0 := rfl

/-- The finite profile energy, written as a linear part, a linear interaction,
and a quadratic interaction. -/
noncomputable def profileEnergy (s : Finset ℤ) (t : ℝ) (v : ℤ → ℝ) : ℝ :=
  t ^ 2 - 2 * Real.log t * (∑ i ∈ s, ((i : ℝ) + 1 / 2) * (v i - vacuumProfile i)) +
    2 * lowerInteraction s (fun i j => v i * logDist i j) -
    2 * lowerInteraction s (fun i j => v i * v j * logDist i j)

/-- The coefficient of the linear term in the first variation. -/
noncomputable def pairPotential (s : Finset ℤ) (t : ℝ) (rho : ℤ → ℝ) (i : ℤ) : ℝ :=
  ((i : ℝ) + 1 / 2) * Real.log t -
    (∑ j ∈ s, if j < i then (1 - rho j) * logDist i j else 0) +
    (∑ j ∈ s, if i < j then rho j * logDist i j else 0)

/-- The profile energy agrees with the particle--hole formula. -/
theorem profileEnergy_eq_particleHole (s : Finset ℤ) (t : ℝ) (v : ℤ → ℝ) :
    profileEnergy s t v =
      t ^ 2 - 2 * Real.log t *
          (∑ i ∈ s, ((i : ℝ) + 1 / 2) * (v i - vacuumProfile i)) +
        2 * lowerInteraction s (fun i j => v i * (1 - v j) * logDist i j) := by
  unfold profileEnergy
  have h : lowerInteraction s (fun i j => v i * (1 - v j) * logDist i j) =
      lowerInteraction s (fun i j => v i * logDist i j) -
        lowerInteraction s (fun i j => v i * v j * logDist i j) := by
    calc
      _ = lowerInteraction s
          (fun i j => v i * logDist i j + -(v i * v j * logDist i j)) := by
        apply lowerInteraction_congr
        intro i j
        ring
      _ = _ := by
        rw [lowerInteraction_add, lowerInteraction_neg]
        ring
  rw [h]
  ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

theorem lowerInteraction_mul_right (s : Finset ℤ) (x : ℤ → ℝ) (F : ℤ → ℤ → ℝ) :
    lowerInteraction s (fun i j => x i * F i j) =
      ∑ i ∈ s, (∑ j ∈ s, if j < i then F i j else 0) * x i := by
  unfold lowerInteraction
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  by_cases h : j < i <;> simp [h, mul_comm]

theorem upperInteraction_mul_right (s : Finset ℤ) (x : ℤ → ℝ) (F : ℤ → ℤ → ℝ) :
    upperInteraction s (fun i j => x i * F i j) =
      ∑ i ∈ s, (∑ j ∈ s, if i < j then F i j else 0) * x i := by
  unfold upperInteraction
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  by_cases h : i < j <;> simp [h, mul_comm]

/-- Summing the pair potential against a perturbation gives exactly the three
linear terms in the expansion of the energy. -/
theorem sum_pairPotential_mul (s : Finset ℤ) (t : ℝ) (rho x : ℤ → ℝ) :
    (∑ i ∈ s, pairPotential s t rho i * x i) =
      Real.log t * (∑ i ∈ s, ((i : ℝ) + 1 / 2) * x i) -
        lowerInteraction s (fun i j => x i * (1 - rho j) * logDist i j) +
        lowerInteraction s (fun i j => rho i * x j * logDist i j) := by
  have hlin : (∑ i ∈ s, (((i : ℝ) + 1 / 2) * Real.log t) * x i) =
      Real.log t * (∑ i ∈ s, ((i : ℝ) + 1 / 2) * x i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have hu : upperInteraction s (fun i j => x i * (rho j * logDist i j)) =
      lowerInteraction s (fun i j => rho i * x j * logDist i j) := by
    rw [upperInteraction_eq_lower_flip]
    apply lowerInteraction_congr
    intro i j
    rw [logDist_comm]
    ring
  have hshape : lowerInteraction s (fun i j => x i * ((1 - rho j) * logDist i j)) =
      lowerInteraction s (fun i j => x i * (1 - rho j) * logDist i j) := by
    apply lowerInteraction_congr
    intro i j
    ring
  calc
    (∑ i ∈ s, pairPotential s t rho i * x i) =
        (∑ i ∈ s, (((i : ℝ) + 1 / 2) * Real.log t) * x i) -
          (∑ i ∈ s, (∑ j ∈ s,
            if j < i then (1 - rho j) * logDist i j else 0) * x i) +
          (∑ i ∈ s, (∑ j ∈ s,
            if i < j then rho j * logDist i j else 0) * x i) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      unfold pairPotential
      ring
    _ = Real.log t * (∑ i ∈ s, ((i : ℝ) + 1 / 2) * x i) -
        lowerInteraction s (fun i j => x i * (1 - rho j) * logDist i j) +
        lowerInteraction s (fun i j => rho i * x j * logDist i j) := by
      rw [← lowerInteraction_mul_right, ← upperInteraction_mul_right, hu, hlin, hshape]

/-- Exact algebraic first variation about an arbitrary reference profile on an
arbitrary finite box. -/
theorem profileEnergy_sub_eq_firstVariation (s : Finset ℤ) (t : ℝ)
    (rho x : ℤ → ℝ) :
    profileEnergy s t (fun i => rho i + x i) - profileEnergy s t rho =
      -2 * (∑ i ∈ s, pairPotential s t rho i * x i) -
        2 * lowerInteraction s (fun i j => x i * x j * logDist i j) := by
  have hmass :
      (∑ i ∈ s, ((i : ℝ) + 1 / 2) * (rho i + x i - vacuumProfile i)) =
        (∑ i ∈ s, ((i : ℝ) + 1 / 2) * (rho i - vacuumProfile i)) +
        ∑ i ∈ s, ((i : ℝ) + 1 / 2) * x i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have hlin : lowerInteraction s (fun i j => (rho i + x i) * logDist i j) =
      lowerInteraction s (fun i j => rho i * logDist i j) +
        lowerInteraction s (fun i j => x i * logDist i j) := by
    calc
      _ = lowerInteraction s
          (fun i j => rho i * logDist i j + x i * logDist i j) := by
        apply lowerInteraction_congr
        intro i j
        ring
      _ = _ := lowerInteraction_add _ _ _
  have hquad : lowerInteraction s
        (fun i j => (rho i + x i) * (rho j + x j) * logDist i j) =
      lowerInteraction s (fun i j => rho i * rho j * logDist i j) +
        lowerInteraction s (fun i j => x i * rho j * logDist i j) +
        lowerInteraction s (fun i j => rho i * x j * logDist i j) +
        lowerInteraction s (fun i j => x i * x j * logDist i j) := by
    calc
      _ = lowerInteraction s (fun i j =>
          (rho i * rho j * logDist i j + x i * rho j * logDist i j +
            rho i * x j * logDist i j) + x i * x j * logDist i j) := by
        apply lowerInteraction_congr
        intro i j
        ring
      _ = _ := by rw [lowerInteraction_add, lowerInteraction_add, lowerInteraction_add]
  rw [sum_pairPotential_mul]
  unfold profileEnergy
  rw [hmass, hlin, hquad]
  have hfactor : lowerInteraction s (fun i j => x i * logDist i j) -
        lowerInteraction s (fun i j => x i * rho j * logDist i j) =
      lowerInteraction s (fun i j => x i * (1 - rho j) * logDist i j) := by
    calc
      _ = lowerInteraction s
          (fun i j => x i * logDist i j + -(x i * rho j * logDist i j)) := by
        rw [lowerInteraction_add, lowerInteraction_neg]
        ring
      _ = _ := by
        apply lowerInteraction_congr
        intro i j
        ring
  linear_combination 2 * hfactor

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The symmetric logarithmic quadratic form on a finite box. -/
noncomputable def fullLogQuadratic (s : Finset ℤ) (x : ℤ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, logDist i j * x i * x j

/-- The diagonal vanishes, so the symmetric quadratic form is twice its
lower-triangular part. -/
theorem fullLogQuadratic_eq_two_lower (s : Finset ℤ) (x : ℤ → ℝ) :
    fullLogQuadratic s x =
      2 * lowerInteraction s (fun i j => x i * x j * logDist i j) := by
  have huv : upperInteraction s (fun i j => x i * x j * logDist i j) =
      lowerInteraction s (fun i j => x i * x j * logDist i j) := by
    rw [upperInteraction_eq_lower_flip]
    apply lowerInteraction_congr
    intro i j
    rw [logDist_comm]
    ring
  unfold fullLogQuadratic
  calc
    (∑ i ∈ s, ∑ j ∈ s, logDist i j * x i * x j) =
        lowerInteraction s (fun i j => x i * x j * logDist i j) +
          upperInteraction s (fun i j => x i * x j * logDist i j) := by
      unfold lowerInteraction upperInteraction
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      by_cases hji : j < i
      · have hij : ¬ i < j := by omega
        simp [hji, hij]
        ring
      · by_cases hij : i < j
        · simp [hji, hij]
          ring
        · have heq : i = j := by omega
          subst j
          simp
    _ = _ := by rw [huv]; ring

/-- First variation with the symmetric quadratic form, exactly as in the
paper's expansion of `Y`. -/
theorem profileEnergy_sub_eq_firstVariation_full (s : Finset ℤ) (t : ℝ)
    (rho x : ℤ → ℝ) :
    profileEnergy s t (fun i => rho i + x i) - profileEnergy s t rho =
      -2 * (∑ i ∈ s, pairPotential s t rho i * x i) - fullLogQuadratic s x := by
  rw [fullLogQuadratic_eq_two_lower]
  exact profileEnergy_sub_eq_firstVariation s t rho x

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- Integer box used for the finite first-variation formulas. -/
noncomputable def cellBox (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)

/-- Reindex the lower-triangular sum by positive lag, retaining precisely the
lags whose translated endpoint stays in the box. -/
theorem lower_cellBox_eq_filteredLag (N : ℕ) (i : ℤ) (hi : i ∈ cellBox N)
    (F : ℤ → ℝ) :
    (∑ j ∈ cellBox N, if j < i then F j else 0) =
      ∑ k ∈ ((Icc 1 (2 * N) : Finset ℕ).filter
        (fun (k : ℕ) => i - (k : ℤ) ∈ cellBox N)),
        F (i - (k : ℤ)) := by
  classical
  calc
    _ = ∑ j ∈ (cellBox N).filter (fun j => j < i), F j := by rw [sum_filter]
    _ = _ := by
      apply Finset.sum_bij (fun j _ => (i - j).toNat)
      · intro j hj
        have hj' := mem_filter.mp hj
        have hb := mem_Icc.mp hj'.1
        have hi' := mem_Icc.mp hi
        have hkcast : ((i - j).toNat : ℤ) = i - j :=
          Int.toNat_of_nonneg (by omega)
        apply mem_filter.mpr
        constructor
        · apply mem_Icc.mpr
          constructor <;> omega
        · rw [hkcast]
          simpa using hj'.1
      · intro a ha b hb hab
        have ha' := mem_filter.mp ha
        have hb' := mem_filter.mp hb
        have hac : ((i - a).toNat : ℤ) = i - a :=
          Int.toNat_of_nonneg (by omega)
        have hbc : ((i - b).toNat : ℤ) = i - b :=
          Int.toNat_of_nonneg (by omega)
        have hab' : ((i - a).toNat : ℤ) = ((i - b).toNat : ℤ) := by
          exact congrArg (fun k : ℕ => (k : ℤ)) hab
        rw [hac, hbc] at hab'
        omega
      · intro k hk
        have hk' := mem_filter.mp hk
        have hkrange := mem_Icc.mp hk'.1
        refine ⟨i - (k : ℤ), ?_, ?_⟩
        · apply mem_filter.mpr
          refine ⟨hk'.2, ?_⟩
          omega
        · simp
      · intro j hj
        have hj' := mem_filter.mp hj
        have hkcast : ((i - j).toNat : ℤ) = i - j :=
          Int.toNat_of_nonneg (by omega)
        simp [hkcast]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- Reindex the upper-triangular sum by positive lag. -/
theorem upper_cellBox_eq_filteredLag (N : ℕ) (i : ℤ) (hi : i ∈ cellBox N)
    (F : ℤ → ℝ) :
    (∑ j ∈ cellBox N, if i < j then F j else 0) =
      ∑ k ∈ ((Icc 1 (2 * N) : Finset ℕ).filter
        (fun (k : ℕ) => i + (k : ℤ) ∈ cellBox N)), F (i + (k : ℤ)) := by
  classical
  calc
    _ = ∑ j ∈ (cellBox N).filter (fun j => i < j), F j := by rw [sum_filter]
    _ = _ := by
      apply Finset.sum_bij (fun j _ => (j - i).toNat)
      · intro j hj
        have hj' := mem_filter.mp hj
        have hb := mem_Icc.mp hj'.1
        have hi' := mem_Icc.mp hi
        have hkcast : ((j - i).toNat : ℤ) = j - i :=
          Int.toNat_of_nonneg (by omega)
        apply mem_filter.mpr
        constructor
        · apply mem_Icc.mpr
          constructor <;> omega
        · rw [hkcast]
          simpa using hj'.1
      · intro a ha b hb hab
        have ha' := mem_filter.mp ha
        have hb' := mem_filter.mp hb
        have hac : ((a - i).toNat : ℤ) = a - i :=
          Int.toNat_of_nonneg (by omega)
        have hbc : ((b - i).toNat : ℤ) = b - i :=
          Int.toNat_of_nonneg (by omega)
        have hab' : ((a - i).toNat : ℤ) = ((b - i).toNat : ℤ) := by
          exact congrArg (fun k : ℕ => (k : ℤ)) hab
        rw [hac, hbc] at hab'
        omega
      · intro k hk
        have hk' := mem_filter.mp hk
        have hkrange := mem_Icc.mp hk'.1
        refine ⟨i + (k : ℤ), ?_, ?_⟩
        · apply mem_filter.mpr
          refine ⟨hk'.2, ?_⟩
          omega
        · simp
      · intro j hj
        have hj' := mem_filter.mp hj
        have hkcast : ((j - i).toNat : ℤ) = j - i :=
          Int.toNat_of_nonneg (by omega)
        simp [hkcast]

theorem logDist_sub_natCast (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    logDist i (i - (k : ℤ)) = Real.log k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold logDist
  have heq : (i : ℝ) - ((i - (k : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
    push_cast
    ring
  rw [heq, abs_of_pos hkpos]

theorem logDist_add_natCast (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    logDist i (i + (k : ℤ)) = Real.log k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold logDist
  have heq : (i : ℝ) - ((i + (k : ℤ) : ℤ) : ℝ) = -(k : ℝ) := by
    push_cast
    ring
  rw [heq, abs_neg, abs_of_pos hkpos]

/-- Lower potential sum in lag coordinates.  Terms whose translated endpoint
leaves the box vanish by the vacuum assumption. -/
theorem lower_cellBox_potential_eq_lag (N : ℕ) (i : ℤ) (hi : i ∈ cellBox N)
    (rho : ℤ → ℝ) (hrho : ∀ j, j ∉ cellBox N → rho j = vacuumProfile j) :
    (∑ j ∈ cellBox N, if j < i then (1 - rho j) * logDist i j else 0) =
      ∑ k ∈ Icc 1 (2 * N), (1 - rho (i - (k : ℤ))) * Real.log k := by
  classical
  rw [lower_cellBox_eq_filteredLag N i hi]
  calc
    _ = ∑ k ∈ Icc 1 (2 * N), (1 - rho (i - (k : ℤ))) * logDist i (i - (k : ℤ)) := by
      apply sum_subset (filter_subset _ _)
      intro k hk hknot
      have hkrange := mem_Icc.mp hk
      have hi' := mem_Icc.mp hi
      simp only [mem_filter, hk, true_and] at hknot
      have hbelow : i - (k : ℤ) < 0 := by
        simp only [cellBox, mem_Icc] at hknot
        omega
      rw [hrho _ hknot]
      simp [vacuumProfile, hbelow]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [logDist_sub_natCast i (mem_Icc.mp hk).1]

/-- Upper potential sum in lag coordinates. -/
theorem upper_cellBox_potential_eq_lag (N : ℕ) (i : ℤ) (hi : i ∈ cellBox N)
    (rho : ℤ → ℝ) (hrho : ∀ j, j ∉ cellBox N → rho j = vacuumProfile j) :
    (∑ j ∈ cellBox N, if i < j then rho j * logDist i j else 0) =
      ∑ k ∈ Icc 1 (2 * N), rho (i + (k : ℤ)) * Real.log k := by
  classical
  rw [upper_cellBox_eq_filteredLag N i hi]
  calc
    _ = ∑ k ∈ Icc 1 (2 * N), rho (i + (k : ℤ)) * logDist i (i + (k : ℤ)) := by
      apply sum_subset (filter_subset _ _)
      intro k hk hknot
      have hkrange := mem_Icc.mp hk
      have hi' := mem_Icc.mp hi
      simp only [mem_filter, hk, true_and] at hknot
      have habove : 0 < i + (k : ℤ) := by
        simp only [cellBox, mem_Icc] at hknot
        omega
      rw [hrho _ hknot]
      simp [vacuumProfile, not_lt_of_ge habove.le]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [logDist_add_natCast i (mem_Icc.mp hk).1]

/-- On a box containing the non-vacuum part of the profile, the pair-indexed
potential is exactly the truncated lag potential. -/
theorem pairPotential_cellBox_eq_truncPotential (N : ℕ) (t : ℝ) (rho : ℤ → ℝ)
    (i : ℤ) (hi : i ∈ cellBox N)
    (hrho : ∀ j, j ∉ cellBox N → rho j = vacuumProfile j) :
    pairPotential (cellBox N) t rho i = truncPotential t (2 * N) rho i := by
  unfold pairPotential truncPotential
  rw [lower_cellBox_potential_eq_lag N i hi rho hrho,
    upper_cellBox_potential_eq_lag N i hi rho hrho]
  calc
    _ = ((i : ℝ) + 1 / 2) * Real.log t +
        (-(∑ k ∈ Icc 1 (2 * N), (1 - rho (i - (k : ℤ))) * Real.log k) +
          ∑ k ∈ Icc 1 (2 * N), rho (i + (k : ℤ)) * Real.log k) := by ring
    _ = _ := by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro k hk
      ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The finite-box hook-energy expansion with the paper's lag-indexed
potential, for a profile equal to the vacuum outside the box. -/
theorem profileEnergy_sub_eq_truncFirstVariation (N : ℕ) (t : ℝ)
    (rho x : ℤ → ℝ) (hrho : ∀ j, j ∉ cellBox N → rho j = vacuumProfile j) :
    profileEnergy (cellBox N) t (fun i => rho i + x i) -
        profileEnergy (cellBox N) t rho =
      -2 * (∑ i ∈ cellBox N, truncPotential t (2 * N) rho i * x i) -
        fullLogQuadratic (cellBox N) x := by
  rw [profileEnergy_sub_eq_firstVariation_full]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [pairPotential_cellBox_eq_truncPotential N t rho i hi hrho]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The extended arcsine density is continuous, including at `±2`. -/
theorem continuous_arcsineDensity : Continuous arcsineDensity := by
  have hinner : Continuous (fun x : ℝ =>
      if 2 ≤ x then 0 else Real.arccos (x / 2) / Real.pi) := by
    refine Continuous.if_le (f := fun _ : ℝ => (2 : ℝ)) (g := fun x : ℝ => x)
      (f' := fun _ : ℝ => (0 : ℝ))
      (g' := fun x : ℝ => Real.arccos (x / 2) / Real.pi) continuous_const
      ((Real.continuous_arccos.comp (continuous_id.div_const 2)).div_const Real.pi)
      continuous_const continuous_id ?_
    intro x hx
    have hx' : x = 2 := hx.symm
    subst x
    norm_num [Real.arccos_one]
  unfold arcsineDensity
  refine Continuous.if_le (f := fun x : ℝ => x) (g := fun _ : ℝ => (-2 : ℝ))
    (f' := fun _ : ℝ => (1 : ℝ)) (g' := fun x : ℝ =>
      if 2 ≤ x then 0 else Real.arccos (x / 2) / Real.pi)
    continuous_const hinner continuous_id continuous_const ?_
  intro x hx
  have hx' : x = -2 := hx
  subst x
  norm_num [Real.arccos_neg_one]

theorem intervalIntegrable_arcsineDensity_div (t a b : ℝ) :
    IntervalIntegrable (fun y => arcsineDensity (y / t)) MeasureTheory.volume a b :=
  (continuous_arcsineDensity.comp (continuous_id.div_const t)).intervalIntegrable a b

@[simp] theorem smoothedArcsine_zero_scale (i : ℤ) : smoothedArcsine 0 i = 1 / 2 := by
  unfold smoothedArcsine
  simp

theorem smoothedArcsine_nonneg (t : ℝ) (i : ℤ) : 0 ≤ smoothedArcsine t i := by
  unfold smoothedArcsine
  apply integral_nonneg (by norm_num : (i : ℝ) ≤ (i : ℝ) + 1)
  intro y hy
  exact arcsineDensity_nonneg _

theorem smoothedArcsine_le_one (t : ℝ) (i : ℤ) : smoothedArcsine t i ≤ 1 := by
  unfold smoothedArcsine
  calc
    _ ≤ ∫ _y in (i : ℝ)..((i : ℝ) + 1), (1 : ℝ) := by
      apply integral_mono_on (by norm_num : (i : ℝ) ≤ (i : ℝ) + 1)
        (intervalIntegrable_arcsineDensity_div t _ _) intervalIntegrable_const
      intro y hy
      exact arcsineDensity_le_one _
    _ = 1 := by simp

/-- Reflection symmetry of the smoothed profile. -/
theorem smoothedArcsine_reflect (t : ℝ) (i : ℤ) :
    smoothedArcsine t (-1 - i) = 1 - smoothedArcsine t i := by
  have hreflect :
      (∫ y in ((-1 - i : ℤ) : ℝ)..((-i : ℤ) : ℝ), arcsineDensity ((-y) / t)) =
        ∫ y in (i : ℝ)..((i : ℝ) + 1), arcsineDensity (y / t) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ => arcsineDensity (y / t)) 0
      (a := ((-1 - i : ℤ) : ℝ)) (b := ((-i : ℤ) : ℝ))
    have he₁ : 0 - ((-i : ℤ) : ℝ) = (i : ℝ) := by
      push_cast
      ring
    have he₂ : 0 - ((-1 - i : ℤ) : ℝ) = (i : ℝ) + 1 := by
      push_cast
      ring
    rw [he₁, he₂] at h
    simpa only [zero_sub] using h
  have hidx : ((-1 - i : ℤ) : ℝ) + 1 = ((-i : ℤ) : ℝ) := by
    push_cast
    ring
  unfold smoothedArcsine
  rw [hidx]
  calc
    _ = ∫ y in ((-1 - i : ℤ) : ℝ)..((-i : ℤ) : ℝ),
        (1 - arcsineDensity ((-y) / t)) := by
      apply integral_congr
      intro y hy
      change arcsineDensity (y / t) = 1 - arcsineDensity (-y / t)
      convert arcsineDensity_neg (-y / t) using 1
      all_goals ring_nf
    _ = (∫ _y in ((-1 - i : ℤ) : ℝ)..((-i : ℤ) : ℝ), (1 : ℝ)) -
        ∫ y in ((-1 - i : ℤ) : ℝ)..((-i : ℤ) : ℝ), arcsineDensity ((-y) / t) := by
      rw [integral_sub intervalIntegrable_const]
      exact (continuous_arcsineDensity.comp
        ((continuous_neg).div_const t)).intervalIntegrable _ _
    _ = 1 - ∫ y in (i : ℝ)..((i : ℝ) + 1), arcsineDensity (y / t) := by
      rw [hreflect]
      simp
      ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The smoothed profile vanishes at and to the right of the support ceiling. -/
theorem smoothedArcsine_eq_zero_of_ceil_le {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : ⌈2 * t⌉ ≤ i) : smoothedArcsine t i = 0 := by
  unfold smoothedArcsine
  calc
    _ = ∫ _y in (i : ℝ)..((i : ℝ) + 1), (0 : ℝ) := by
      apply integral_congr
      intro y hy
      have hyI : y ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
        simpa [Set.uIcc_of_le (by norm_num : (i : ℝ) ≤ (i : ℝ) + 1)] using hy
      apply arcsineDensity_of_two_le
      rw [le_div_iff₀ ht]
      exact (Int.ceil_le.mp hi).trans hyI.1
    _ = 0 := by simp

/-- The smoothed profile is one strictly to the left of the support ceiling. -/
theorem smoothedArcsine_eq_one_of_lt_neg_ceil {t : ℝ} (ht : 0 < t) {i : ℤ}
    (hi : i < -⌈2 * t⌉) : smoothedArcsine t i = 1 := by
  have hi' : i + 1 ≤ -⌈2 * t⌉ := by omega
  have hicast : (i : ℝ) + 1 ≤ -((⌈2 * t⌉ : ℤ) : ℝ) := by exact_mod_cast hi'
  have htceil : 2 * t ≤ ((⌈2 * t⌉ : ℤ) : ℝ) := Int.le_ceil _
  unfold smoothedArcsine
  calc
    _ = ∫ _y in (i : ℝ)..((i : ℝ) + 1), (1 : ℝ) := by
      apply integral_congr
      intro y hy
      have hyI : y ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
        simpa [Set.uIcc_of_le (by norm_num : (i : ℝ) ≤ (i : ℝ) + 1)] using hy
      apply arcsineDensity_of_le_neg_two
      rw [div_le_iff₀ ht]
      have hy_le : y ≤ (i : ℝ) + 1 := hyI.2
      linarith
    _ = 1 := by simp

end LargestTypicalDegrees
