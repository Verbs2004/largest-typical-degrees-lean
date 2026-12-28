/-
The BOO `L`-kernel on modified Frobenius coordinates and its atom determinant.
-/
import MayaDefects
import BlockDeterminant
import CauchyDeterminant
import CanonicalDimensionAdapter
import ProjectionDeterminantalLaw

namespace LargestTypicalDegrees

open scoped BigOperators Matrix
open Finset
open Concentration

attribute [local instance] Classical.propDecidable

/-- The two signed sequences of modified Frobenius coordinates. -/
def modifiedFrobeniusSite (μ : YoungDiagram) : (Fin (durfeeSize μ) ⊕ Fin (durfeeSize μ)) → ℤ
  | Sum.inl i => beta μ i
  | Sum.inr c => gamma μ c

lemma modifiedFrobeniusSite_mem (μ : YoungDiagram)
    (s : Fin (durfeeSize μ) ⊕ Fin (durfeeSize μ)) :
    modifiedFrobeniusSite μ s ∈ mayaDefectSites μ := by
  cases s with
  | inl i => exact mem_mayaDefectSites.mpr (Or.inl ⟨i, i.isLt, rfl⟩)
  | inr c => exact mem_mayaDefectSites.mpr (Or.inr ⟨c, c.isLt, rfl⟩)

/-- Canonical enumeration of the modified Frobenius sites. -/
noncomputable def modifiedFrobeniusEquiv (μ : YoungDiagram) :
    (Fin (durfeeSize μ) ⊕ Fin (durfeeSize μ)) ≃ mayaDefectSites μ :=
  Equiv.ofBijective
    (fun s => (⟨modifiedFrobeniusSite μ s, modifiedFrobeniusSite_mem μ s⟩ : mayaDefectSites μ))
    ⟨by
      intro a b hab
      have hv := congrArg (fun z : mayaDefectSites μ => (z : ℤ)) hab
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          have h : beta μ i = beta μ j := hv
          exact congrArg Sum.inl (Fin.ext ((beta_strictAnti μ).injective h))
        | inr c => exact (beta_ne_gamma μ i c hv).elim
      | inr c =>
        cases b with
        | inl i => exact (beta_ne_gamma μ i c hv.symm).elim
        | inr d =>
          have h : gamma μ c = gamma μ d := hv
          exact congrArg Sum.inr (Fin.ext ((gamma_strictMono μ).injective h)),
      by
      intro z
      rcases mem_mayaDefectSites.mp z.2 with (⟨r, hr, hb⟩ | ⟨c, hc, hg⟩)
      · exact ⟨Sum.inl ⟨r, hr⟩, Subtype.ext hb⟩
      · exact ⟨Sum.inr ⟨c, hc⟩, Subtype.ext hg⟩⟩

/-- The cross block of BOO's `L`-kernel with `t = sqrt θ`. -/
noncomputable def booLCross (μ : YoungDiagram) (t : ℝ) : Matrix (Fin (durfeeSize μ)) (Fin (durfeeSize μ)) ℝ :=
  fun i j => t ^ (frobeniusArm μ i + frobeniusLeg μ j + 1) /
    (((frobeniusArm μ i + frobeniusLeg μ j + 1 : ℕ) : ℝ) *
      (Nat.factorial (frobeniusArm μ i) : ℝ) * (Nat.factorial (frobeniusLeg μ j) : ℝ))

/-- The same cross block without the scalar power. -/
noncomputable def booBaseCross (μ : YoungDiagram) : Matrix (Fin (durfeeSize μ)) (Fin (durfeeSize μ)) ℝ :=
  fun i j => 1 /
    (((frobeniusArm μ i + frobeniusLeg μ j + 1 : ℕ) : ℝ) *
      (Nat.factorial (frobeniusArm μ i) : ℝ) * (Nat.factorial (frobeniusLeg μ j) : ℝ))

/-- BOO's full off-diagonal `L`-kernel on integer Maya sites. -/
noncomputable def booLSite (t : ℝ) (i j : ℤ) : ℝ :=
  if 0 ≤ i then
    if j < 0 then
      t ^ (i - j).toNat / (((i - j : ℤ) : ℝ) * (i.toNat.factorial : ℝ) *
        ((-j - 1).toNat.factorial : ℝ))
    else 0
  else
    if 0 ≤ j then
      t ^ (j - i).toNat / (((i - j : ℤ) : ℝ) * ((-i - 1).toNat.factorial : ℝ) *
        (j.toNat.factorial : ℝ))
    else 0

lemma booLSite_skew (t : ℝ) (i j : ℤ) : booLSite t i j = -booLSite t j i := by
  by_cases hi : 0 ≤ i
  · have hiN : ¬ i < 0 := not_lt_of_ge hi
    by_cases hj : 0 ≤ j
    · have hjN : ¬ j < 0 := not_lt_of_ge hj
      simp [booLSite, hiN, hjN, hi, hj]
    · have hjN : j < 0 := lt_of_not_ge hj
      simp [booLSite, hiN, hjN, hi, hj, div_eq_mul_inv]
      rw [show (j : ℝ) - i = -(i - j) by ring, inv_neg]
      ring
  · have hiN : i < 0 := lt_of_not_ge hi
    by_cases hj : 0 ≤ j
    · have hjN : ¬ j < 0 := not_lt_of_ge hj
      simp [booLSite, hiN, hjN, hi, hj, div_eq_mul_inv]
      rw [show (j : ℝ) - i = -(i - j) by ring, inv_neg]
      ring
    · have hjN : j < 0 := lt_of_not_ge hj
      simp [booLSite, hiN, hjN, hi, hj]

lemma booLSite_beta_gamma {μ : YoungDiagram} {i j : Fin (durfeeSize μ)} (t : ℝ) :
    booLSite t (beta μ i) (gamma μ j) = booLCross μ t i j := by
  have hb := beta_nonneg_of_lt_durfeeSize i.isLt
  have hg := gamma_neg_of_lt_durfeeSize j.isLt
  have hdist : beta μ i - gamma μ j =
      ((frobeniusArm μ i + frobeniusLeg μ j + 1 : ℕ) : ℤ) := by
    rw [beta_eq_frobeniusArm_of_lt i.isLt,
      gamma_eq_neg_frobeniusLeg_sub_one_of_lt j.isLt]
    push_cast
    ring
  have hdistNat : (beta μ i - gamma μ j).toNat =
      frobeniusArm μ i + frobeniusLeg μ j + 1 := by
    rw [hdist]
    norm_cast
  simp only [booLSite, hb, hg, if_pos, booLCross, hdistNat]
  rw [beta_eq_frobeniusArm_of_lt i.isLt,
    gamma_eq_neg_frobeniusLeg_sub_one_of_lt j.isLt]
  simp [Int.toNat_natCast, Nat.cast_add, Nat.cast_one]
  ring

lemma booLSite_gamma_beta {μ : YoungDiagram} {i j : Fin (durfeeSize μ)} (t : ℝ) :
    booLSite t (gamma μ i) (beta μ j) = -booLCross μ t j i := by
  rw [booLSite_skew, booLSite_beta_gamma]

lemma booLSite_beta_beta {μ : YoungDiagram} {i j : Fin (durfeeSize μ)} (t : ℝ) :
    booLSite t (beta μ i) (beta μ j) = 0 := by
  have hbi := beta_nonneg_of_lt_durfeeSize i.isLt
  have hbj := beta_nonneg_of_lt_durfeeSize j.isLt
  simp [booLSite, hbi, hbj]

lemma booLSite_gamma_gamma {μ : YoungDiagram} {i j : Fin (durfeeSize μ)} (t : ℝ) :
    booLSite t (gamma μ i) (gamma μ j) = 0 := by
  have hgi := gamma_neg_of_lt_durfeeSize i.isLt
  have hgj := gamma_neg_of_lt_durfeeSize j.isLt
  have hgi' : ¬ 0 ≤ gamma μ i := not_le_of_gt hgi
  have hgj' : ¬ 0 ≤ gamma μ j := not_le_of_gt hgj
  simp [booLSite, hgi', hgj']

/-- The BOO site kernel packaged with its genuine matrix type. -/
noncomputable def booLSiteMatrix (t : ℝ) : Matrix ℤ ℤ ℝ := booLSite t

lemma booLSite_submatrix_modifiedFrobenius (μ : YoungDiagram) (t : ℝ) :
    Matrix.submatrix (booLSiteMatrix t) (modifiedFrobeniusSite μ) (modifiedFrobeniusSite μ) =
      booBlock (booLCross μ t) := by
  ext (i | i) (j | j)
  · exact booLSite_beta_beta t
  · exact booLSite_beta_gamma t
  · exact booLSite_gamma_beta t
  · exact booLSite_gamma_gamma t

lemma pairProduct_add_one {n : ℕ} (q : Fin n → ℕ) :
    pairProduct (fun i => (q i : ℝ) + 1) = pairProduct (fun i => (q i : ℝ)) := by
  unfold pairProduct
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : i < j <;> simp [hij]

lemma pairProduct_cast_eq_prod_Ico {d : ℕ} (Q : ℕ → ℝ) :
    pairProduct (fun i : Fin d => Q i) =
      ∏ r ∈ Finset.range d, ∏ s ∈ Finset.Ico (r + 1) d, (Q r - Q s) := by
  unfold pairProduct
  rw [Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro r hr
  rw [dif_pos (Finset.mem_range.mp hr)]
  refine Finset.prod_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_Ico]
    have hj' : r < (j : ℕ) := hj
    omega
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro s hs
    rw [Finset.mem_Ico] at hs
    refine ⟨⟨s, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs.1
  · intro j hj
    rfl

lemma prod_factorial_frobeniusArm (μ : YoungDiagram) :
    (∏ i : Fin (durfeeSize μ), (Nat.factorial (frobeniusArm μ i) : ℝ)) =
      (armFactorialProduct μ : ℝ) := by
  rw [armFactorialProduct, Finset.prod_fin_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

lemma prod_factorial_frobeniusLeg (μ : YoungDiagram) :
    (∏ i : Fin (durfeeSize μ), (Nat.factorial (frobeniusLeg μ i) : ℝ)) =
      (legFactorialProduct μ : ℝ) := by
  rw [legFactorialProduct, Finset.prod_fin_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

/-- The unscaled cross determinant is the Frobenius degree. -/
theorem det_booBaseCross (μ : YoungDiagram) :
    (booBaseCross μ).det =
      (StandardYoungTableau.count μ : ℝ) / (Nat.factorial μ.card : ℝ) := by
  let x : Fin (durfeeSize μ) → ℝ := fun i => (frobeniusArm μ i : ℝ)
  let y : Fin (durfeeSize μ) → ℝ := fun j => (frobeniusLeg μ j : ℝ) + 1
  have hxy : ∀ i j, x i + y j ≠ 0 := by
    intro i j
    dsimp [x, y]
    positivity
  have hC := det_cauchyMatrix x y hxy
  have hden : cauchyDenominator x y = (durfeeCauchyProduct μ : ℝ) := by
    unfold cauchyDenominator durfeeCauchyProduct
    rw [Finset.prod_fin_eq_prod_range]
    simp only [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
    rw [Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j hj
    rw [dif_pos (Finset.mem_range.mp hj)]
    simp [x, y, Nat.cast_add, Nat.cast_one]
    ring
  have hdegQ := standardTableauCount_div_factorial_eq_frobenius μ
  have hdegR := congrArg (fun q : ℚ => (q : ℝ)) hdegQ
  push_cast at hdegR
  have hdeg : (StandardYoungTableau.count μ : ℝ) / (Nat.factorial μ.card : ℝ) =
      ((armVandermonde μ : ℝ) * (legVandermonde μ : ℝ)) /
        ((durfeeCauchyProduct μ : ℝ) * (armFactorialProduct μ : ℝ) *
          (legFactorialProduct μ : ℝ)) := by
    exact hdegR
  have hmat : booBaseCross μ = Matrix.of (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
      (1 / (Nat.factorial (frobeniusArm μ i) : ℝ)) *
        ((1 / (Nat.factorial (frobeniusLeg μ j) : ℝ)) * cauchyMatrix x y i j)) := by
    refine Matrix.ext (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) => ?_)
    simp [booBaseCross, cauchyMatrix, x, y, Nat.cast_add, Nat.cast_one]
    ring
  rw [hmat]
  change (Matrix.of fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
    (1 / (Nat.factorial (frobeniusArm μ i) : ℝ)) *
    (Matrix.of (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
      (1 / (Nat.factorial (frobeniusLeg μ j) : ℝ)) * cauchyMatrix x y i j) i j)).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row]
  simp only [one_div, Finset.prod_inv_distrib]
  rw [hC, hden, pairProduct_add_one]
  simp only [x, y]
  rw [prod_factorial_frobeniusArm, prod_factorial_frobeniusLeg]
  have hPA : pairProduct (fun i : Fin (durfeeSize μ) => (frobeniusArm μ i : ℝ)) =
      (armVandermonde μ : ℝ) := by
    rw [armVandermonde, Nat.cast_prod]
    calc
      _ = ∏ r ∈ Finset.range (durfeeSize μ), ∏ s ∈ Finset.Ico (r + 1) (durfeeSize μ),
          ((frobeniusArm μ r : ℝ) - (frobeniusArm μ s : ℝ)) :=
        pairProduct_cast_eq_prod_Ico _
      _ = _ := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro s hs
        rw [Finset.mem_Ico] at hs
        rw [Nat.cast_sub ((frobeniusArm_strictAnti (μ := μ) (i := r) (j := s)
          (by omega) hs.2).le)]
  have hPL : pairProduct (fun i : Fin (durfeeSize μ) => (frobeniusLeg μ i : ℝ)) =
      (legVandermonde μ : ℝ) := by
    rw [legVandermonde, Nat.cast_prod]
    calc
      _ = ∏ r ∈ Finset.range (durfeeSize μ), ∏ s ∈ Finset.Ico (r + 1) (durfeeSize μ),
          ((frobeniusLeg μ r : ℝ) - (frobeniusLeg μ s : ℝ)) :=
        pairProduct_cast_eq_prod_Ico _
      _ = _ := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro s hs
        rw [Finset.mem_Ico] at hs
        rw [Nat.cast_sub ((frobeniusLeg_strictAnti (μ := μ) (i := r) (j := s)
          (by omega) hs.2).le)]
  rw [hPA, hPL]
  field_simp [durfeeCauchyProduct_pos, armFactorialProduct_pos, legFactorialProduct_pos] at hdeg ⊢
  exact hdeg.symm

/-- Scaling by `t` multiplies the cross determinant by `t ^ |λ|`. -/
theorem det_booLCross (μ : YoungDiagram) (t : ℝ) :
    (booLCross μ t).det = t ^ μ.card * (booBaseCross μ).det := by
  have hmat : booLCross μ t = Matrix.of (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
      t ^ frobeniusArm μ i *
        (t ^ (frobeniusLeg μ j + 1) * booBaseCross μ i j)) := by
    refine Matrix.ext (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) => ?_)
    simp [booLCross, booBaseCross, pow_add, div_eq_mul_inv, mul_inv]
    ring
  rw [hmat]
  change (Matrix.of fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
    t ^ frobeniusArm μ i *
    (Matrix.of (fun (i : Fin (durfeeSize μ)) (j : Fin (durfeeSize μ)) =>
      t ^ (frobeniusLeg μ j + 1) * booBaseCross μ i j) i j)).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hpow : (∑ r ∈ Finset.range (durfeeSize μ), frobeniusArm μ r) +
      (∑ c ∈ Finset.range (durfeeSize μ), (frobeniusLeg μ c + 1)) = μ.card := by
    have hlegSum : (∑ c ∈ Finset.range (durfeeSize μ), (frobeniusLeg μ c + 1)) =
        durfeeSize μ + ∑ c ∈ Finset.range (durfeeSize μ), frobeniusLeg μ c := by
      rw [Finset.sum_add_distrib]
      simp [Nat.add_comm]
    rw [hlegSum]
    have h := maya_card_eq_durfeeSize_add_sum_arm_add_sum_leg μ
    omega
  rw [← mul_assoc, ← pow_add,
    Fin.sum_univ_eq_sum_range (fun n : ℕ => frobeniusArm μ n) (durfeeSize μ),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => frobeniusLeg μ n + 1) (durfeeSize μ),
    hpow, det_booBaseCross]

/-- **Principal BOO atom determinant on modified Frobenius sites.** -/
theorem principalMinor_booLSite (μ : YoungDiagram) (t : ℝ) :
    principalMinor (booLSiteMatrix t) (mayaDefectSites μ) =
      t ^ (2 * μ.card) *
        ((StandardYoungTableau.count μ : ℝ) / (Nat.factorial μ.card : ℝ)) ^ 2 := by
  unfold principalMinor
  calc
    (Matrix.submatrix (booLSiteMatrix t) Subtype.val Subtype.val).det =
        (Matrix.submatrix (booLSiteMatrix t) (modifiedFrobeniusSite μ)
          (modifiedFrobeniusSite μ)).det := by
      let A : Matrix (mayaDefectSites μ) (mayaDefectSites μ) ℝ :=
        (booLSiteMatrix t).submatrix Subtype.val Subtype.val
      change A.det = (A.submatrix (modifiedFrobeniusEquiv μ) (modifiedFrobeniusEquiv μ)).det
      exact (Matrix.det_submatrix_equiv_self (modifiedFrobeniusEquiv μ) A).symm
    _ = (booBlock (booLCross μ t)).det := by rw [booLSite_submatrix_modifiedFrobenius]
    _ = (booLCross μ t).det ^ 2 := det_booBlock _
    _ = _ := by
      rw [det_booLCross, det_booBaseCross, mul_pow, ← pow_mul]
      congr 2
      omega


end LargestTypicalDegrees
