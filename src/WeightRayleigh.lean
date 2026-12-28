/-
Rayleigh's bivariate inequality for finite nonnegative configuration weights.
-/
import StableScaling
import Mathlib.Topology.Algebra.MvPolynomial

open scoped BigOperators
open Finset Filter

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- Generating polynomial of an arbitrary finite real weight. -/
noncomputable def weightPolynomial (μ : Finset α → R) : MvPolynomial α R :=
  ∑ S : Finset α, MvPolynomial.C (μ S) * ∏ i ∈ S, MvPolynomial.X i

/-- Coefficient of `z_i*z_j` in the two-variable expansion. -/
noncomputable def weightA (μ : Finset α → R) (i j : α) (z : α → R) : R :=
  ∑ S : Finset α, if i ∈ S ∧ j ∈ S then
    μ S * ∏ l ∈ (S.erase i).erase j, z l else 0

/-- Coefficient of `z_i` in the two-variable expansion. -/
noncomputable def weightB (μ : Finset α → R) (i j : α) (z : α → R) : R :=
  ∑ S : Finset α, if i ∈ S ∧ j ∉ S then
    μ S * ∏ l ∈ (S.erase i).erase j, z l else 0

/-- Coefficient of `z_j` in the two-variable expansion. -/
noncomputable def weightC (μ : Finset α → R) (i j : α) (z : α → R) : R :=
  ∑ S : Finset α, if i ∉ S ∧ j ∈ S then
    μ S * ∏ l ∈ (S.erase i).erase j, z l else 0

/-- Constant coefficient in the two-variable expansion. -/
noncomputable def weightD (μ : Finset α → R) (i j : α) (z : α → R) : R :=
  ∑ S : Finset α, if i ∉ S ∧ j ∉ S then
    μ S * ∏ l ∈ (S.erase i).erase j, z l else 0

lemma weightA_nonneg {μ : Finset α → ℝ} (hμ : ∀ S, 0 ≤ μ S)
    (i j : α) {x : α → ℝ} (hx : ∀ l, 0 ≤ x l) : 0 ≤ weightA μ i j x := by
  unfold weightA
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact mul_nonneg (hμ S) (Finset.prod_nonneg fun l hl => hx l)
  · exact le_rfl

lemma weightB_nonneg {μ : Finset α → ℝ} (hμ : ∀ S, 0 ≤ μ S)
    (i j : α) {x : α → ℝ} (hx : ∀ l, 0 ≤ x l) : 0 ≤ weightB μ i j x := by
  unfold weightB
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact mul_nonneg (hμ S) (Finset.prod_nonneg fun l hl => hx l)
  · exact le_rfl

lemma weightC_nonneg {μ : Finset α → ℝ} (hμ : ∀ S, 0 ≤ μ S)
    (i j : α) {x : α → ℝ} (hx : ∀ l, 0 ≤ x l) : 0 ≤ weightC μ i j x := by
  unfold weightC
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact mul_nonneg (hμ S) (Finset.prod_nonneg fun l hl => hx l)
  · exact le_rfl

lemma weightD_nonneg {μ : Finset α → ℝ} (hμ : ∀ S, 0 ≤ μ S)
    (i j : α) {x : α → ℝ} (hx : ∀ l, 0 ≤ x l) : 0 ≤ weightD μ i j x := by
  unfold weightD
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact mul_nonneg (hμ S) (Finset.prod_nonneg fun l hl => hx l)
  · exact le_rfl

/-- The exact four-stratum bivariate expansion. -/
theorem eval_weightPolynomial_expand (μ : Finset α → R) {i j : α} (hij : i ≠ j)
    (z : α → R) :
    MvPolynomial.eval z (weightPolynomial μ) =
      weightA μ i j z * z i * z j + weightB μ i j z * z i +
        weightC μ i j z * z j + weightD μ i j z := by
  classical
  unfold weightPolynomial weightA weightB weightC weightD
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_prod, MvPolynomial.eval_X]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨fun h => hij h.symm, hj⟩
    have hprod : (∏ l ∈ (S.erase i).erase j, z l) * z i * z j = ∏ l ∈ S, z l := by
      calc
        (∏ l ∈ (S.erase i).erase j, z l) * z i * z j =
            ((∏ l ∈ (S.erase i).erase j, z l) * z j) * z i := by ring
        _ = (∏ l ∈ S.erase i, z l) * z i := by rw [Finset.prod_erase_mul _ _ hji]
        _ = ∏ l ∈ S, z l := Finset.prod_erase_mul _ _ hi
    simp [hi, hj]
    rw [← hprod]
    ring
  · have hje : (S.erase i).erase j = S.erase i :=
      Finset.erase_eq_of_notMem (fun hmem => hj (Finset.mem_of_mem_erase hmem))
    have hprod : (∏ l ∈ (S.erase i).erase j, z l) * z i = ∏ l ∈ S, z l := by
      rw [hje]
      exact Finset.prod_erase_mul _ _ hi
    simp [hi, hj]
    rw [← hprod, hje]
    ring
  · have hie : S.erase i = S := Finset.erase_eq_of_notMem hi
    have hprod : (∏ l ∈ (S.erase i).erase j, z l) * z j = ∏ l ∈ S, z l := by
      rw [hie]
      exact Finset.prod_erase_mul _ _ hj
    simp [hi, hj]
    rw [← hprod, hie]
    ring
  · have hie : S.erase i = S := Finset.erase_eq_of_notMem hi
    have hje : S.erase j = S := Finset.erase_eq_of_notMem hj
    simp [hi, hj, hie, hje]

/-- Real weights coerced to complex weights. -/
noncomputable def complexWeight (μ : Finset α → ℝ) : Finset α → ℂ := fun S => (μ S : ℂ)

@[simp] lemma eval_complexWeightPolynomial (μ : Finset α → ℝ) (z : α → ℂ) :
    MvPolynomial.eval z (weightPolynomial (complexWeight μ)) =
      MvPolynomial.eval₂ Complex.ofRealHom z (weightPolynomial μ) := by
  unfold weightPolynomial complexWeight
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval₂_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval₂_mul, MvPolynomial.eval_C, MvPolynomial.eval₂_C,
    MvPolynomial.eval_prod, MvPolynomial.eval₂_prod, MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro S hS
  simp

@[simp] lemma weightA_complex_cast (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    weightA (complexWeight μ) i j (fun l => (x l : ℂ)) = ((weightA μ i j x : ℝ) : ℂ) := by
  unfold weightA complexWeight
  push_cast
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs <;> simp

@[simp] lemma weightB_complex_cast (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    weightB (complexWeight μ) i j (fun l => (x l : ℂ)) = ((weightB μ i j x : ℝ) : ℂ) := by
  unfold weightB complexWeight
  push_cast
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs <;> simp

@[simp] lemma weightC_complex_cast (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    weightC (complexWeight μ) i j (fun l => (x l : ℂ)) = ((weightC μ i j x : ℝ) : ℂ) := by
  unfold weightC complexWeight
  push_cast
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs <;> simp

@[simp] lemma weightD_complex_cast (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    weightD (complexWeight μ) i j (fun l => (x l : ℂ)) = ((weightD μ i j x : ℝ) : ℂ) := by
  unfold weightD complexWeight
  push_cast
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs <;> simp

lemma weightA_congr (μ : Finset α → R) (i j : α) {z w : α → R}
    (h : ∀ l, l ≠ i → l ≠ j → z l = w l) : weightA μ i j z = weightA μ i j w := by
  unfold weightA
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs with hmem
  · apply congrArg (fun q : R => μ S * q)
    apply Finset.prod_congr rfl
    intro l hl
    exact h l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  · rfl

lemma weightB_congr (μ : Finset α → R) (i j : α) {z w : α → R}
    (h : ∀ l, l ≠ i → l ≠ j → z l = w l) : weightB μ i j z = weightB μ i j w := by
  unfold weightB
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs with hmem
  · apply congrArg (fun q : R => μ S * q)
    apply Finset.prod_congr rfl
    intro l hl
    exact h l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  · rfl

lemma weightC_congr (μ : Finset α → R) (i j : α) {z w : α → R}
    (h : ∀ l, l ≠ i → l ≠ j → z l = w l) : weightC μ i j z = weightC μ i j w := by
  unfold weightC
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs with hmem
  · apply congrArg (fun q : R => μ S * q)
    apply Finset.prod_congr rfl
    intro l hl
    exact h l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  · rfl

lemma weightD_congr (μ : Finset α → R) (i j : α) {z w : α → R}
    (h : ∀ l, l ≠ i → l ≠ j → z l = w l) : weightD μ i j z = weightD μ i j w := by
  unfold weightD
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs with hmem
  · apply congrArg (fun q : R => μ S * q)
    apply Finset.prod_congr rfl
    intro l hl
    exact h l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  · rfl

/-- The explicit root of `A*x*y+B*x+C*y+D` at `x=I`. -/
noncomputable def complexRoot (A B C D : ℂ) : ℂ := -((B * Complex.I + D) / (A * Complex.I + C))

lemma complexRoot_residual (A B C D : ℂ) (h : A * Complex.I + C ≠ 0) :
    A * Complex.I * complexRoot A B C D + B * Complex.I +
      C * complexRoot A B C D + D = 0 := by
  dsimp [complexRoot]
  field_simp
  ring

lemma complexRoot_denom_ne_zero_of_real {a c : ℝ} (ha : 0 < a) :
    (a : ℂ) * Complex.I + (c : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im] at hi
  exact (ne_of_gt ha) hi

lemma complexRoot_im_pos_of_real {a b c d : ℝ} (ha : 0 < a) (had : b * c < a * d) :
    0 < (complexRoot (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)).im := by
  have hA0 := complexRoot_denom_ne_zero_of_real ha (c := c)
  have hnorm : 0 < Complex.normSq ((a : ℂ) * Complex.I + (c : ℂ)) :=
    Complex.normSq_pos.mpr hA0
  have hnum : 0 < ((b : ℂ) * Complex.I + (d : ℂ)).re *
      ((a : ℂ) * Complex.I + (c : ℂ)).im -
      ((b : ℂ) * Complex.I + (d : ℂ)).im * ((a : ℂ) * Complex.I + (c : ℂ)).re := by
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith
  dsimp [complexRoot]
  rw [Complex.div_im, ← sub_div]
  have hq := div_pos hnum hnorm
  rw [← neg_div, neg_sub]
  exact hq

lemma continuousAt_complexRoot {Ω : Type*} [TopologicalSpace Ω] {u : Ω}
    {A B C D : Ω → ℂ} (hA : ContinuousAt A u) (hB : ContinuousAt B u)
    (hC : ContinuousAt C u) (hD : ContinuousAt D u)
    (h : A u * Complex.I + C u ≠ 0) :
    ContinuousAt (fun t => complexRoot (A t) (B t) (C t) (D t)) u := by
  unfold complexRoot
  exact ((hB.mul continuousAt_const).add hD).div ((hA.mul continuousAt_const).add hC) h |>.neg

lemma continuous_weightA_complex (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    Continuous (fun ε : ℝ => weightA (complexWeight μ) i j
      (fun l => (x l : ℂ) + (ε : ℂ) * Complex.I)) := by
  classical
  unfold weightA
  apply continuous_finset_sum
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∈ S
  · simp only [hmem, and_true, true_and, and_self, not_false_eq_true, if_true]
    fun_prop
  · simp only [hmem, if_false]
    exact continuous_const

lemma continuous_weightB_complex (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    Continuous (fun ε : ℝ => weightB (complexWeight μ) i j
      (fun l => (x l : ℂ) + (ε : ℂ) * Complex.I)) := by
  classical
  unfold weightB
  apply continuous_finset_sum
  intro S hS
  by_cases hmem : i ∈ S ∧ j ∉ S
  · simp only [hmem, and_true, true_and, and_self, not_false_eq_true, if_true]
    fun_prop
  · simp only [hmem, if_false]
    exact continuous_const

lemma continuous_weightC_complex (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    Continuous (fun ε : ℝ => weightC (complexWeight μ) i j
      (fun l => (x l : ℂ) + (ε : ℂ) * Complex.I)) := by
  classical
  unfold weightC
  apply continuous_finset_sum
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∈ S
  · simp only [hmem, and_true, true_and, and_self, not_false_eq_true, if_true]
    fun_prop
  · simp only [hmem, if_false]
    exact continuous_const

lemma continuous_weightD_complex (μ : Finset α → ℝ) (i j : α) (x : α → ℝ) :
    Continuous (fun ε : ℝ => weightD (complexWeight μ) i j
      (fun l => (x l : ℂ) + (ε : ℂ) * Complex.I)) := by
  classical
  unfold weightD
  apply continuous_finset_sum
  intro S hS
  by_cases hmem : i ∉ S ∧ j ∉ S
  · simp only [hmem, and_true, true_and, and_self, not_false_eq_true, if_true]
    fun_prop
  · simp only [hmem, if_false]
    exact continuous_const

/-- Strong Rayleigh implies the bivariate Rayleigh inequality at every
nonnegative real point. -/
theorem weightA_mul_weightD_le_weightB_mul_weightC {μ : Finset α → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {i j : α} (hij : i ≠ j) {x : α → ℝ}
    (hx : ∀ l, 0 ≤ x l) (hSR : StrongRayleighRealPolynomial (weightPolynomial μ)) :
    weightA μ i j x * weightD μ i j x ≤ weightB μ i j x * weightC μ i j x := by
  classical
  by_contra! had
  let a := weightA μ i j x
  let b := weightB μ i j x
  let c := weightC μ i j x
  let d := weightD μ i j x
  let v : ℝ → α → ℂ := fun ε l => (x l : ℂ) + (ε : ℂ) * Complex.I
  let A : ℝ → ℂ := fun ε => weightA (complexWeight μ) i j (v ε)
  let B : ℝ → ℂ := fun ε => weightB (complexWeight μ) i j (v ε)
  let C : ℝ → ℂ := fun ε => weightC (complexWeight μ) i j (v ε)
  let D : ℝ → ℂ := fun ε => weightD (complexWeight μ) i j (v ε)
  let y : ℝ → ℂ := fun ε => complexRoot (A ε) (B ε) (C ε) (D ε)
  have hA0 : A 0 = (a : ℂ) := by simp [A, v, a]
  have hB0 : B 0 = (b : ℂ) := by simp [B, v, b]
  have hC0 : C 0 = (c : ℂ) := by simp [C, v, c]
  have hD0 : D 0 = (d : ℂ) := by simp [D, v, d]
  have ha0 : 0 ≤ a := weightA_nonneg hμ i j hx
  have hb : 0 ≤ b := weightB_nonneg hμ i j hx
  have hc : 0 ≤ c := weightC_nonneg hμ i j hx
  have hd : 0 ≤ d := weightD_nonneg hμ i j hx
  have hadpos : 0 < a * d := lt_of_le_of_lt (mul_nonneg hb hc) had
  have ha : 0 < a := by
    rcases ha0.eq_or_lt with heq | hpos
    · rw [← heq, zero_mul] at hadpos
      exact (lt_irrefl 0 hadpos).elim
    · exact hpos
  have hden : A 0 * Complex.I + C 0 ≠ 0 := by
    rw [hA0, hC0]
    exact complexRoot_denom_ne_zero_of_real ha
  have hy0 : 0 < (y 0).im := by
    change 0 < (complexRoot (A 0) (B 0) (C 0) (D 0)).im
    rw [hA0, hB0, hC0, hD0]
    exact complexRoot_im_pos_of_real ha had
  have hyC : ContinuousAt y 0 := by
    apply continuousAt_complexRoot _ _ _ _ hden
    · exact (continuous_weightA_complex μ i j x).continuousAt
    · exact (continuous_weightB_complex μ i j x).continuousAt
    · exact (continuous_weightC_complex μ i j x).continuousAt
    · exact (continuous_weightD_complex μ i j x).continuousAt
  have him : ContinuousAt (fun ε => (y ε).im) 0 :=
    Complex.continuous_im.continuousAt.comp hyC
  have hev_y : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (y ε).im :=
    (him.eventually (Ioi_mem_nhds hy0)).filter_mono nhdsWithin_le_nhds
  have hdenC : ContinuousAt (fun ε => A ε * Complex.I + C ε) 0 := by
    exact ((continuous_weightA_complex μ i j x).continuousAt.mul continuousAt_const).add
      (continuous_weightC_complex μ i j x).continuousAt
  have hev_den : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      A ε * Complex.I + C ε ≠ 0 :=
    (hdenC.eventually_ne hden).filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ 0 < (y ε).im ∧ A ε * Complex.I + C ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hev_y, hev_den] with ε hε hy hne
    exact ⟨hε, hy, hne⟩
  obtain ⟨ε, hε, hyε, hdenε⟩ := hev.exists
  let z : α → ℂ := Function.update (Function.update (v ε) i Complex.I) j (y ε)
  have hzi : z i = Complex.I := by simp [z, hij]
  have hzj : z j = y ε := by simp [z]
  have hcA : weightA (complexWeight μ) i j z = A ε := by
    apply weightA_congr
    intro l hli hlj
    simp [z, hli, hlj, A]
  have hcB : weightB (complexWeight μ) i j z = B ε := by
    apply weightB_congr
    intro l hli hlj
    simp [z, hli, hlj, B]
  have hcC : weightC (complexWeight μ) i j z = C ε := by
    apply weightC_congr
    intro l hli hlj
    simp [z, hli, hlj, C]
  have hcD : weightD (complexWeight μ) i j z = D ε := by
    apply weightD_congr
    intro l hli hlj
    simp [z, hli, hlj, D]
  have hzero : MvPolynomial.eval₂ Complex.ofRealHom z (weightPolynomial μ) = 0 := by
    rw [← eval_complexWeightPolynomial, eval_weightPolynomial_expand _ hij,
      hcA, hcB, hcC, hcD, hzi, hzj]
    exact complexRoot_residual _ _ _ _ hdenε
  have hzupper : ∀ l, 0 < (z l).im := by
    intro l
    by_cases hli : l = i
    · subst l
      rw [hzi]
      simp
    · by_cases hlj : l = j
      · subst l
        rw [hzj]
        exact hyε
      · have hzv : z l = v ε l := by simp [z, hli, hlj]
        rw [hzv]
        simp [v, hε]
  exact hSR z hzupper hzero

end LargestTypicalDegrees.Concentration.Phase6
