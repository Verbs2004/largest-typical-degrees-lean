/- Leading coefficients in the distinguished `none` variable, and their
realization as positive-scaling limits. -/
import StableUniform
import StableScaling

set_option maxHeartbeats 4000000

open scoped BigOperators Polynomial Topology
open Finset Filter Set Metric

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

variable {α : Type*}

/-- The part of `f` whose `none` exponent is exactly `k`. -/
noncomputable def optionLeading (k : ℕ) (f : MvPolynomial (Option α) ℝ) :
    MvPolynomial (Option α) ℝ :=
  ∑ m ∈ f.support, if m none = k then monomial m (coeff m f) else 0

@[simp] lemma eval₂_monomial_powerProduct (z : Option α → ℂ)
    (m : Option α →₀ ℕ) (a : ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (monomial m a) =
      (a : ℂ) * powerProduct m z := by
  rw [MvPolynomial.eval₂_monomial]
  rfl

lemma powerProduct_scaleNone (m : Option α →₀ ℕ) (c : ℝ) (z : Option α → ℂ) :
    m.prod (fun i e => (((Option.elim i c (fun _ => 1) : ℝ) : ℂ) * z i) ^ e) =
      (c : ℂ) ^ (m none) * powerProduct m z := by
  classical
  have hprod : (∏ i ∈ m.support, (Option.elim i (c : ℂ) 1) ^ (m i)) =
      (c : ℂ) ^ (m none) := by
    by_cases hn : (none : Option α) ∈ m.support
    · rw [← Finset.prod_erase_mul _ _ hn]
      have he : (∏ x ∈ m.support.erase none, (Option.elim x (c : ℂ) 1) ^ (m x)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hin : i ≠ none := ne_of_mem_erase hi
        cases i <;> simp at hin ⊢
      rw [he, one_mul]
      rfl
    · have hn0 : m none = 0 := Finsupp.notMem_support_iff.mp hn
      rw [hn0, pow_zero]
      apply Finset.prod_eq_one
      intro i hi
      cases i with
      | none => exact (hn hi).elim
      | some j => simp
  calc
    m.prod (fun i e => (((Option.elim i c (fun _ => 1) : ℝ) : ℂ) * z i) ^ e) =
        ∏ i ∈ m.support, ((Option.elim i (c : ℂ) 1) ^ (m i) * z i ^ (m i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      cases i <;> simp [mul_pow]
    _ = (∏ i ∈ m.support, (Option.elim i (c : ℂ) 1) ^ (m i)) * powerProduct m z := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = (c : ℂ) ^ (m none) * powerProduct m z := by rw [hprod]

lemma eval₂_scaleNone_monomial (c : ℝ) (z : Option α → ℂ)
    (m : Option α →₀ ℕ) (a : ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (scaleNone c (monomial m a)) =
      (a : ℂ) * (c : ℂ) ^ (m none) * powerProduct m z := by
  rw [scaleNone_eq_scaleVariables, eval₂_scaleVariables, MvPolynomial.eval₂_monomial]
  change (a : ℂ) * m.prod (fun i e =>
    (((Option.elim i c (fun _ => 1) : ℝ) : ℂ) * z i) ^ e) = _
  rw [powerProduct_scaleNone]
  ring

lemma eval₂_normalized_scaleNone {c : ℝ} (hc : c ≠ 0) (k : ℕ)
    (f : MvPolynomial (Option α) ℝ) (z : Option α → ℂ)
    (hk : ∀ m ∈ f.support, m none ≤ k) :
    ((c : ℂ) ^ k)⁻¹ * MvPolynomial.eval₂ Complex.ofRealHom z (scaleNone c f) =
      ∑ m ∈ f.support, ((c : ℂ)⁻¹) ^ (k - m none) *
        MvPolynomial.eval₂ Complex.ofRealHom z (monomial m (coeff m f)) := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  conv_lhs => rw [f.as_sum]
  rw [show scaleNone c (∑ m ∈ f.support, monomial m (coeff m f)) =
    ∑ m ∈ f.support, scaleNone c (monomial m (coeff m f)) by
      simp only [scaleNone, scaleVariables, MvPolynomial.eval₂_sum]]
  rw [MvPolynomial.eval₂_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [eval₂_scaleNone_monomial, eval₂_monomial_powerProduct]
  have hmk : m none ≤ k := hk m hm
  have hpow : (c : ℂ) ^ k = (c : ℂ) ^ (k - m none) * (c : ℂ) ^ (m none) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, inv_pow]
  field_simp [pow_ne_zero _ hcC]

lemma eval₂_optionLeading (k : ℕ) (f : MvPolynomial (Option α) ℝ)
    (z : Option α → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (optionLeading k f) =
      ∑ m ∈ f.support, if m none = k then
        MvPolynomial.eval₂ Complex.ofRealHom z (monomial m (coeff m f)) else 0 := by
  classical
  simp [optionLeading, apply_ite]

lemma coeff_optionLeading {k : ℕ} {f : MvPolynomial (Option α) ℝ}
    {m : Option α →₀ ℕ} (hm : m ∈ f.support) (hmk : m none = k) :
    coeff m (optionLeading k f) = coeff m f := by
  classical
  rw [optionLeading, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single m]
  · simp [hmk]
  · intro b hb hbm
    by_cases h : b none = k <;>
      simp [h, MvPolynomial.coeff_monomial, hbm]
  · intro h
    exact (h hm).elim

lemma optionLeading_ne_zero {k : ℕ} {f : MvPolynomial (Option α) ℝ}
    (hf : f ≠ 0) (hk : k = degreeOf none f) :
    optionLeading k f ≠ 0 := by
  classical
  obtain ⟨m, hm, hsup⟩ := f.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hf) (fun m => m none)
  have hmk : m none = k := by
    rw [hk, degreeOf_eq_sup]
    exact hsup.symm
  have hc := coeff_optionLeading hm hmk
  intro hzero
  have hne : coeff m f ≠ 0 := mem_support_iff.mp hm
  rw [← hc, hzero, coeff_zero] at hne
  exact hne rfl

lemma coeff_optionEquivLeft_eq_sum (k : ℕ) (f : MvPolynomial (Option α) ℝ) :
    (optionEquivLeft ℝ α f).coeff k =
      ∑ m ∈ f.support, if m none = k then monomial m.some (coeff m f) else 0 := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, optionEquivLeft_monomial]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]

lemma optionLeading_eq_rename_mul (k : ℕ) (f : MvPolynomial (Option α) ℝ) :
    optionLeading k f =
      MvPolynomial.rename Option.some ((optionEquivLeft ℝ α f).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℝ α).injective
  rw [map_mul, map_pow, optionEquivLeft_X_none]
  have hrename : optionEquivLeft ℝ α
      (MvPolynomial.rename Option.some ((optionEquivLeft ℝ α f).coeff k)) =
        Polynomial.C ((optionEquivLeft ℝ α f).coeff k) := by
    induction (optionEquivLeft ℝ α f).coeff k using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [hrename, Polynomial.C_mul_X_pow_eq_monomial]
  rw [coeff_optionEquivLeft_eq_sum]
  classical
  unfold optionLeading
  simp only [map_sum, apply_ite, map_zero, optionEquivLeft_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : m none = k <;> simp [h]

lemma eval₂_optionLeading_eq (k : ℕ) (f : MvPolynomial (Option α) ℝ)
    (z : Option α → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (optionLeading k f) =
      MvPolynomial.eval₂ Complex.ofRealHom (z ∘ Option.some)
        ((optionEquivLeft ℝ α f).coeff k) * (z none) ^ k := by
  rw [optionLeading_eq_rename_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_rename, MvPolynomial.eval₂_X]

lemma coeff_optionSlice (z : Option α → ℂ) (f : MvPolynomial (Option α) ℝ)
    (k : ℕ) :
    (optionSlice z f).coeff k =
      MvPolynomial.eval₂ Complex.ofRealHom (z ∘ Option.some)
        ((optionEquivLeft ℝ α f).coeff k) := by
  simp [optionSlice, optionSliceMap, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]

lemma tendsto_inv_pow_nat_succ (j : ℕ) :
    Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) ^ j) atTop
      (𝓝 (if j = 0 then 1 else 0)) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hp := h.pow j
  by_cases hj : j = 0
  · subst j
    simp
  · simpa [hj] using hp

lemma continuous_eval₂_monomial_complex (m : Option α →₀ ℕ) (a : ℝ) :
    Continuous (fun z : Option α → ℂ =>
      MvPolynomial.eval₂ Complex.ofRealHom z (monomial m a)) := by
  let g : MvPolynomial (Option α) ℂ := MvPolynomial.map Complex.ofRealHom (monomial m a)
  have heq : (fun z : Option α → ℂ =>
      MvPolynomial.eval₂ Complex.ofRealHom z (monomial m a)) =
      (fun z => MvPolynomial.eval z g) := by
    funext z
    rw [MvPolynomial.eval₂_eq_eval_map]
  rw [heq]
  exact MvPolynomial.continuous_eval g

/-- The normalized positive-scaling sequence converges locally uniformly to
the leading `none` part. -/
theorem tendsto_optionLeading [Fintype α] (k : ℕ) (f : MvPolynomial (Option α) ℝ)
    (hk : ∀ m ∈ f.support, m none ≤ k) :
    TendstoLocallyUniformlyOn
      (fun n z => (((((n + 1 : ℕ) : ℝ) : ℂ) ^ k)⁻¹) *
        MvPolynomial.eval₂ Complex.ofRealHom z (scaleNone (n + 1) f))
      (fun z => MvPolynomial.eval₂ Complex.ofRealHom z (optionLeading k f))
      atTop Set.univ := by
  let a : (Option α →₀ ℕ) → ℕ → (Option α → ℂ) → ℂ := fun m n z =>
    (((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) ^ (k - m none)) *
      MvPolynomial.eval₂ Complex.ofRealHom z (monomial m (coeff m f))
  let b : (Option α →₀ ℕ) → (Option α → ℂ) → ℂ := fun m z =>
    (if k - m none = 0 then (1 : ℂ) else 0) *
      MvPolynomial.eval₂ Complex.ofRealHom z (monomial m (coeff m f))
  have hterm (m : Option α →₀ ℕ) : TendstoLocallyUniformlyOn (a m) (b m) atTop Set.univ := by
    exact tendstoLocallyUniformlyOn_mul (tendsto_inv_pow_nat_succ (k - m none))
      (continuous_eval₂_monomial_complex m (coeff m f))
  have hs := tendstoLocallyUniformlyOn_sum f.support a b (fun m _ => hterm m)
  have hs' := hs.congr (G := fun n z =>
      (((((n + 1 : ℕ) : ℝ) : ℂ) ^ k)⁻¹) *
        MvPolynomial.eval₂ Complex.ofRealHom z (scaleNone (n + 1) f))
    (fun n z _ => by
      have hc : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [a]
      simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one] using
        (eval₂_normalized_scaleNone hc k f z hk).symm)
  apply hs'.congr_right
  intro z _
  dsimp [b]
  rw [eval₂_optionLeading]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : m none ≤ k := hk m hm
  by_cases h : m none = k
  · have he : k - m none = 0 := by omega
    simp [h]
  · have he : k - m none ≠ 0 := by omega
    simp [h, he]

/-- Stability of the leading `none` part by positive scaling and Hurwitz
zero-persistence. -/
theorem strongRayleighRealPolynomial_optionLeading [Fintype α]
    {k : ℕ} {f : MvPolynomial (Option α) ℝ}
    (hf : StrongRayleighRealPolynomial f)
    (hk : ∀ m ∈ f.support, m none ≤ k) (hne : optionLeading k f ≠ 0) :
    StrongRayleighRealPolynomial (optionLeading k f) := by
  let F : ℕ → MvPolynomial (Option α) ℝ := fun n =>
    C (((((n + 1 : ℕ) : ℝ) ^ k)⁻¹)) * scaleNone (n + 1) f
  have hF : ∀ n, StrongRayleighRealPolynomial (F n) := by
    intro n
    apply strongRayleighRealPolynomial_C_mul
    · exact strongRayleighRealPolynomial_scaleNone hf (by positivity)
    · exact inv_ne_zero (pow_ne_zero _ (by positivity))
  apply strongRayleighRealPolynomial_of_tendstoLocallyUniformlyOn hF _ hne
  have hlim := tendsto_optionLeading k f hk
  apply hlim.congr
  intro n z _
  simp [F, MvPolynomial.eval₂_mul]

lemma degreeOf_none_pos_of_pderiv_ne_zero {f : MvPolynomial (Option α) ℝ}
    (hder : pderiv none f ≠ 0) : 0 < degreeOf none f := by
  by_contra h
  have hk : degreeOf none f = 0 := Nat.eq_zero_of_not_pos h
  have hv : none ∉ f.vars := by
    simp [mem_vars_iff_degreeOf_ne_zero, hk]
  exact hder (pderiv_eq_zero_of_notMem_vars hv)

/-- Nonvanishing of the derivative forces every upper-half-plane `none`
slice to have positive degree. -/
theorem optionSlice_degree_pos [Fintype α] {f : MvPolynomial (Option α) ℝ}
    (hf : StrongRayleighRealPolynomial f) (hder : pderiv none f ≠ 0)
    (z : Option α → ℂ) (hz : ∀ i, 0 < (z i).im) :
    0 < (optionSlice z f).degree := by
  let k := degreeOf none f
  have hkpos : 0 < k := degreeOf_none_pos_of_pderiv_ne_zero hder
  have hL : StrongRayleighRealPolynomial (optionLeading k f) :=
    strongRayleighRealPolynomial_optionLeading hf
      (fun m hm => monomial_le_degreeOf none hm)
      (optionLeading_ne_zero (fun h => hder (by rw [h, map_zero])) rfl)
  have heval := hL z hz
  rw [eval₂_optionLeading_eq] at heval
  have hcoeff : MvPolynomial.eval₂ Complex.ofRealHom (z ∘ Option.some)
      ((optionEquivLeft ℝ α f).coeff k) ≠ 0 := (mul_ne_zero_iff.mp heval).1
  rw [← coeff_optionSlice] at hcoeff
  have hle : k ≤ (optionSlice z f).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
  have hpos : 0 < (optionSlice z f).natDegree := hkpos.trans_le hle
  exact Polynomial.natDegree_pos_iff_degree_pos.mp hpos

/-- One-step nonzero derivative closure on finitely many variables. -/
theorem strongRayleighRealPolynomial_pderiv_none_of_ne_zero [Fintype α]
    {f : MvPolynomial (Option α) ℝ} (hf : StrongRayleighRealPolynomial f)
    (hder : pderiv none f ≠ 0) : StrongRayleighRealPolynomial (pderiv none f) := by
  intro z hz
  exact eval₂_pderiv_none_ne_zero hf z hz (optionSlice_degree_pos hf hder z hz)

end LargestTypicalDegrees.Concentration.Phase6
