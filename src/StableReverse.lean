/-
Full multivariate reversal for strict real-stable polynomials.
-/
import StableOption

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

/-- A real stable polynomial also has no zero when every variable is in the
open lower half-plane, by conjugate symmetry. -/
theorem strongRayleighRealPolynomial_lower {α : Type*} {f : MvPolynomial α ℝ}
    (hf : StrongRayleighRealPolynomial f) (z : α → ℂ) (hz : ∀ i, (z i).im < 0) :
    MvPolynomial.eval₂ Complex.ofRealHom z f ≠ 0 := by
  have heval : MvPolynomial.eval₂ Complex.ofRealHom (fun i => (starRingEnd ℂ) (z i)) f =
      (starRingEnd ℂ) (MvPolynomial.eval₂ Complex.ofRealHom z f) := by
    symm
    calc
      (starRingEnd ℂ) (MvPolynomial.eval₂ Complex.ofRealHom z f) =
          MvPolynomial.eval₂ ((starRingEnd ℂ).comp Complex.ofRealHom)
            (fun i => (starRingEnd ℂ) (z i)) f :=
        MvPolynomial.hom_eval₂ f Complex.ofRealHom (starRingEnd ℂ) z
      _ = _ := by
        congr 1
        ext x
        simp
  intro hzero
  apply hf (fun i => (starRingEnd ℂ) (z i))
  · intro i
    simpa using neg_pos.mpr (hz i)
  · rw [heval, hzero, map_zero]

/-- Reversal of all exponents to a prescribed degree bound. -/
noncomputable def reverseAt {α : Type*} (d : α →₀ ℕ) (f : MvPolynomial α ℝ) :
    MvPolynomial α ℝ :=
  ∑ m ∈ f.support, MvPolynomial.monomial (d - m) (MvPolynomial.coeff m f)

/-- Product of complex powers indexed by a finitely supported exponent. -/
noncomputable def powerProduct {α : Type*} (m : α →₀ ℕ) (z : α → ℂ) : ℂ :=
  m.prod fun i e => z i ^ e

lemma powerProduct_ne_zero {α : Type*} (m : α →₀ ℕ) (z : α → ℂ)
    (hz : ∀ i, z i ≠ 0) : powerProduct m z ≠ 0 := by
  rw [powerProduct, Finsupp.prod_ne_zero_iff]
  intro i hi
  exact pow_ne_zero _ (hz i)

lemma powerProduct_add {α : Type*} (a b : α →₀ ℕ) (z : α → ℂ) :
    powerProduct (a + b) z = powerProduct a z * powerProduct b z := by
  classical
  unfold powerProduct
  apply Finsupp.prod_add_index
  · intro i hi
    simp
  · intro i hi m n
    exact pow_add _ _ _

lemma powerProduct_inv {α : Type*} (m : α →₀ ℕ) (z : α → ℂ) :
    powerProduct m (fun i => (z i)⁻¹) = (powerProduct m z)⁻¹ := by
  unfold powerProduct
  simp_rw [inv_pow]
  change (∏ i ∈ m.support, (z i ^ m i)⁻¹) = (∏ i ∈ m.support, z i ^ m i)⁻¹
  exact Finset.prod_inv_distrib _

lemma powerProduct_sub_mul {α : Type*} {d m : α →₀ ℕ} (h : m ≤ d) (z : α → ℂ) :
    powerProduct (d - m) z * powerProduct m z = powerProduct d z := by
  rw [← powerProduct_add, tsub_add_cancel_of_le h]

/-- Laurent evaluation identity for full reversal. -/
theorem eval₂_reverseAt_mul_powerProduct {α : Type*} (d : α →₀ ℕ)
    (f : MvPolynomial α ℝ) (hd : ∀ m ∈ f.support, m ≤ d) (z : α → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (z i)⁻¹) (reverseAt d f) *
        powerProduct d z = MvPolynomial.eval₂ Complex.ofRealHom z f := by
  classical
  conv_rhs => rw [f.as_sum]
  simp only [reverseAt, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hsub : powerProduct (d - m) (fun i => (z i)⁻¹) =
      (powerProduct (d - m) z)⁻¹ := powerProduct_inv _ _
  change (Complex.ofRealHom (MvPolynomial.coeff m f) *
      powerProduct (d - m) (fun i => (z i)⁻¹)) * powerProduct d z = _
  rw [hsub, ← powerProduct_sub_mul (hd m hm) z]
  have hne := powerProduct_ne_zero (d - m) z hz
  field_simp [hne]
  rfl

/-- Full reversal preserves strict real stability, with no extra nonzero
assumption.  All variables are inverted together, so their evaluations lie in
the lower half-plane and conjugate symmetry applies. -/
theorem strongRayleighRealPolynomial_reverseAt {α : Type*} {d : α →₀ ℕ}
    {f : MvPolynomial α ℝ} (hf : StrongRayleighRealPolynomial f)
    (hd : ∀ m ∈ f.support, m ≤ d) : StrongRayleighRealPolynomial (reverseAt d f) := by
  intro z hz
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i h
    have := hz i
    rw [h] at this
    simp at this
  let w : α → ℂ := fun i => (z i)⁻¹
  have hw0 : ∀ i, w i ≠ 0 := fun i => inv_ne_zero (hz0 i)
  have hwlower : ∀ i, (w i).im < 0 := by
    intro i
    change ((z i)⁻¹).im < 0
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hz i))
      (Complex.normSq_pos.mpr (hz0 i))
  have hformula := eval₂_reverseAt_mul_powerProduct d f hd w hw0
  have hleft : MvPolynomial.eval₂ Complex.ofRealHom z (reverseAt d f) *
      powerProduct d w = MvPolynomial.eval₂ Complex.ofRealHom w f := by
    simpa only [w, inv_inv] using hformula
  intro hzero
  rw [hzero, zero_mul] at hleft
  exact strongRayleighRealPolynomial_lower hf w hwlower hleft.symm

end LargestTypicalDegrees.Concentration.Phase6
