/-
Diagonal multipliers on bilateral square-summable sequences.
-/
import BesselShiftOperator

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- A diagonal multiplier whose weights are bounded by one. -/
noncomputable def lpDiagonalUnit (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := by
  have hmem (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (f : ℓ²(ℤ, ℂ)) :
      Memℓp (fun i => w i * f i) 2 := by
    apply memℓp_gen
    have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    apply Summable.of_norm_bounded hs
    intro i
    have hprod : ‖w i * f i‖ ≤ ‖f i‖ := by
      rw [norm_mul]
      calc
        ‖w i‖ * ‖f i‖ ≤ 1 * ‖f i‖ :=
          mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
        _ = ‖f i‖ := by ring
    have hsq : ‖w i * f i‖ ^ 2 ≤ ‖f i‖ ^ 2 := by
      nlinarith [norm_nonneg (w i * f i), norm_nonneg (f i)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg _)] using hsq
  have hcont (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (f : ℓ²(ℤ, ℂ)) :
      ‖(⟨fun i => w i * f i, hmem w hw f⟩ : ℓ²(ℤ, ℂ))‖ ≤ 1 * ‖f‖ := by
    have hsq : ‖(⟨fun i => w i * f i, hmem w hw f⟩ : ℓ²(ℤ, ℂ))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have h0 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (⟨fun i => w i * f i, hmem w hw f⟩ : ℓ²(ℤ, ℂ))
      have h1 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h0 h1
      rw [h0, h1]
      have hsd : Summable (fun i => ‖w i * f i‖ ^ (2 : ℕ)) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (hmem w hw f).summable (by norm_num)
      have hsf : Summable (fun i => ‖f i‖ ^ (2 : ℕ)) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp f).summable (by norm_num)
      apply Summable.tsum_le_tsum _ hsd hsf
      intro i
      have hprod : ‖w i * f i‖ ≤ ‖f i‖ := by
        rw [norm_mul]
        calc
          ‖w i‖ * ‖f i‖ ≤ 1 * ‖f i‖ :=
            mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
          _ = ‖f i‖ := by ring
      nlinarith [norm_nonneg (w i * f i), norm_nonneg (f i)]
    nlinarith [norm_nonneg (⟨fun i => w i * f i, hmem w hw f⟩ : ℓ²(ℤ, ℂ)), norm_nonneg f]
  exact LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => w i * f i, hmem w hw f⟩
      map_add' := fun _ _ => by apply lp.ext; funext i; change w i * (_ + _) = _ + _; ring
      map_smul' := fun _ _ => by apply lp.ext; funext i; dsimp; ring } 1 (hcont w hw)

@[simp] theorem lpDiagonalUnit_apply (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (f : ℓ²(ℤ, ℂ)) (i : ℤ) : lpDiagonalUnit w hw f i = w i * f i := by
  unfold lpDiagonalUnit
  rfl

/-- Extensionality from inner products on the left. -/
theorem clm_eq_of_inner_left {A B : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)}
    (h : ∀ x y, inner ℂ x (A y) = inner ℂ x (B y)) : A = B := by
  apply ContinuousLinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, h, sub_self]

/-- The adjoint of a bounded diagonal multiplier uses conjugate weights. -/
theorem adjoint_lpDiagonalUnit (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ContinuousLinearMap.adjoint (lpDiagonalUnit w hw) =
      lpDiagonalUnit (fun i => (starRingEnd ℂ) (w i)) (fun i => by
        rw [RCLike.norm_conj]
        exact hw i) := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_adjoint]
  apply clm_eq_of_inner_left
  intro x y
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]

/-- The diagonal phase multiplier. -/
noncomputable def lpPhase (u : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  lpDiagonalUnit (fun i : ℤ => Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I))
    (fun i => by
      convert norm_exp_int_mul_ofReal_mul_I i u |>.le)

@[simp] theorem lpPhase_apply (u : ℝ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    lpPhase u f i = Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) * f i := by
  unfold lpPhase
  rw [lpDiagonalUnit_apply]

/-- Projection onto negative sites. -/
noncomputable def lpNeg : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  lpDiagonalUnit (fun i : ℤ => if i < 0 then 1 else 0) (fun i => by
    split_ifs <;> norm_num)

@[simp] theorem lpNeg_apply (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    lpNeg f i = if i < 0 then f i else 0 := by
  unfold lpNeg
  rw [lpDiagonalUnit_apply]
  split_ifs <;> simp

/-- Adjoint of the phase multiplier. -/
theorem adjoint_lpPhase (u : ℝ) :
    ContinuousLinearMap.adjoint (lpPhase u) = lpPhase (-u) := by
  unfold lpPhase
  rw [adjoint_lpDiagonalUnit]
  congr 1
  funext i
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_neg]

/-- The negative-site projection is self-adjoint. -/
theorem adjoint_lpNeg : ContinuousLinearMap.adjoint lpNeg = lpNeg := by
  unfold lpNeg
  rw [adjoint_lpDiagonalUnit]
  congr 1
  funext i
  split_ifs <;> simp

end LargestTypicalDegrees
