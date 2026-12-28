/-
Square-summable Bessel convolutions and their absolute summability.
-/
import BesselCommutatorOperators

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Pointwise absolute values in `ℓ²`. -/
noncomputable def lpAbs {𝕜 : Type*} [RCLike 𝕜] (f : ℓ²(ℤ, 𝕜)) : ℓ²(ℤ, ℝ) :=
  ⟨fun i => ‖f i‖, (lp.memℓp f).norm⟩

@[simp] theorem lpAbs_apply {𝕜 : Type*} [RCLike 𝕜] (f : ℓ²(ℤ, 𝕜)) (i : ℤ) :
    lpAbs f i = ‖f i‖ := rfl

lemma norm_lpAbs {𝕜 : Type*} [RCLike 𝕜] (f : ℓ²(ℤ, 𝕜)) : ‖lpAbs f‖ = ‖f‖ := by
  have h0 := lp.norm_rpow_eq_tsum (p := 2)
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (lpAbs f)
  have h1 := lp.norm_rpow_eq_tsum (p := 2)
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h0 h1
  have hs : ‖lpAbs f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h0, h1]
    apply tsum_congr
    intro i
    simp [lpAbs_apply, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (lpAbs f), norm_nonneg f]

/-- Cauchy--Schwarz in `ℓ²`, in the form used for convolution rows. -/
lemma lp_sum_norm_mul_le {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : ℓ²(ℤ, 𝕜₁)) (g : ℓ²(ℤ, 𝕜₂)) :
    (∑' i : ℤ, ‖f i‖ * ‖g i‖) ≤ ‖f‖ * ‖g‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (lpAbs f) (lpAbs g)
  rw [lp.inner_eq_tsum] at h
  have heq : (fun i : ℤ => inner (𝕜 := ℝ) (lpAbs f i) (lpAbs g i)) =
      (fun i => ‖f i‖ * ‖g i‖) := by
    funext i
    simp [RCLike.inner_apply, mul_comm]
  rw [heq] at h
  have hnon : 0 ≤ ∑' i : ℤ, ‖f i‖ * ‖g i‖ :=
    tsum_nonneg (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_of_nonneg hnon, norm_lpAbs, norm_lpAbs] at h
  exact h

/-- Bessel coefficients as a square-summable sequence. -/
lemma memLp_besselJZ (x : ℝ) : Memℓp (fun k : ℤ => besselJZ k x) 2 := by
  have h1 : Memℓp (fun k : ℤ => besselJZ k x) 1 := by
    apply memℓp_gen
    change Summable (fun k : ℤ => ‖besselJZ k x‖ ^ (1 : ℝ))
    simp only [Real.rpow_one]
    exact (summable_besselJZ x).norm
  exact h1.of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Bessel coefficients as an element of `ℓ²(ℤ,ℝ)`. -/
noncomputable def besselLp (x : ℝ) : ℓ²(ℤ, ℝ) :=
  ⟨fun k => besselJZ k x, memLp_besselJZ x⟩

@[simp] theorem besselLp_apply (x : ℝ) (k : ℤ) : besselLp x k = besselJZ k x := rfl

/-- Reflection on bilateral square-summable sequences. -/
noncomputable def lpReflect : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) := by
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  have hmem (f : ℓ²(ℤ, ℂ)) : Memℓp (fun i => f (-i)) 2 := by
    apply memℓp_gen
    have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have he := (e.summable_iff).2 hs
    simpa only [Function.comp_def, e, Equiv.neg_apply] using he
  have hnorm (f : ℓ²(ℤ, ℂ)) :
      ‖(⟨fun i => f (-i), hmem f⟩ : ℓ²(ℤ, ℂ))‖ = ‖f‖ := by
    have hs : ‖(⟨fun i => f (-i), hmem f⟩ : ℓ²(ℤ, ℂ))‖ ^ 2 = ‖f‖ ^ 2 := by
      have h0 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (⟨fun i => f (-i), hmem f⟩ : ℓ²(ℤ, ℂ))
      have h1 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h0 h1
      calc
        _ = ∑' i : ℤ, ‖f (-i)‖ ^ (2 : ℕ) := h0
        _ = ∑' i : ℤ, ‖f i‖ ^ (2 : ℕ) := e.tsum_eq (fun i => ‖f i‖ ^ (2 : ℕ))
        _ = ‖f‖ ^ 2 := h1.symm
    nlinarith [norm_nonneg (⟨fun i => f (-i), hmem f⟩ : ℓ²(ℤ, ℂ)), norm_nonneg f]
  exact LinearIsometryEquiv.mk
    { toFun := fun f => ⟨fun i => f (-i), hmem f⟩
      invFun := fun f => ⟨fun i => f (-i), hmem f⟩
      left_inv := fun f => by apply lp.ext; funext i; simp
      right_inv := fun f => by apply lp.ext; funext i; simp
      map_add' := fun _ _ => by apply lp.ext; funext i; rfl
      map_smul' := fun _ _ => by apply lp.ext; funext i; rfl } hnorm

@[simp] theorem lpReflect_apply (f : ℓ²(ℤ, ℂ)) (i : ℤ) : lpReflect f i = f (-i) := by
  unfold lpReflect
  rfl

/-- Absolute summability of a two-Bessel convolution against an `ℓ²` vector. -/
theorem summable_bessel_convolution (x y : ℝ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    Summable (fun p : ℤ × ℤ =>
      ‖(besselJZ (i - p.1) x : ℂ)‖ * ‖(besselJZ (p.1 - p.2) y : ℂ)‖ * ‖f p.2‖) := by
  let M : ℤ × ℤ → ℝ := fun p =>
    ‖(besselJZ (i - p.1) x : ℂ)‖ * ‖(besselJZ (p.1 - p.2) y : ℂ)‖ * ‖f p.2‖
  have hM0 : 0 ≤ M := by
    intro p
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hrow (a : ℤ) : Summable (fun b : ℤ => M (a, b)) := by
    have hs := lp.summable_mul (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
      (besselLp y) (lpAbs (lpShift a (lpReflect f)))
    have hs1 := hs.mul_left ‖(besselJZ (i - a) x : ℂ)‖
    have hre := (Equiv.subLeft a).summable_iff.2 hs1
    apply Summable.of_norm_bounded hre
    intro b
    dsimp [M]
    rw [abs_of_nonneg (hM0 (a, b))]
    simp only [M, Complex.norm_real, Equiv.subLeft_apply, lpAbs_apply,
      lpShift_apply, lpReflect_apply]
    rw [show -(a - b - a) = b by ring]
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simp [mul_assoc]
  have hrowBound (a : ℤ) : (∑' b : ℤ, M (a, b)) ≤
      ‖(besselJZ (i - a) x : ℂ)‖ * (‖besselLp y‖ * ‖f‖) := by
    dsimp [M]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := lp_sum_norm_mul_le (besselLp y) (lpAbs (lpShift a (lpReflect f)))
    have hre := (Equiv.subLeft a).tsum_eq (fun c : ℤ =>
      ‖besselLp y c‖ * ‖(lpAbs (lpShift a (lpReflect f))) c‖)
    simp only [Complex.norm_real]
    calc
      (∑' b : ℤ, ‖besselJZ (a - b) y‖ * ‖f b‖) =
          ∑' c : ℤ, ‖besselLp y c‖ * ‖(lpAbs (lpShift a (lpReflect f))) c‖ := by
        rw [← hre]
        apply tsum_congr
        intro b
        simp [Equiv.subLeft_apply, lpAbs_apply, lpShift_apply, lpReflect_apply,
          besselLp_apply, Complex.norm_real]
      _ ≤ ‖besselLp y‖ * ‖lpAbs (lpShift a (lpReflect f))‖ := h
      _ = ‖besselLp y‖ * ‖f‖ := by rw [norm_lpAbs, (lpShift a).norm_map, lpReflect.norm_map]
  have houter : Summable (fun a : ℤ => ∑' b : ℤ, M (a, b)) := by
    let C : ℝ := ‖besselLp y‖ * ‖f‖
    have hmajor : Summable (fun a : ℤ => ‖(besselJZ (i - a) x : ℂ)‖ * C) := by
      have hs := (summable_besselJZ x).norm.mul_right C
      have hre := (Equiv.subLeft i).summable_iff.2 hs
      simpa only [Function.comp_def, Equiv.subLeft_apply, Complex.norm_real, C] using hre
    apply Summable.of_nonneg_of_le (f := fun a : ℤ => ‖(besselJZ (i - a) x : ℂ)‖ * C)
    · intro a
      exact tsum_nonneg (fun b => hM0 (a, b))
    · intro a
      exact hrowBound a
    · exact hmajor
  exact (summable_prod_of_nonneg hM0).2 ⟨hrow, houter⟩

end LargestTypicalDegrees
