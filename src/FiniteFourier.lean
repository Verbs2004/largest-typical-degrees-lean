import Mathlib.Analysis.Fourier.AddCircle

/-!
# Finite Fourier polynomials on the unit circle

A finite real sequence on `ℤ` is identified with a trigonometric polynomial on
`AddCircle (2π)`.  Its Fourier coefficients and Parseval identity are recorded
in a form directly usable for discrete `H^(1/2)` estimates.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The trigonometric polynomial with coefficients `u` on the finite set `s`. -/
noncomputable def finiteFourier (s : Finset ℤ) (u : ℤ → ℝ) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ∑ j ∈ s, (u j : ℂ) • fourier j

@[simp] theorem finiteFourier_apply (s : Finset ℤ) (u : ℤ → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    finiteFourier s u x = ∑ j ∈ s, (u j : ℂ) * fourier j x := by
  simp [finiteFourier, ContinuousMap.sum_apply]

/-- Fourier coefficients recover the finite sequence, with zero outside its
chosen box. -/
theorem fourierCoeff_finiteFourier (s : Finset ℤ) (u : ℤ → ℝ) (n : ℤ) :
    fourierCoeff (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) n =
      if n ∈ s then (u n : ℂ) else 0 := by
  rw [show (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) =
      (∑ j ∈ s, fun x : AddCircle (2 * Real.pi) => (u j : ℂ) * fourier j x) by
    funext x
    simpa only [Finset.sum_apply] using finiteFourier_apply s u x]
  rw [fourierCoeff.sum (T := 2 * Real.pi)]
  · rw [Finset.sum_apply]
    simp only [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq s n (fun x => (u x : ℂ))
  · intro j hj
    exact ((fourier j).memLp AddCircle.haarAddCircle ℂ |>.integrable le_rfl).const_mul _

/-- The coefficient sequence is supported on the defining finite box. -/
theorem finiteFourier_coeff_eq_zero_of_notMem {s : Finset ℤ} {u : ℤ → ℝ}
    {n : ℤ} (hn : n ∉ s) :
    fourierCoeff (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) n = 0 := by
  rw [fourierCoeff_finiteFourier, if_neg hn]

/-- Parseval for a finite Fourier polynomial, with the integral normalized by
`1/(2π)` on `[-π,π]`. -/
theorem finiteFourier_parseval (s : Finset ℤ) (u : ℤ → ℝ) :
    (∑ n ∈ s, u n ^ 2) = (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, ‖finiteFourier s u θ‖ ^ 2 := by
  let F := finiteFourier s u
  let F2 := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F
  have H := tsum_sq_fourierCoeff F2
  have hcoeff (n : ℤ) : fourierCoeff (F2 : AddCircle (2 * Real.pi) → ℂ) n =
      if n ∈ s then (u n : ℂ) else 0 := by
    rw [fourierCoeff_toLp]
    exact fourierCoeff_finiteFourier s u n
  simp_rw [hcoeff] at H
  rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])] at H
  have hnorm (n : ℤ) (hn : n ∈ s) : ‖(if n ∈ s then (u n : ℂ) else 0)‖ ^ 2 = u n ^ 2 := by
    simp [hn, Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.sum_congr rfl (fun n hn => hnorm n hn)] at H
  have hInt : (∫ x : AddCircle (2 * Real.pi), ‖(F2 : AddCircle (2 * Real.pi) → ℂ) x‖ ^ 2
        ∂AddCircle.haarAddCircle) =
      ∫ x : AddCircle (2 * Real.pi), ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F] with x hx
    change ‖(ContinuousMap.toAEEqFun AddCircle.haarAddCircle F :
      AddCircle (2 * Real.pi) → ℂ) x‖ ^ 2 = ‖F x‖ ^ 2
    rw [hx]
  rw [hInt] at H
  rw [H, AddCircle.integral_haarAddCircle]
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x => ‖F x‖ ^ 2)
  have hp' : (∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2) =
      ∫ x : AddCircle (2 * Real.pi), ‖F x‖ ^ 2 := by
    convert hp using 1 <;> ring
  rw [hp']
  simp only [smul_eq_mul]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Multiplication by the shift character, minus the identity. -/
noncomputable def fourierShift (h : ℤ) (F : C(AddCircle (2 * Real.pi), ℂ)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  (fourier (-h) - 1) * F

@[simp] theorem fourierShift_apply (h : ℤ) (F : C(AddCircle (2 * Real.pi), ℂ))
    (x : AddCircle (2 * Real.pi)) :
    fourierShift h F x = (fourier (-h) x - 1) * F x := rfl

/-- The coefficient of the character-translated finite Fourier polynomial. -/
theorem fourierCoeff_translate_finiteFourier (s : Finset ℤ) (u : ℤ → ℝ)
    (h n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) =>
      fourier (-h) x * finiteFourier s u x) n =
        if n + h ∈ s then (u (n + h) : ℂ) else 0 := by
  rw [show (fun x : AddCircle (2 * Real.pi) => fourier (-h) x * finiteFourier s u x) =
      (∑ j ∈ s, fun x : AddCircle (2 * Real.pi) => (u j : ℂ) * fourier (j - h) x) by
    funext x
    simp only [Finset.sum_apply, finiteFourier_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      fourier (-h) x * ((u j : ℂ) * fourier j x) =
          (u j : ℂ) * (fourier (-h) x * fourier j x) := by ring
      _ = (u j : ℂ) * fourier (j - h) x := by
        rw [← fourier_add]
        congr 2
        ring]
  rw [fourierCoeff.sum (T := 2 * Real.pi)]
  · rw [Finset.sum_apply]
    simp only [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    have heq (j : ℤ) : (n = j - h) = (j = n + h) := by
      apply propext
      omega
    simp_rw [heq]
    exact Finset.sum_ite_eq' s (n + h) (fun j => (u j : ℂ))
  · intro j hj
    exact (fourier (j - h)).memLp AddCircle.haarAddCircle ℂ |>.integrable le_rfl |>.const_mul _

/-- Shifted coefficients are precisely finite differences of the original
real sequence, provided the chosen box contains its support. -/
theorem fourierCoeff_fourierShift_finiteFourier (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (h n : ℤ) :
    fourierCoeff (fourierShift h (finiteFourier s u) :
      AddCircle (2 * Real.pi) → ℂ) n = ((u (n + h) - u n : ℝ) : ℂ) := by
  have hfun : (fourierShift h (finiteFourier s u) : AddCircle (2 * Real.pi) → ℂ) =
      (fun x => fourier (-h) x * finiteFourier s u x) - finiteFourier s u := by
    funext x
    simp only [fourierShift_apply, Pi.sub_apply]
    ring
  have ht : MeasureTheory.Integrable (fun x : AddCircle (2 * Real.pi) =>
      fourier (-h) x * finiteFourier s u x) AddCircle.haarAddCircle :=
    ((fourier (-h)) * finiteFourier s u).memLp AddCircle.haarAddCircle ℂ |>.integrable le_rfl
  have hF : MeasureTheory.Integrable (finiteFourier s u :
      AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
    (finiteFourier s u).memLp AddCircle.haarAddCircle ℂ |>.integrable le_rfl
  rw [hfun]
  unfold fourierCoeff
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (ht.fourier_smul _) (hF.fourier_smul _)]
  change fourierCoeff (fun x : AddCircle (2 * Real.pi) =>
    fourier (-h) x * finiteFourier s u x) n -
      fourierCoeff (finiteFourier s u : AddCircle (2 * Real.pi) → ℂ) n = _
  rw [fourierCoeff_translate_finiteFourier, fourierCoeff_finiteFourier]
  by_cases hnh : n + h ∈ s <;> by_cases hn : n ∈ s
  · simp [hnh, hn]
  · simp [hnh, hn, hu n hn]
  · simp [hnh, hn, hu (n + h) hnh]
  · simp [hnh, hn, hu (n + h) hnh, hu n hn]

/-- Parseval for every continuous function on the circle, in normalized
interval-integral form. -/
theorem continuousMap_parseval (F : C(AddCircle (2 * Real.pi), ℂ)) :
    (∑' n : ℤ, ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2 := by
  let F2 := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F
  have H := tsum_sq_fourierCoeff F2
  have hcoeff (n : ℤ) : fourierCoeff (F2 : AddCircle (2 * Real.pi) → ℂ) n =
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n := by
    rw [fourierCoeff_toLp]
  simp_rw [hcoeff] at H
  have hInt : (∫ x : AddCircle (2 * Real.pi), ‖(F2 : AddCircle (2 * Real.pi) → ℂ) x‖ ^ 2
        ∂AddCircle.haarAddCircle) =
      ∫ x : AddCircle (2 * Real.pi), ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F] with x hx
    change ‖(ContinuousMap.toAEEqFun AddCircle.haarAddCircle F :
      AddCircle (2 * Real.pi) → ℂ) x‖ ^ 2 = ‖F x‖ ^ 2
    rw [hx]
  rw [hInt] at H
  rw [H, AddCircle.integral_haarAddCircle]
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x => ‖F x‖ ^ 2)
  have hp' : (∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2) =
      ∫ x : AddCircle (2 * Real.pi), ‖F x‖ ^ 2 := by
    convert hp using 1 <;> ring
  rw [hp']
  simp only [smul_eq_mul]

/-- Parseval for the squared `h`-shift of a finitely supported real sequence. -/
theorem finiteFourier_shift_parseval (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ j ∉ s, u j = 0) (h : ℤ) :
    (∑' n : ℤ, (u (n + h) - u n) ^ 2) = (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, ‖fourierShift h (finiteFourier s u) θ‖ ^ 2 := by
  rw [← continuousMap_parseval]
  apply tsum_congr
  intro n
  rw [fourierCoeff_fourierShift_finiteFourier s u hu h n]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end LargestTypicalDegrees
