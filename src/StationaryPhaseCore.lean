/-
Stationary-phase estimates for quadratic phases with signed amplitudes.

The accepted weighted van der Corput theorem assumes a nonnegative amplitude.
We first remove that restriction by adding a constant, then integrate by parts
for amplitudes having a double zero at a stationary endpoint.
-/
import BesselWeightedOscillatory

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Signed-amplitude form of the optimized second-derivative van der Corput
bound.  The numerical constant is deliberately not optimized. -/
theorem norm_integral_mul_cexp_le_of_concave_sqrt_abs
    (f fp fpp A A' : ℝ → ℝ) {a b M Amax B : ℝ}
    (hab : a ≤ b) (hM : 0 < M) (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hA : ∀ θ ∈ Set.uIcc a b, HasDerivAt A (A' θ) θ)
    (hA'cont : ContinuousOn A' (Set.uIcc a b))
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ)
    (hAb : ∀ θ ∈ Set.uIcc a b, |A θ| ≤ Amax)
    (hA'b : ∀ θ ∈ Set.uIcc a b, |A' θ| ≤ B) :
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (24 * Amax + B * (b - a)) / Real.sqrt M := by
  let C : ℝ → ℝ := fun _ => Amax
  let D : ℝ → ℝ := fun θ => A θ + C θ
  let D' : ℝ → ℝ := fun θ => A' θ
  have hD (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : HasDerivAt D (D' θ) θ := by
    simpa [D, D', C] using (hA θ hθ).add_const Amax
  have hDcont : ContinuousOn D' (Set.uIcc a b) := hA'cont
  have hD0 (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : 0 ≤ D θ := by
    have h := neg_le_of_abs_le (hAb θ hθ)
    dsimp [D, C]
    linarith
  have hDmax (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : D θ ≤ 2 * Amax := by
    have h := le_of_abs_le (hAb θ hθ)
    dsimp [D, C]
    linarith
  have hmain := norm_integral_mul_cexp_le_of_concave_sqrt f fp fpp D D'
    hab hM (by positivity : 0 ≤ 2 * Amax) hB hf hfp hfppcont hD hDcont hMpp
    hD0 hDmax hA'b
  have hconst := norm_integral_cexp_le_eight_div_sqrt f fp fpp hab hM hf hfp
    hfppcont hMpp
  have hsplit : (∫ θ in a..b, (D θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)) =
      (∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)) +
        (Amax : ℂ) * ∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp [D, C]
      push_cast
      ring
    · exact ContinuousOn.intervalIntegrable (μ := volume)
        ((Complex.continuous_ofReal.comp_continuousOn
          (HasDerivAt.continuousOn hA)).mul
        (((Complex.continuous_ofReal.comp_continuousOn
          (HasDerivAt.continuousOn hf)).mul continuousOn_const).cexp))
    · exact (continuousOn_const.mul
        (((Complex.continuous_ofReal.comp_continuousOn
          (HasDerivAt.continuousOn hf)).mul continuousOn_const).cexp)).intervalIntegrable
  rw [hsplit] at hmain
  have hnormconst : ‖(Amax : ℂ) * ∫ θ in a..b,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ Amax * (8 / Real.sqrt M) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hAmax]
    exact mul_le_mul_of_nonneg_left hconst hAmax
  let X : ℂ := ∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  let Y : ℂ := (Amax : ℂ) * ∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)
  have hmain' : ‖X + Y‖ ≤ (8 * (2 * Amax) + B * (b - a)) / Real.sqrt M := hmain
  have hnormconst' : ‖Y‖ ≤ Amax * (8 / Real.sqrt M) := hnormconst
  have htriangle : ‖∫ θ in a..b, (A θ : ℂ) *
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (8 * (2 * Amax) + B * (b - a)) / Real.sqrt M +
        Amax * (8 / Real.sqrt M) := by
    change ‖X‖ ≤ _
    calc
      ‖X‖ = ‖(X + Y) - Y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖X + Y‖ + ‖Y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hmain' hnormconst'
  calc
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ _ := htriangle
    _ = (24 * Amax + B * (b - a)) / Real.sqrt M := by ring

/-- Quadratic stationary endpoint with a double-zero residual.  If
`R v = v * U v` and `U` vanishes at both endpoints, one integration by parts
followed by van der Corput gives order `K⁻³/²`. -/
theorem norm_integral_quadratic_residual_le
    (R U U' U'' : ℝ → ℝ) {L K Amax B : ℝ}
    (hL : 0 ≤ L) (hK : 0 < K) (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hR : ∀ θ ∈ Set.uIcc 0 L, R θ = θ * U θ)
    (hU : ∀ θ ∈ Set.uIcc 0 L, HasDerivAt U (U' θ) θ)
    (hU' : ∀ θ ∈ Set.uIcc 0 L, HasDerivAt U' (U'' θ) θ)
    (hU''cont : ContinuousOn U'' (Set.uIcc 0 L))
    (hU0 : U 0 = 0) (hUL : U L = 0)
    (hUb : ∀ θ ∈ Set.uIcc 0 L, |U' θ| ≤ Amax)
    (hU'b : ∀ θ ∈ Set.uIcc 0 L, |U'' θ| ≤ B) :
    ‖∫ θ in 0..L, (R θ : ℂ) *
      Complex.exp (((-(K * θ ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤
        (24 * Amax + B * L) / (2 * K * Real.sqrt (2 * K)) := by
  let f : ℝ → ℝ := fun θ => -(K * θ ^ 2)
  let fp : ℝ → ℝ := fun θ => -(2 * K * θ)
  let fpp : ℝ → ℝ := fun _ => -(2 * K)
  let E : ℝ → ℂ := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)
  let E' : ℝ → ℂ := fun θ => (fp θ : ℂ) * Complex.I * E θ
  let W : ℝ → ℂ := fun θ => -E θ / ((2 * K : ℝ) * Complex.I)
  let W' : ℝ → ℂ := fun θ => (θ : ℂ) * E θ
  have hf (θ : ℝ) : HasDerivAt f (fp θ) θ := by
    have h := (hasDerivAt_pow 2 θ).const_mul K |>.neg
    convert! h using 1 <;> ring
  have hfp (θ : ℝ) : HasDerivAt fp (fpp θ) θ := by
    have h := (hasDerivAt_id θ).const_mul (2 * K) |>.neg
    convert! h using 1 <;> ring
  have hE (θ : ℝ) : HasDerivAt E (E' θ) θ := by
    have h := ((hf θ).ofReal_comp.mul_const Complex.I).cexp
    convert! h using 1 <;> (try simp [E, E']) <;> ring
  have hW (θ : ℝ) : HasDerivAt W (W' θ) θ := by
    have h := (hE θ).neg.div_const ((2 * K : ℝ) * Complex.I)
    have hKi : ((2 * K : ℝ) : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    convert! h using 1
    simp only [W, W', E', fp]
    field_simp [hKi, Complex.ofReal_ne_zero.mpr hK.ne']
    push_cast
    ring
  have hprod (θ : ℝ) (hθ : θ ∈ Set.uIcc 0 L) :
      (U θ : ℂ) * W' θ = (R θ : ℂ) * E θ := by
    rw [hR θ hθ]
    dsimp [W']
    push_cast
    ring
  have hUcont : ContinuousOn (fun θ => (U θ : ℂ)) (Set.uIcc 0 L) :=
    Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hU)
  have hWcont : ContinuousOn W (Set.uIcc 0 L) := by
    apply ContinuousOn.div
    · exact ((((Complex.continuous_ofReal.comp_continuousOn
      (HasDerivAt.continuousOn (fun θ hθ => hf θ))).mul continuousOn_const).cexp).neg)
    · exact continuousOn_const
    · intro θ hθ
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hU'cont : ContinuousOn (fun θ => (U' θ : ℂ)) (Set.uIcc 0 L) :=
    Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hU')
  have hW'cont : ContinuousOn W' (Set.uIcc 0 L) := by
    exact Complex.continuous_ofReal.continuousOn.mul
      (((Complex.continuous_ofReal.comp_continuousOn
        (HasDerivAt.continuousOn (fun θ hθ => hf θ))).mul continuousOn_const).cexp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hWcont
    (fun θ hθ => (hU θ (by exact ⟨hθ.1.le, hθ.2.le⟩)).ofReal_comp)
    (fun θ hθ => hW θ)
    hU'cont.intervalIntegrable hW'cont.intervalIntegrable
  have heq : (∫ θ in 0..L, (R θ : ℂ) * E θ) =
      (((2 * K : ℝ) : ℂ) * Complex.I)⁻¹ *
        ∫ θ in 0..L, (U' θ : ℂ) * E θ := by
    have hform : (∫ θ in 0..L, (R θ : ℂ) * E θ) =
        ∫ θ in 0..L, (U θ : ℂ) * W' θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact (hprod θ hθ).symm
    rw [hform, hibp, hU0, hUL]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp [W]
    have hKi : ((2 * K : ℝ) : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    field_simp [hKi]
  have hmain := norm_integral_mul_cexp_le_of_concave_sqrt_abs f fp fpp U' U''
    hL (show 0 < 2 * K by positivity) hAmax hB
    (fun θ hθ => hf θ) (fun θ hθ => hfp θ)
    (by dsimp [fpp]; fun_prop)
    (fun θ hθ => hU' θ hθ) hU''cont
    (fun θ hθ => by dsimp [fpp]; linarith) hUb hU'b
  have hmain' : ‖∫ θ in 0..L, (U' θ : ℂ) * E θ‖ ≤
      (24 * Amax + B * L) / Real.sqrt (2 * K) := by
    simpa only [E, sub_zero] using hmain
  rw [heq, norm_mul, norm_inv]
  have hnormKi : ‖((2 * K : ℝ) : ℂ) * Complex.I‖ = 2 * K := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnormKi]
  have hden : 0 < 2 * K * Real.sqrt (2 * K) := by positivity
  calc
    (2 * K)⁻¹ * ‖∫ θ in 0..L, (U' θ : ℂ) * E θ‖ ≤
        (2 * K)⁻¹ * ((24 * Amax + B * L) / Real.sqrt (2 * K)) := by
      exact mul_le_mul_of_nonneg_left hmain' (by positivity)
    _ = (24 * Amax + B * L) / (2 * K * Real.sqrt (2 * K)) := by
      field_simp [ne_of_gt hK]

end LargestTypicalDegrees
