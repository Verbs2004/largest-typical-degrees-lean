import GlobalMayaHeight
import FirstVariationPairing

/-!
# Exterior energy and first variation for an actual Maya configuration

The exterior correction is nonnegative and pairs with a nonpositive cumulative
discrepancy on both exterior arms.  Hence the exterior energy is nonnegative.
The remaining first-variation error is bounded by the accepted uniform
potential-difference estimate and any supplied cumulative-height bound.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Left initial-segment formula for the centered cumulative discrepancy. -/
theorem cumulativeDiscrepancy_eq_sum_Ico_left
    {x : ℤ → ℝ} {N : ℕ} {j : ℤ} (hj : -(N : ℤ) - 1 ≤ j) :
    cumulativeDiscrepancy x N j = ∑ i ∈ Finset.Ico (-(N : ℤ) - 1) j, x i := by
  let h : ℕ := Int.toNat (j - (-(N : ℤ) - 1))
  have heq : -(N : ℤ) - 1 + (h : ℤ) = j := by
    dsimp [h]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have H := intervalSum_eq_cumulativeDiscrepancy_diff x N (-(N : ℤ) - 1) h
  rw [heq] at H
  unfold intervalSum at H
  rw [heq] at H
  have hbase : cumulativeDiscrepancy x N (-(N : ℤ) - 1) = 0 := by
    simp [cumulativeDiscrepancy]
  rw [hbase] at H
  simpa only [intervalSum, sub_zero] using H.symm

/-- Zero charge gives the right-exterior formula for the cumulative
discrepancy. -/
theorem cumulativeDiscrepancy_add_sum_Ico_right
    {x : ℤ → ℝ} {N : ℕ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0) {j : ℤ} (hj : j ≤ (N : ℤ) + 1) :
    cumulativeDiscrepancy x N j + ∑ i ∈ Finset.Ico j ((N : ℤ) + 1), x i = 0 := by
  let h : ℕ := Int.toNat (((N : ℤ) + 1) - j)
  have heq : j + (h : ℤ) = (N : ℤ) + 1 := by
    dsimp [h]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have H := intervalSum_eq_cumulativeDiscrepancy_diff x N j h
  rw [heq] at H
  unfold intervalSum at H
  rw [heq] at H
  have hright : cumulativeDiscrepancy x N ((N : ℤ) + 1) = 0 := by
    apply cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum
    simp [supportBox]
  rw [hright] at H
  linarith

/-- The centered cumulative discrepancy is nonpositive on the left exterior
arm of the arcsine support. -/
theorem cumulativeDiscrepancy_arcsine_nonpos_left
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ} {j : ℤ}
    (hjlo : -(N : ℤ) - 1 ≤ j) (hj : j ≤ -⌈2 * t⌉) :
    cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N j ≤ 0 := by
  rw [cumulativeDiscrepancy_eq_sum_Ico_left hjlo]
  apply Finset.sum_nonpos
  intro i hi
  have hij : i < j := (Finset.mem_Ico.mp hi).2
  have hi' : i < -⌈2 * t⌉ := lt_of_lt_of_le hij hj
  rw [show mayaPerturbation μ (smoothedArcsine t) i =
    (eta μ i : ℝ) - smoothedArcsine t i from rfl,
    smoothedArcsine_eq_one_of_lt_neg_ceil ht hi']
  rcases eta_eq_zero_or_one μ i with he | he <;> simp [he]

/-- The centered cumulative discrepancy is nonpositive on the right exterior
arm of the arcsine support. -/
theorem cumulativeDiscrepancy_arcsine_nonpos_right
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    {j : ℤ} (hjhi : j ≤ (N : ℤ) + 1) (hj : ⌈2 * t⌉ ≤ j) :
    cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N j ≤ 0 := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have H := cumulativeDiscrepancy_add_sum_Ico_right hx hsum hjhi
  have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico j ((N : ℤ) + 1), x i := by
    apply Finset.sum_nonneg
    intro i hi
    have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
    have hi' : ⌈2 * t⌉ ≤ i := hj.trans hji
    change 0 ≤ (eta μ i : ℝ) - smoothedArcsine t i
    rw [smoothedArcsine_eq_zero_of_ceil_le ht hi']
    rcases eta_eq_zero_or_one μ i with he | he <;> simp [he]
  change cumulativeDiscrepancy x N j ≤ 0
  linarith

/-- The arcsine exterior potential correction is nonnegative. -/
theorem arcsinePotentialCorrection_nonneg {t : ℝ} (ht : 0 < t) (i : ℤ) :
    0 ≤ arcsinePotentialCorrection t (i : ℝ) := by
  unfold arcsinePotentialCorrection
  split_ifs with hi
  · exact le_rfl
  · apply Real.arcosh_nonneg
    have hgt : 2 * t < |(i : ℝ)| := lt_of_not_ge hi
    rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
    nlinarith

/-- The nonnegative exterior energy in the exact first-variation expansion. -/
noncomputable def arcsineExteriorEnergy (t : ℝ) (N : ℕ) (x : ℤ → ℝ) : ℝ :=
  -2 * ∑ i ∈ supportBox N,
    arcsinePotentialCorrection t (i : ℝ) * cumulativeDiscrepancy x N i

/-- The first-variation error after inserting the exterior correction. -/
noncomputable def arcsineFirstVariationError (t : ℝ) (L N : ℕ) (x : ℤ → ℝ) : ℝ :=
  2 * ∑ i ∈ supportBox N,
    ((truncPotential t L (smoothedArcsine t) i -
      truncPotential t L (smoothedArcsine t) (i - 1)) +
      arcsinePotentialCorrection t (i : ℝ)) * cumulativeDiscrepancy x N i

/-- **Nonnegativity of the actual exterior energy.** -/
theorem arcsineExteriorEnergy_nonneg
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    0 ≤ arcsineExteriorEnergy t N (mayaPerturbation μ (smoothedArcsine t)) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  have hsum : (∑ i ∈ supportBox N,
      arcsinePotentialCorrection t (i : ℝ) * cumulativeDiscrepancy x N i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hc := arcsinePotentialCorrection_nonneg ht i
    by_cases hint : |(i : ℝ)| ≤ 2 * t
    · simp [arcsinePotentialCorrection, hint]
    · have hgt : 2 * t < |(i : ℝ)| := lt_of_not_ge hint
      have hCi : ⌈2 * t⌉ ≤ |i| := by
        rw [Int.ceil_le]
        simpa only [Int.cast_abs] using hgt.le
      have hU : cumulativeDiscrepancy x N i ≤ 0 := by
        by_cases hi0 : 0 ≤ i
        · apply cumulativeDiscrepancy_arcsine_nonpos_right ht μ hrow hcol hN hNc
          · simp only [supportBox, mem_Icc] at hi
            omega
          · simpa [abs_of_nonneg hi0] using hCi
        · have hi0' : i < 0 := by omega
          apply cumulativeDiscrepancy_arcsine_nonpos_left ht μ
          · simp only [supportBox, mem_Icc] at hi
            omega
          · have hCi' : ⌈2 * t⌉ ≤ -i := by
              simpa [abs_of_neg hi0'] using hCi
            omega
      exact mul_nonpos_of_nonneg_of_nonpos hc hU
  unfold arcsineExteriorEnergy
  change 0 ≤ -2 * ∑ i ∈ supportBox N,
    arcsinePotentialCorrection t (i : ℝ) * cumulativeDiscrepancy x N i
  nlinarith

/-- **Exact first-variation decomposition for an actual Young diagram.** -/
theorem actual_firstVariation_eq_exterior_add_error
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    -2 * (∑ i ∈ cellBox μ.card,
      truncPotential t (2 * μ.card) (smoothedArcsine t) i *
        mayaPerturbation μ (smoothedArcsine t) i) =
      arcsineExteriorEnergy t N (mayaPerturbation μ (smoothedArcsine t)) +
        arcsineFirstVariationError t (2 * μ.card) N
          (mayaPerturbation μ (smoothedArcsine t)) := by
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let U := cumulativeDiscrepancy x N
  let V : ℤ → ℝ := fun i => truncPotential t (2 * μ.card) rho i
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hleft : U (-(N : ℤ)) = 0 := by
    have H := sum_range_mayaPerturbation_eq_cumulativeDiscrepancy hx 0
    simpa [U] using H.symm
  have hright : U (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) = 0 := by
    have hidx : -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by
      push_cast
      ring
    rw [hidx]
    apply cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum
    simp [supportBox]
  have H := sum_Ico_mul_step_eq V U x (-(N : ℤ)) (2 * N) hleft hright
    (fun j => cumulativeDiscrepancy_step x N j)
  have hcell : supportBox N = Finset.Ico (-(N : ℤ))
      (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) := by
    ext i
    simp only [supportBox, Finset.mem_Icc, Finset.mem_Ico]
    push_cast
    omega
  have hsmall : Finset.Ico (-(N : ℤ) + 1)
      (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)) ⊆ supportBox N := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [supportBox, Finset.mem_Icc]
    push_cast at hi
    omega
  have hsum' : (∑ i ∈ Finset.Ico (-(N : ℤ) + 1)
      (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)), (V i - V (i - 1)) * U i) =
      ∑ i ∈ supportBox N, (V i - V (i - 1)) * U i := by
    apply Finset.sum_subset hsmall
    intro i hiC hiS
    have hi : i = -(N : ℤ) := by
      simp only [supportBox, Finset.mem_Icc] at hiC
      simp only [Finset.mem_Ico, not_and_or, not_le] at hiS
      push_cast at hiC hiS
      omega
    subst i
    rw [hleft]
    ring
  have habel : (∑ i ∈ supportBox N, V i * x i) =
      -∑ i ∈ supportBox N, (V i - V (i - 1)) * U i := by
    conv_lhs => rw [hcell]
    rw [H, hsum']
  have hcardSum : (∑ i ∈ cellBox μ.card, V i * x i) =
      ∑ i ∈ supportBox N, V i * x i := by
    rw [cellBox_eq_supportBox]
    symm
    apply sum_supportBox_eq_of_le hNc
    intro i hi
    have hxi : x i = 0 := hx i hi
    rw [hxi, mul_zero]
  change -2 * (∑ i ∈ cellBox μ.card, V i * x i) = _
  rw [hcardSum, habel]
  unfold arcsineExteriorEnergy arcsineFirstVariationError
  change -2 * (-∑ i ∈ supportBox N, (V i - V (i - 1)) * U i) =
    -2 * ∑ i ∈ supportBox N, arcsinePotentialCorrection t (i : ℝ) * U i +
      2 * ∑ i ∈ supportBox N,
        ((V i - V (i - 1)) + arcsinePotentialCorrection t (i : ℝ)) * U i
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- **Uniform first-variation error estimate from any cumulative-height
majorant.** -/
theorem abs_arcsineFirstVariationError_le
    {t : ℝ} (ht : 1 ≤ t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ j, |cumulativeDiscrepancy
      (mayaPerturbation μ (smoothedArcsine t)) N j| ≤ B) :
    |arcsineFirstVariationError t (2 * μ.card) N
      (mayaPerturbation μ (smoothedArcsine t))| ≤ 2 * B * uniformFirstVariationBound := by
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let U := cumulativeDiscrepancy x N
  let e : ℤ → ℝ := fun i =>
    (truncPotential t (2 * μ.card) rho i - truncPotential t (2 * μ.card) rho (i - 1)) +
      arcsinePotentialCorrection t (i : ℝ)
  have ht0 : 0 < t := by linarith
  have hL : ∀ i ∈ supportBox N, |(i : ℝ)| + ((arcsineRoundedLaw t).radius : ℝ) ≤
      ((2 * μ.card : ℕ) : ℝ) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hiZ : |i| ≤ (N : ℤ) := abs_le.mpr ⟨hi'.1, hi'.2⟩
    have hiR : |(i : ℝ)| ≤ (N : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hiZ
    have hNR : ((arcsineRoundedLaw t).radius : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNcR : (N : ℝ) ≤ (μ.card : ℝ) := by exact_mod_cast hNc
    push_cast
    linarith
  have hFV : (∑ i ∈ supportBox N, |e i|) ≤ uniformFirstVariationBound := by
    exact sum_abs_truncPotential_sub_smoothedArcsine_add_correction_le_uniform
      ht (supportBox N) (fun _ => 2 * μ.card) hL
  change |2 * ∑ i ∈ supportBox N, e i * U i| ≤ _
  calc
    _ = 2 * |∑ i ∈ supportBox N, e i * U i| := by rw [abs_mul]; norm_num
    _ ≤ 2 * ∑ i ∈ supportBox N, |e i * U i| := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ i ∈ supportBox N, B * |e i| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        |e i| * |U i| ≤ |e i| * B :=
          mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)
        _ = B * |e i| := by ring
    _ = 2 * B * ∑ i ∈ supportBox N, |e i| := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      ring
    _ ≤ 2 * B * uniformFirstVariationBound :=
      mul_le_mul_of_nonneg_left hFV (by positivity)

end LargestTypicalDegrees
