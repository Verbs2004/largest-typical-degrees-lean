import ArcsineLinearPairing

/-!
# Exact algebra for the arcsine window-energy expansion

This module proves the finite-support reindexing which identifies the linear
part of the integer discrepancy identity with the actual arcsine coefficient.
It also records finite-support facts needed to split the corresponding
infinite sums without silent convergence hypotheses.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- A finite-support sequence has finitely supported length-`h` interval
sums. -/
theorem hasFiniteSupport_intervalSum (I : Finset ℤ) (x : ℤ → ℝ)
    (hx : ∀ i ∉ I, x i = 0) (h : ℕ) :
    Function.HasFiniteSupport (fun a => intervalSum x a h) := by
  classical
  let S : Finset ℤ := (I.product (Finset.range h)).image
    (fun q : ℤ × ℕ => q.1 - (q.2 : ℤ))
  apply Set.Finite.subset S.finite_toSet
  intro a ha
  by_cases hmem : a ∈ S
  · exact hmem
  · exfalso
    apply ha
    unfold intervalSum
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hxi
    have hiI : i ∈ I := by
      by_contra hiI
      exact hxi (hx i hiI)
    let r : ℕ := (i - a).toNat
    have hr : r < h := by
      dsimp [r]
      simp only [Finset.mem_Ico] at hi
      omega
    have hai : a = i - (r : ℤ) := by
      dsimp [r]
      rw [Int.toNat_of_nonneg (by simp only [Finset.mem_Ico] at hi; omega)]
      ring
    exact hmem (Finset.mem_image.mpr ⟨(i, r), Finset.mem_product.mpr ⟨hiI,
      Finset.mem_range.mpr hr⟩, hai.symm⟩)

/-- Reverse a length-`h` window into the backward window used by `b_i`. -/
theorem sum_range_roundingS_reverse_eq_windowSumInt (m : ℤ → ℝ) (h : ℕ) (i : ℤ) :
    (∑ r ∈ Finset.range h, roundingS (m (i - (r : ℤ)))) =
      windowSumInt h (fun a => roundingS (m a)) (i - (h : ℤ) + 1) := by
  let start : ℤ := i - (h : ℤ) + 1
  calc
    (∑ r ∈ Finset.range h, roundingS (m (i - (r : ℤ)))) =
        ∑ r ∈ Finset.range h, roundingS (m (start + ((h - 1 - r : ℕ) : ℤ))) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r < h := Finset.mem_range.mp hr
      apply congrArg (fun z : ℤ => roundingS (m z))
      dsimp [start]
      push_cast
      omega
    _ = ∑ r ∈ Finset.range h, roundingS (m (start + (r : ℤ))) :=
      Finset.sum_range_reflect (fun r : ℕ => roundingS (m (start + (r : ℤ)))) h
    _ = windowSumInt h (fun a => roundingS (m a)) (i - (h : ℤ) + 1) := rfl

/-- **Window-to-coefficient reindexing.**  Only finite support of `x` is
required; all interchange steps are justified by that finite support. -/
theorem tsum_roundingS_arcsineWindowMean_mul_intervalSum_eq
    (t : ℝ) (h : ℕ) (I : Finset ℤ) (x : ℤ → ℝ) (hx : ∀ i ∉ I, x i = 0) :
    (∑' a : ℤ, roundingS (arcsineWindowMean t h a) * intervalSum x a h) =
      ∑ i ∈ I, windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
        (i - (h : ℤ) + 1) * x i := by
  classical
  have hxfin : Function.HasFiniteSupport x := by
    apply Set.Finite.subset I.finite_toSet
    intro i hi
    by_cases hmem : i ∈ I
    · exact hmem
    · exfalso
      exact hi (hx i hmem)
  have hinterval (a : ℤ) : intervalSum x a h =
      ∑ r ∈ Finset.range h, x (a + (r : ℤ)) := by
    unfold intervalSum
    exact sum_Ico_int_eq_sum_range a h x
  have hsum (r : ℕ) : Summable (fun a : ℤ =>
      roundingS (arcsineWindowMean t h a) * x (a + (r : ℤ))) := by
    apply summable_of_hasFiniteSupport
    exact Function.HasFiniteSupport.mul_right
      (fun a => roundingS (arcsineWindowMean t h a))
      (hasFiniteSupport_comp_addRight hxfin (r : ℤ))
  calc
    (∑' a : ℤ, roundingS (arcsineWindowMean t h a) * intervalSum x a h) =
        ∑' a : ℤ, ∑ r ∈ Finset.range h,
          roundingS (arcsineWindowMean t h a) * x (a + (r : ℤ)) := by
      apply tsum_congr
      intro a
      rw [hinterval, Finset.mul_sum]
    _ = ∑ r ∈ Finset.range h, ∑' a : ℤ,
          roundingS (arcsineWindowMean t h a) * x (a + (r : ℤ)) :=
      Summable.tsum_finsetSum (fun r _ => hsum r)
    _ = ∑ r ∈ Finset.range h, ∑' a : ℤ,
          roundingS (arcsineWindowMean t h (a - (r : ℤ))) * x a := by
      apply Finset.sum_congr rfl
      intro r _
      have H := (intShiftEquiv (r : ℤ)).tsum_eq
        (fun a : ℤ => roundingS (arcsineWindowMean t h (a - (r : ℤ))) * x a)
      simpa only [intShiftEquiv_apply, add_sub_cancel_right] using H
    _ = ∑ r ∈ Finset.range h, ∑ i ∈ I,
          roundingS (arcsineWindowMean t h (i - (r : ℤ))) * x i := by
      apply Finset.sum_congr rfl
      intro r _
      exact tsum_eq_sum (s := I) (fun i hi => by rw [hx i hi, mul_zero])
    _ = ∑ i ∈ I, ∑ r ∈ Finset.range h,
          roundingS (arcsineWindowMean t h (i - (r : ℤ))) * x i :=
      Finset.sum_comm
    _ = ∑ i ∈ I, windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
        (i - (h : ℤ) + 1) * x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, sum_range_roundingS_reverse_eq_windowSumInt]

/-- Weighted form of the window-to-coefficient identity for all lags in the
paper's interval `[2,J]`. -/
theorem weighted_tsum_roundingS_arcsineWindowMean_mul_intervalSum_eq
    (t : ℝ) (J : ℕ) (I : Finset ℤ) (x : ℤ → ℝ) (hx : ∀ i ∉ I, x i = 0) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, roundingS (arcsineWindowMean t h a) * intervalSum x a h)) =
      ∑ i ∈ I, arcsineLinearCoefficient t J i * x i := by
  simp_rw [tsum_roundingS_arcsineWindowMean_mul_intervalSum_eq t _ I x hx]
  unfold arcsineLinearCoefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- The actual window quadratic is finitely supported. -/
theorem hasFiniteSupport_roundingQ_arcsineWindowMean {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Function.HasFiniteSupport (fun a => roundingQ (arcsineWindowMean t h a)) := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + h + 2
  have hC0 : 0 ≤ C := Int.ceil_nonneg (show 0 ≤ 2 * t by positivity)
  have hCn0 : C ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hn : 2 * t ≤ (n : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hCn0)
  have hCn : ⌈2 * t⌉ + (h : ℤ) + 1 ≤ (n : ℤ) := by
    dsimp [C] at hCn0 ⊢
    omega
  apply Set.Finite.subset (Finset.Ico (-(n : ℤ)) (n : ℤ)).finite_toSet
  intro a ha
  by_cases hmem : a ∈ Finset.Ico (-(n : ℤ)) (n : ℤ)
  · exact hmem
  · exfalso
    apply ha
    have hz := arcsineWindowMean_roundingQ_error_eq_zero_of_notMem_box
      ht h n hn hCn hmem
    have hs := scaledArcsineSample_eq_zero_of_notMem_box ht h n hn hmem
    rw [hs, sub_zero, abs_eq_zero] at hz
    exact hz

end LargestTypicalDegrees
