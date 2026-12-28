import ArcsineEnergyAlgebra

/-!
# Exact truncated near-maximizer energy algebra

The main theorem here is a deterministic lower bound for the actual truncated
arcsine window energy.  It contains the nonnegative integer residual and uses
the proved reference and linear-discrepancy estimates.  It is not presented as
the paper's full maximal-degree theorem: support, zero charge, and a
cumulative-energy bound remain explicit hypotheses.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Split the integer discrepancy identity in infinite sums, with finite
support of the discrepancy and reference quadratic as the only input. -/
theorem tsum_integer_discrepancy_decomposition
    (m X : ℤ → ℝ) (N : ℤ → ℤ)
    (hXN : ∀ a, ((N a : ℝ) - m a) = X a)
    (hX : Function.HasFiniteSupport X)
    (hq : Function.HasFiniteSupport (fun a => roundingQ (m a))) :
    (∑' a : ℤ, ((N a : ℝ) - m a) ^ 2) =
      (∑' a : ℤ, roundingQ (m a)) +
      (∑' a : ℤ, roundingS (m a) * X a) +
      ∑' a : ℤ, roundingResidual (N a) (m a) := by
  let R : ℤ → ℝ := fun a => roundingResidual (N a) (m a)
  have hsX : Function.HasFiniteSupport (fun a => roundingS (m a) * X a) := by
    apply Set.Finite.subset hX
    intro a ha
    by_contra hmem
    apply ha
    change roundingS (m a) * X a = 0
    have hXa : X a = 0 := by
      by_contra hne
      exact hmem hne
    rw [hXa, mul_zero]
  have hR : Function.HasFiniteSupport R := by
    apply Set.Finite.subset (hX.union hq)
    intro a ha
    by_cases hmem : a ∈ Function.support X ∪ Function.support (fun a => roundingQ (m a))
    · exact hmem
    · exfalso
      apply ha
      have hXa : X a = 0 := by
        by_contra hne
        exact hmem (Or.inl hne)
      have hqa : roundingQ (m a) = 0 := by
        by_contra hne
        exact hmem (Or.inr hne)
      have hid := integer_discrepancy (N a) (m a)
      rw [hXN a, hXa, hqa] at hid
      change R a = 0
      change roundingResidual (N a) (m a) = 0
      linarith
  have hXs : Summable X := summable_of_hasFiniteSupport hX
  have hqs : Summable (fun a => roundingQ (m a)) := summable_of_hasFiniteSupport hq
  have hsXs : Summable (fun a => roundingS (m a) * X a) :=
    summable_of_hasFiniteSupport hsX
  have hRs : Summable R := summable_of_hasFiniteSupport hR
  calc
    (∑' a : ℤ, ((N a : ℝ) - m a) ^ 2) =
        ∑' a : ℤ, (roundingQ (m a) + (roundingS (m a) * X a + R a)) := by
      apply tsum_congr
      intro a
      have hid := integer_discrepancy (N a) (m a)
      rw [hXN a] at hid
      dsimp [R]
      rw [hXN a, hid]
      ring
    _ = (∑' a : ℤ, roundingQ (m a)) +
        ∑' a : ℤ, (roundingS (m a) * X a + R a) :=
      hqs.tsum_add (hsXs.add hRs)
    _ = _ := by
      rw [hsXs.tsum_add hRs]
      dsimp [R]
      ring

/-- Exact weighted decomposition of the truncated integer window energy. -/
theorem weighted_intervalSum_sq_eq_reference_add_linear_add_residual
    {t : ℝ} (ht : 0 < t) (J : ℕ) (I : Finset ℤ) (x : ℤ → ℝ)
    (hx : ∀ i ∉ I, x i = 0) (N : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((N h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((N h a : ℝ) - arcsineWindowMean t h a) ^ 2)) =
      (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) +
      (∑ i ∈ I, arcsineLinearCoefficient t J i * x i) +
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a)) := by
  have hdecomp (h : ℕ) :
      (∑' a : ℤ, ((N h a : ℝ) - arcsineWindowMean t h a) ^ 2) =
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) +
        (∑' a : ℤ, roundingS (arcsineWindowMean t h a) * intervalSum x a h) +
        ∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a) :=
    tsum_integer_discrepancy_decomposition (arcsineWindowMean t h)
      (intervalSum x · h) (N h) (hXN h)
      (hasFiniteSupport_intervalSum I x hx h)
      (hasFiniteSupport_roundingQ_arcsineWindowMean ht h)
  calc
    _ = ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        ((∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) +
          (∑' a : ℤ, roundingS (arcsineWindowMean t h a) * intervalSum x a h) +
          ∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a)) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [hdecomp h]
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [weighted_tsum_roundingS_arcsineWindowMean_mul_intervalSum_eq t J I x hx]

/-- The integer residual weighted sum is nonnegative. -/
theorem weighted_roundingResidual_nonneg (t : ℝ) (J : ℕ) (N : ℕ → ℤ → ℤ) :
    0 ≤ ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
      (∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a)) := by
  apply Finset.sum_nonneg
  intro h _
  exact mul_nonneg (hookCoeff_nonneg_all h)
    (tsum_nonneg fun a => roundingResidual_nonneg _ _)

/-- Terms at lags zero and one disappear from hook-weighted sums, so the
`[2,J]` and `range (J+1)` truncations agree. -/
theorem sum_Icc_two_hookCoeff_eq_sum_range (J : ℕ) (F : ℕ → ℝ) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h * F h) =
      ∑ h ∈ Finset.range (J + 1), hookCoeff h * F h := by
  apply Finset.sum_subset
  · intro h hh
    simp only [Finset.mem_Icc] at hh
    exact Finset.mem_range.mpr (by omega)
  · intro h hr hh
    simp only [Finset.mem_range] at hr
    simp only [Finset.mem_Icc, not_and_or, not_le] at hh
    have h01 : h = 0 ∨ h = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [hookCoeff]

/-- **Truncated lower bound for the actual arcsine interval energy.**  The
residual is retained.  Support, zero charge, and the cumulative `H^(1/2)`
bound `E` are explicit; no global maximal-degree hypothesis is hidden. -/
theorem arcsine_truncated_intervalEnergy_lower_bound
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) (hJN : J ≤ N)
    (x : ℤ → ℝ) (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (K : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((K h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    {E : ℝ} (hE : hHalfEnergy (cumulativeDiscrepancy x N) ≤ E) :
    t * sturmianWeightedProfileEnergy +
        (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          (∑' a : ℤ, roundingResidual (K h a) (arcsineWindowMean t h a))) -
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) -
      ((2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E) ≤
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((K h a : ℝ) - arcsineWindowMean t h a) ^ 2) := by
  let u : ℤ → ℝ := cumulativeDiscrepancy x N
  have hu : ∀ j ∉ supportBox N, u j = 0 :=
    fun j hj => cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum hj
  have hE0 : 0 ≤ E := (hHalfEnergy_nonneg u).trans hE
  have hlinear : |∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i| ≤
      (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E := by
    have H := abs_arcsineLinearCoefficient_mul_shift_le_of_energy ht hJ hN hJN
      (supportBox N) u hu hE0 hE
    simpa only [u, supportBox, cumulativeDiscrepancy_step] using H
  have href := abs_weighted_arcsineWindowMean_sub_fullProfile_le ht hJ
  have hexact := weighted_intervalSum_sq_eq_reference_add_linear_add_residual
    ht J (supportBox N) x hx K hXN
  have hres := weighted_roundingResidual_nonneg t J K
  have href' : t * sturmianWeightedProfileEnergy -
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) ≤
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a)) := by
    rw [sum_Icc_two_hookCoeff_eq_sum_range]
    have hle : |(∑ h ∈ Finset.range (J + 1), hookCoeff h *
        (∑' a : ℤ, roundingQ (arcsineWindowMean t h a))) -
      t * sturmianWeightedProfileEnergy| ≤
        4 * ((J : ℝ) + 1) + t / (J : ℝ) := href
    have hneg := neg_le_of_abs_le hle
    linarith
  rw [hexact]
  have hlin : -((2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E) ≤
      ∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i := by
    have := neg_abs_le (∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i)
    linarith
  linarith

end LargestTypicalDegrees
