/-
Same-sign diagonal cases of the BOO resolvent identity.
-/
import BesselDiagonalProjectionDerivative
import BesselFinitePerturbation

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

open PlancherelMaya

/-- The residual in the diagonal resolvent equation on a nonnegative site. -/
noncomputable def booDiagonalResidual (i : ℕ) (t : ℝ) : ℝ :=
  besselProjection (i : ℤ) (i : ℤ) t + ∑' r : ℕ, booNegativeResolventTerm t i i r

lemma booDiagonalResidual_zero (i : ℕ) : booDiagonalResidual i 0 = 0 := by
  simp [booDiagonalResidual, besselProjection_zero, booNegativeResolventTerm,
    booLSite_zero]

theorem hasDerivAt_booDiagonalResidual (i : ℕ) (t : ℝ) :
    HasDerivAt (booDiagonalResidual i)
      (2 * besselJ i (2 * t) * besselJ (i + 1) (2 * t) +
        ∑' r : ℕ, -2 * t ^ (i + r + 1) /
          (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
          (besselJ i (2 * t) * besselJ r (2 * t))) t := by
  exact (hasDerivAt_besselProjection_natDiag i t).add
    (hasDerivAt_tsum_booNegativeResolventTerm i t)

theorem hasDerivAt_booDiagonalResidual_zero_of_ne (i : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (booDiagonalResidual i) 0 t := by
  have h := hasDerivAt_booDiagonalResidual i t
  rw [tsum_deriv_booNegativeResolventTerm i ht] at h
  convert h using 1 <;> ring

theorem hasDerivAt_booDiagonalResidual_zero_zero (i : ℕ) :
    HasDerivAt (booDiagonalResidual i) 0 0 := by
  have h := hasDerivAt_booDiagonalResidual i 0
  have hsum : (∑' r : ℕ, -2 * (0 : ℝ) ^ (i + r + 1) /
      (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
      (besselJ i (2 * (0 : ℝ)) * besselJ r (2 * (0 : ℝ)))) = 0 := by
    have hterm (r : ℕ) : -2 * (0 : ℝ) ^ (i + r + 1) /
        (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
        (besselJ i (2 * (0 : ℝ)) * besselJ r (2 * (0 : ℝ))) = 0 := by
      have hp : 0 < i + r + 1 := by omega
      simp [zero_pow hp.ne']
    simp only [hterm, tsum_zero]
  rw [hsum] at h
  simpa [besselJ_zero] using h

/-- The diagonal residual is identically zero. -/
theorem booDiagonalResidual_eq_zero (i : ℕ) (t : ℝ) : booDiagonalResidual i t = 0 := by
  have hdiff : Differentiable ℝ (booDiagonalResidual i) := by
    intro y
    exact (hasDerivAt_booDiagonalResidual i y).differentiableAt
  have hzero : ∀ y : ℝ, deriv (booDiagonalResidual i) y = 0 := by
    intro y
    by_cases hy : y = 0
    · subst y
      exact (hasDerivAt_booDiagonalResidual_zero_zero i).deriv
    · exact (hasDerivAt_booDiagonalResidual_zero_of_ne i hy).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  rw [booDiagonalResidual_zero] at hconst
  exact hconst

/-- **Diagonal positive-quadrant BOO resolvent identity.** -/
theorem booCorrelation_add_mul_booL_sub_booL_ofNat_diag (i : ℕ) (t : ℝ) :
    booCorrelationSite t (i : ℤ) (i : ℤ) +
        (∑' k : ℤ, booCorrelationSite t (i : ℤ) k * booLSite t k (i : ℤ)) -
        booLSite t (i : ℤ) (i : ℤ) = 0 := by
  have hK : booCorrelationSite t (i : ℤ) (i : ℤ) = besselProjection (i : ℤ) (i : ℤ) t := by
    simp [booCorrelationSite]
  rw [booLSite_eq_zero_of_nonneg_ofNat (Int.natCast_nonneg i) i, sub_zero, hK]
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (i : ℤ) k * booLSite t k (i : ℤ)) ⊆
      Set.range Int.negSucc := by
    intro k hk
    have hkneg : k < 0 := by
      by_contra! hk0
      apply hk
      change booCorrelationSite t (i : ℤ) k * booLSite t k (i : ℤ) = 0
      rw [booLSite_eq_zero_of_nonneg_ofNat hk0 i]
      simp
    obtain ⟨r, rfl⟩ := Int.eq_negSucc_of_lt_zero hkneg
    exact ⟨r, rfl⟩
  have hinj : Function.Injective Int.negSucc := by
    intro a b hab
    exact Int.negSucc.inj hab
  have hreindex := Function.Injective.tsum_eq hinj hsupport
  rw [← hreindex]
  have hterm (r : ℕ) :
      booCorrelationSite t (i : ℤ) (Int.negSucc r) * booLSite t (Int.negSucc r) (i : ℤ) =
        booNegativeResolventTerm t i i r := by
    rw [booCorrelationSite_ofNat_negSucc, booNegativeResolventTerm]
  simp_rw [hterm]
  exact booDiagonalResidual_eq_zero i t

lemma booCorrelationSite_negSucc_diag (a : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (Int.negSucc a) =
      booCorrelationSite t (a : ℤ) (a : ℤ) := by
  have hcomp := one_sub_besselProjectionX_negSucc a (2 * t)
  have hpos : booCorrelationSite t (a : ℤ) (a : ℤ) = besselProjection (a : ℤ) (a : ℤ) t := by
    simp [booCorrelationSite]
  rw [hpos, ← besselProjectionX_eq, ← hcomp]
  simp [booCorrelationSite, besselProjectionX_eq]

/-- **Diagonal negative-quadrant BOO resolvent identity**, obtained by
reflecting the proved positive diagonal identity. -/
theorem booCorrelation_add_mul_booL_sub_booL_negSucc_diag (a : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (Int.negSucc a) +
        (∑' k : ℤ, booCorrelationSite t (Int.negSucc a) k * booLSite t k (Int.negSucc a)) -
        booLSite t (Int.negSucc a) (Int.negSucc a) = 0 := by
  rw [booLSite_negSucc_negSucc, sub_zero, booCorrelationSite_negSucc_diag]
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (Int.negSucc a) k * booLSite t k (Int.negSucc a)) ⊆
      Set.range Int.ofNat := by
    intro k hk
    cases k with
    | ofNat k => exact ⟨k, rfl⟩
    | negSucc k =>
      exfalso
      apply hk
      change booCorrelationSite t (Int.negSucc a) (Int.negSucc k) *
        booLSite t (Int.negSucc k) (Int.negSucc a) = 0
      rw [booLSite_negSucc_negSucc]
      simp
  have hreindex := Function.Injective.tsum_eq Int.ofNat_injective hsupport
  rw [← hreindex]
  have hpos : booCorrelationSite t (a : ℤ) (a : ℤ) = besselProjection (a : ℤ) (a : ℤ) t := by
    simp [booCorrelationSite]
  rw [hpos]
  have hres := booDiagonalResidual_eq_zero a t
  convert hres using 1
  congr 1
  apply tsum_congr
  intro k
  exact (booNegativeResolventTerm_reflection a a k t).symm

end LargestTypicalDegrees
