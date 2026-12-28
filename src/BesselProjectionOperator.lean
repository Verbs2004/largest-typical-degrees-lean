/-
Bessel projection and phase operators, with their entry formulas.
-/
import BesselLpConvolution
import BesselAddition
import BesselProjectionIdempotence

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The natural numbers parametrize the strictly negative integers. -/
def negIntEquiv : ℕ ≃ {a : ℤ // a < 0} where
  toFun k := ⟨Int.negSucc k, Int.negSucc_lt_zero k⟩
  invFun a := (-a.1 - 1).toNat
  left_inv k := by
    change (-Int.negSucc k - 1).toNat = k
    have hnon : 0 ≤ -Int.negSucc k - 1 := by
      simp only [Int.negSucc_eq, Int.cast_add, Int.cast_one, neg_add_rev]
      omega
    have h' : ((-Int.negSucc k - 1).toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg hnon]
      omega
    exact_mod_cast h'
  right_inv a := by
    apply Subtype.ext
    change Int.negSucc ((-a.1 - 1).toNat) = a.1
    have ha : a.1 < 0 := a.2
    have hnon : 0 ≤ -a.1 - 1 := by omega
    rw [Int.negSucc_eq, Int.toNat_of_nonneg hnon]
    omega

/-- The negative-index Bessel sum is the projection-kernel entry. -/
theorem tsum_negative_besselProjection (t : ℝ) (i j : ℤ) :
    (∑' a : ℤ, if a < 0 then (besselJZ (i - a) (2 * t) : ℂ) *
      (besselJZ (a - j) (-2 * t) : ℂ) else 0) = (besselProjection i j t : ℂ) := by
  simp only [neg_mul]
  rw [show (∑' a : ℤ, if a < 0 then (besselJZ (i - a) (2 * t) : ℂ) *
      (besselJZ (a - j) (-(2 * t)) : ℂ) else 0) =
      ∑' a : {a : ℤ // a < 0}, (besselJZ (i - a) (2 * t) : ℂ) *
        (besselJZ (a - j) (-(2 * t)) : ℂ) by
    symm
    exact (_root_.tsum_subtype {a : ℤ | a < 0}
      (fun a : ℤ => (besselJZ (i - a) (2 * t) : ℂ) *
        (besselJZ (a - j) (-(2 * t)) : ℂ))).trans (by
      apply tsum_congr
      intro a
      by_cases ha : a < 0 <;> simp [Set.indicator, ha])]
  rw [← negIntEquiv.tsum_eq]
  rw [← besselProjectionX_eq]
  unfold besselProjectionX besselTail
  rw [Complex.ofReal_tsum]
  simp only [negIntEquiv]
  change (∑' k : ℕ, (besselJZ (i - Int.negSucc k) (2 * t) : ℂ) *
    (besselJZ (Int.negSucc k - j) (-(2 * t)) : ℂ)) = _
  apply tsum_congr
  intro k
  have hfirst : i - Int.negSucc k = i + ((k + 1 : ℕ) : ℤ) := by
    simp only [Int.negSucc_eq]
    omega
  have hsecond : Int.negSucc k - j = -(j + ((k + 1 : ℕ) : ℤ)) := by
    simp only [Int.negSucc_eq]
    omega
  rw [hfirst, hsecond]
  have hp : besselJZ (-(j + ((k + 1 : ℕ) : ℤ))) (-(2 * t)) =
      besselJZ (j + ((k + 1 : ℕ) : ℤ)) (2 * t) := by
    convert besselJZ_neg_arg (-(j + ((k + 1 : ℕ) : ℤ))) (2 * t) using 1 <;> ring
  rw [hp, Complex.ofReal_mul]
  all_goals try simp [Set.indicator_apply]
  all_goals simpa only [Set.indicator_apply, Set.mem_ofPred_eq]
  all_goals rfl

/-- The projection operator `U_t P_- U_-t`. -/
noncomputable def besselProjectionOperator (t : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  besselShiftOperator (2 * t) * lpNeg * besselShiftOperator (-2 * t)

/-- Entry formula for the projection operator. -/
theorem besselProjectionOperator_apply (t : ℝ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    besselProjectionOperator t f i =
      ∑' j : ℤ, (besselProjection i j t : ℂ) * f j := by
  let A : ℤ → ℤ → ℂ := fun a b => if a < 0 then
    (besselJZ (i - a) (2 * t) : ℂ) * (besselJZ (a - b) (-2 * t) : ℂ) * f b else 0
  have hA : Summable (Function.uncurry A) := by
    apply Summable.of_norm_bounded (summable_bessel_convolution (2 * t) (-2 * t) f i)
    intro p
    change ‖A p.1 p.2‖ ≤ _
    by_cases ha : p.1 < 0 <;> simp [A, ha] <;> positivity
  have hfirst : besselProjectionOperator t f i = ∑' a : ℤ, ∑' b : ℤ, A a b := by
    unfold besselProjectionOperator
    simp only [ContinuousLinearMap.mul_apply, besselShiftOperator_apply]
    rw [← (Equiv.subLeft i).tsum_eq (fun k : ℤ => (besselJZ k (2 * t) : ℂ) *
      lpNeg ((besselShiftOperator (-2 * t)) f) (i - k))]
    simp only [lpNeg_apply, besselShiftOperator_apply, Equiv.subLeft_apply]
    apply tsum_congr
    intro a
    rw [show i - (i - a) = a by ring]
    rw [← (Equiv.subLeft a).tsum_eq (fun k : ℤ => (besselJZ k (-2 * t) : ℂ) * f (a - k))]
    by_cases ha : a < 0
    · simp only [A, ha, if_pos]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro x
      simp [Equiv.subLeft_apply, sub_eq_add_neg] <;> ring
    · simp [A, ha]
  have hcomm : (∑' a : ℤ, ∑' b : ℤ, A a b) = ∑' b : ℤ, ∑' a : ℤ, A a b := by
    exact hA.tsum_comm.symm
  rw [hfirst, hcomm]
  apply tsum_congr
  intro j
  have hinner : (∑' a : ℤ, A a j) = (besselProjection i j t : ℂ) * f j := by
    calc
      (∑' a : ℤ, A a j) = (∑' a : ℤ, if a < 0 then
          (besselJZ (i - a) (2 * t) : ℂ) * (besselJZ (a - j) (-2 * t) : ℂ) else 0) * f j := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro a
        by_cases ha : a < 0 <;> simp [A, ha]
      _ = _ := by rw [tsum_negative_besselProjection]
  exact hinner

/-- The phase-conjugated operator `U_-t M_u U_t`. -/
noncomputable def besselPhaseOperator (t u : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  besselShiftOperator (-2 * t) * lpPhase u * besselShiftOperator (2 * t)

/-- Entry formula for the phase-conjugated operator. -/
theorem besselPhaseOperator_apply (t u : ℝ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    besselPhaseOperator t u f i = ∑' j : ℤ, besselConjugateKernel t u i j * f j := by
  let A : ℤ → ℤ → ℂ := fun a b =>
    (besselJZ (i - a) (-2 * t) : ℂ) * Complex.exp ((a : ℂ) * (u : ℂ) * Complex.I) *
      (besselJZ (a - b) (2 * t) : ℂ) * f b
  have hA : Summable (Function.uncurry A) := by
    apply Summable.of_norm_bounded (summable_bessel_convolution (-2 * t) (2 * t) f i)
    intro p
    change ‖A p.1 p.2‖ ≤ _
    simp [A, norm_exp_int_mul_ofReal_mul_I]
  have hfirst : besselPhaseOperator t u f i = ∑' a : ℤ, ∑' b : ℤ, A a b := by
    unfold besselPhaseOperator
    simp only [ContinuousLinearMap.mul_apply, besselShiftOperator_apply, lpPhase_apply]
    rw [← (Equiv.subLeft i).tsum_eq (fun a : ℤ => ∑' b : ℤ, A a b)]
    apply tsum_congr
    intro k
    simp only [Equiv.subLeft_apply]
    rw [← (Equiv.subLeft (i - k)).tsum_eq
      (fun b : ℤ => (besselJZ b (2 * t) : ℂ) * f (i - k - b))]
    dsimp [A]
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro b
    simp only [Equiv.subLeft_apply]
    ring
  have hcomm : (∑' a : ℤ, ∑' b : ℤ, A a b) = ∑' b : ℤ, ∑' a : ℤ, A a b := by
    exact hA.tsum_comm.symm
  rw [hfirst, hcomm]
  apply tsum_congr
  intro j
  calc
    (∑' a : ℤ, A a j) = (∑' a : ℤ,
        (besselJZ (i - a) (-2 * t) : ℂ) * Complex.exp ((a : ℂ) * (u : ℂ) * Complex.I) *
          (besselJZ (a - j) (2 * t) : ℂ)) * f j := by
      rw [← tsum_mul_right]
    _ = _ := by rfl

/-- The projection kernel as an `ℓ²` row. -/
lemma memLp_besselProjection (i : ℤ) (t : ℝ) :
    Memℓp (fun j : ℤ => besselProjection i j t) 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pow_two, norm_mul] using
    (summable_besselProjection_sq i t).norm

/-- A projection row as an element of `ℓ²(ℤ,ℝ)`. -/
noncomputable def besselProjectionLp (i : ℤ) (t : ℝ) : ℓ²(ℤ, ℝ) :=
  ⟨fun j => besselProjection i j t, memLp_besselProjection i t⟩

end LargestTypicalDegrees
