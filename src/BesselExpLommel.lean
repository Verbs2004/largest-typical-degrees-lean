/-
Unweighted exponential-Bessel series and their absolute-summability infrastructure.
-/
import BesselShiftedLommel

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The exponential weight without an additional denominator. -/
noncomputable def expWeight (z : ℝ) (k : ℕ) : ℝ := z ^ k / (Nat.factorial k : ℝ)

lemma summable_expWeight (z : ℝ) : Summable (expWeight z) := by
  exact Real.summable_pow_div_factorial z

/-- An unweighted exponential-Bessel array. -/
noncomputable def expLommelTerm (shift : ℕ) (z : ℝ) (k m : ℕ) : ℝ :=
  expWeight z k * besselTerm (k + shift) (2 * z) m

lemma summable_expLommelArray (z : ℝ) (shift : ℕ) :
    Summable (fun p : ℕ × ℕ => expLommelTerm shift z p.1 p.2) := by
  let C : ℕ → ℝ := fun m => (|z| ^ m / (Nat.factorial m : ℝ)) *
    (|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ))
  let D : ℕ → ℝ := fun a => (|z| ^ 2) ^ a / (Nat.factorial a : ℝ)
  have hC₁ : Summable (fun m : ℕ => |z| ^ m / (Nat.factorial m : ℝ)) := by
    simpa using Real.summable_pow_div_factorial |z|
  have hC₂ : Summable (fun m : ℕ => |z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)) :=
    (summable_nat_add_iff shift).2 (Real.summable_pow_div_factorial |z|)
  have hC₁nonneg : ∀ m : ℕ, 0 ≤ |z| ^ m / (Nat.factorial m : ℝ) := by
    intro m
    positivity
  have hC₂nonneg : ∀ m : ℕ, 0 ≤ |z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ) := by
    intro m
    positivity
  have hC₁norm : Summable (fun m : ℕ => ‖|z| ^ m / (Nat.factorial m : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hC₁nonneg _)] using hC₁
  have hC₂norm : Summable (fun m : ℕ =>
      ‖|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hC₂nonneg _)] using hC₂
  have hprod : Summable (fun p : ℕ × ℕ =>
      (|z| ^ p.1 / (Nat.factorial p.1 : ℝ)) *
        (|z| ^ (p.2 + shift) / (Nat.factorial (p.2 + shift) : ℝ))) :=
    summable_mul_of_summable_norm hC₁norm hC₂norm
  have hdiag : Function.Injective (fun m : ℕ => (m, m)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hC : Summable C := by
    simpa only [C, Function.comp_def] using hprod.comp_injective hdiag
  have hD : Summable D := Real.summable_pow_div_factorial (|z| ^ 2)
  have hCnorm : Summable (fun m => ‖C m‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ C _ by positivity)] using hC
  have hDnonneg : ∀ a, 0 ≤ D a := by
    intro a
    dsimp [D]
    positivity
  have hDnorm : Summable (fun a => ‖D a‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hDnonneg _)] using hD
  apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => C p.1 * D p.2)
    (summable_mul_of_summable_norm hCnorm hDnorm)
  rintro ⟨m, a⟩
  have hb := norm_besselTerm_le (m + shift) (2 * z) a
  have hnorm : ‖2 * z‖ / 2 = |z| := by
    rw [norm_mul]
    norm_num
  rw [hnorm] at hb
  calc
    ‖expLommelTerm shift z m a‖ = ‖expWeight z m‖ * ‖besselTerm (m + shift) (2 * z) a‖ :=
      norm_mul _ _
    _ ≤ (|z| ^ m / (Nat.factorial m : ℝ)) *
        ((|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)) *
          ((|z| ^ 2) ^ a / (Nat.factorial a : ℝ))) := by
      apply mul_le_mul _ hb (norm_nonneg _) (by positivity)
      simp [expWeight, norm_div, norm_pow]
    _ = C m * D a := by
      dsimp [C, D]
      ring

/-- Triangular-fiber target of the unweighted series. -/
noncomputable def expLommelTarget (shift : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then z ^ shift / (Nat.factorial shift : ℝ) else 0

lemma alternating_choose_real (q : ℕ) (hq : q ≠ 0) :
    (∑ i ∈ range (q + 1), (-1 : ℝ) ^ i * (Nat.choose q i : ℝ)) = 0 := by
  have h := Int.alternating_sum_range_choose_of_ne hq
  norm_num [Int.negSucc_eq] at h
  exact_mod_cast h

/-- Unweighted triangular fibers collapse to the zero diagonal. -/
theorem expLommel_fiber (shift : ℕ) (z : ℝ) (q : ℕ) :
    (∑ i : Fin (q + 1), expLommelTerm shift z i (q - i)) = expLommelTarget shift z q := by
  by_cases hq : q = 0
  · subst q
    simp [expLommelTarget, expLommelTerm, expWeight, besselTerm]
  rw [expLommelTarget, if_neg hq]
  rw [Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (q + 1),
      if h : i < q + 1 then expLommelTerm shift z i (q - i) else 0) =
      ∑ i ∈ Finset.range (q + 1), expLommelTerm shift z i (q - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum]
  calc
    (∑ i ∈ Finset.range (q + 1), expLommelTerm shift z i (q - i)) =
        (-1 : ℝ) ^ q * z ^ (2 * q + shift) /
          ((Nat.factorial q : ℝ) * (Nat.factorial (q + shift) : ℝ)) *
          ∑ i ∈ range (q + 1), (-1 : ℝ) ^ i * (Nat.choose q i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [expLommelTerm, expWeight, besselTerm]
      have hik : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsign : (-1 : ℝ) ^ (q - i) = (-1 : ℝ) ^ q * (-1 : ℝ) ^ i := by
        have hqi : q = (q - i) + i := by omega
        conv_rhs => rw [hqi, pow_add]
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hsign]
      have horder : q - i + (i + shift) = q + shift := by omega
      rw [horder]
      have hpow : 2 * (q - i) + (i + shift) = 2 * q + shift - i := by omega
      rw [hpow]
      rw [Nat.choose_eq_factorial_div_factorial hik]
      have hc := Nat.cast_div (K := ℝ) (Nat.factorial_mul_factorial_dvd_factorial hik)
      push_cast
      rw [hc, ← pow_add]
      field_simp
      have hzz : z ^ i * z ^ (2 * q + shift - i) = z ^ (2 * q + shift) := by
        rw [← pow_add]
        congr 1
        omega
      ring_nf at hzz ⊢
      rw [hzz]
      push_cast
      ring
      all_goals positivity
    _ = 0 := by rw [alternating_choose_real q hq, mul_zero]

/-- **Unweighted exponential-Bessel evaluation.** -/
theorem tsum_expWeight_besselJ (shift : ℕ) (z : ℝ) :
    (∑' k : ℕ, expWeight z k * besselJ (k + shift) (2 * z)) =
      z ^ shift / (Nat.factorial shift : ℝ) := by
  let F : ℕ × ℕ → ℝ := fun p => expLommelTerm shift z p.1 p.2
  let S := ∑' p : ℕ × ℕ, F p
  have hF : HasSum F S := (summable_expLommelArray z shift).hasSum
  have hL : HasSum (fun k : ℕ => expWeight z k * besselJ (k + shift) (2 * z)) S :=
    hF.prod_fiberwise (fun k => (summable_besselTerm (k + shift) (2 * z)).hasSum.mul_left
      (expWeight z k))
  let G := F ∘ lommelTriangleEquiv.symm
  have hG : HasSum G S :=
    lommelTriangleEquiv.hasSum_iff.mp (by simpa only [G, Function.comp_def,
      Equiv.symm_apply_apply] using hF)
  have hT := hG.sigma (fun q => hasSum_fintype _)
  have hTarget : HasSum (expLommelTarget shift z) S := by
    convert hT using 1
    funext q
    simp only [G, Function.comp_apply, lommelTriangleEquiv]
    exact (expLommel_fiber shift z q).symm
  have hEval : (∑' q : ℕ, expLommelTarget shift z q) =
      z ^ shift / (Nat.factorial shift : ℝ) := by
    unfold expLommelTarget
    rw [tsum_eq_single 0]
    · simp
    · intro q hq
      simp [hq]
  exact hL.tsum_eq.trans (hTarget.tsum_eq.symm.trans hEval)

end LargestTypicalDegrees
