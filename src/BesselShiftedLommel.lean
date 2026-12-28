/-
A shifted elementary Lommel evaluation used by mixed-sign BOO entries.
-/
import BesselLommel

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The shifted double-series term. -/
noncomputable def shiftedLommelTerm (a : ℕ) (z : ℝ) (s m : ℕ) : ℝ :=
  z * (lommelWeight 1 z s * besselTerm (a + s + 1) (2 * z) m)

/-- The triangular-fiber target, namely the Bessel series from its second term. -/
noncomputable def shiftedLommelTarget (a : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  -besselTerm a (2 * z) (k + 1)

/-- Alternating binomial row without its last term. -/
lemma alternating_choose_succ_sum (k : ℕ) :
    (∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (k + 1) (i + 1) : ℝ)) = 1 := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := k) (m := k + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.choose_eq_zero_of_lt
    (Nat.lt_succ_self k), Nat.cast_zero, mul_zero] at h
  simp only [pow_succ] at h
  norm_num [Int.negSucc_eq] at h
  have hR : -(∑ i ∈ range (k + 1), (-1 : ℝ) ^ i *
      (Nat.choose (k + 1) (i + 1) : ℝ)) + 1 = 0 := by
    exact_mod_cast h
  linarith

/-- Triangular fibers of the shifted Lommel double series. -/
theorem shiftedLommel_fiber (a : ℕ) (z : ℝ) (k : ℕ) :
    (∑ i : Fin (k + 1), shiftedLommelTerm a z i (k - i)) = shiftedLommelTarget a z k := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      if h : i < k + 1 then shiftedLommelTerm a z i (k - i) else 0) =
      ∑ i ∈ Finset.range (k + 1), shiftedLommelTerm a z i (k - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum]
  have hweight (i : ℕ) : lommelWeight 1 z i = z ^ i / (Nat.factorial (i + 1) : ℝ) := by
    simp [lommelWeight, Nat.factorial_succ, mul_comm]
  calc
    (∑ i ∈ Finset.range (k + 1), shiftedLommelTerm a z i (k - i)) =
        (-1 : ℝ) ^ k * z ^ (a + 2 * k + 2) /
          ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (a + k + 1) : ℝ)) *
          ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (k + 1) (i + 1) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [shiftedLommelTerm, hweight, besselTerm]
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsign : (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ i := by
        have hki : k = (k - i) + i := by omega
        conv_rhs => rw [hki, pow_add]
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hsign]
      have hsum : k - i + (a + i + 1) = a + k + 1 := by omega
      rw [hsum]
      have hpow : 2 * (k - i) + (a + i + 1) = a + 2 * k + 1 - i := by omega
      rw [hpow]
      rw [Nat.choose_eq_factorial_div_factorial (Nat.succ_le_succ hik)]
      have hki : k.succ - i.succ = k - i := by omega
      have hc := Nat.cast_div (K := ℝ)
        (Nat.factorial_mul_factorial_dvd_factorial (Nat.succ_le_succ hik))
      rw [hki] at hc
      push_cast
      rw [hc, ← pow_add]
      field_simp
      have hzz : z * (z ^ i * z ^ (a + 2 * k + 1 - i)) = z ^ (a + 2 * k + 2) := by
        calc
          z * (z ^ i * z ^ (a + 2 * k + 1 - i)) =
              z ^ (i + 1) * z ^ (a + 2 * k + 1 - i) := by rw [pow_succ]; ring
          _ = z ^ ((i + 1) + (a + 2 * k + 1 - i)) := (pow_add _ _ _).symm
          _ = z ^ (a + 2 * k + 2) := by congr 1; omega
      ring_nf at hzz ⊢
      rw [hzz]
      push_cast
      ring_nf
      simp only [Nat.succ_eq_add_one]
      all_goals norm_num [Int.negSucc_eq]
      all_goals try ring
      all_goals norm_cast
      all_goals exact ⟨Nat.factorial_ne_zero _, Nat.factorial_ne_zero _⟩
    _ = shiftedLommelTarget a z k := by
      rw [alternating_choose_succ_sum, shiftedLommelTarget, besselTerm]
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      push_cast
      ring

/-- **Shifted Lommel evaluation.** -/
theorem tsum_shiftedLommel (a : ℕ) (z : ℝ) :
    (∑' s : ℕ, z * (lommelWeight 1 z s * besselJ (a + s + 1) (2 * z))) =
      z ^ a / (Nat.factorial a : ℝ) - besselJ a (2 * z) := by
  let F₀ : ℕ × ℕ → ℝ := fun p => lommelWeight 1 z p.1 * besselTerm (p.1 + (a + 1)) (2 * z) p.2
  let F : ℕ × ℕ → ℝ := fun p => shiftedLommelTerm a z p.1 p.2
  let S₀ := ∑' p : ℕ × ℕ, F₀ p
  let S := ∑' p : ℕ × ℕ, F p
  have hF₀ : HasSum F₀ S₀ := (summable_lommelArray 1 (by omega) z (a + 1)).hasSum
  have hF : HasSum F S := by
    have h := hF₀.mul_left z
    have hS : z * S₀ = S := by
      dsimp [S, S₀, F, F₀, shiftedLommelTerm]
      rw [tsum_mul_left]
      congr 1
      apply tsum_congr
      intro p
      simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    rw [hS] at h
    apply h.congr
    intro p
    dsimp [F, F₀, shiftedLommelTerm]
    simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hL : HasSum (fun s : ℕ => z * (lommelWeight 1 z s * besselJ (a + s + 1) (2 * z))) S :=
    hF.prod_fiberwise (fun s => ((summable_besselTerm (a + s + 1) (2 * z)).hasSum.mul_left
      (lommelWeight 1 z s)).mul_left z)
  let G := F ∘ lommelTriangleEquiv.symm
  have hG : HasSum G S :=
    lommelTriangleEquiv.hasSum_iff.mp (by simpa only [G, Function.comp_def,
      Equiv.symm_apply_apply] using hF)
  have hT := hG.sigma (fun k => hasSum_fintype _)
  have hTarget : HasSum (shiftedLommelTarget a z) S := by
    convert hT using 1
    funext k
    simp only [G, Function.comp_apply, lommelTriangleEquiv]
    exact (shiftedLommel_fiber a z k).symm
  have hshift : (∑' k : ℕ, besselTerm a (2 * z) (k + 1)) =
      besselJ a (2 * z) - besselTerm a (2 * z) 0 := by
    have hs := (summable_besselTerm a (2 * z)).tsum_eq_zero_add
    rw [besselJ, hs]
    ring
  have hEval : (∑' k : ℕ, shiftedLommelTarget a z k) =
      z ^ a / (Nat.factorial a : ℝ) - besselJ a (2 * z) := by
    unfold shiftedLommelTarget
    rw [tsum_neg, hshift]
    have hzero : besselTerm a (2 * z) 0 = z ^ a / (Nat.factorial a : ℝ) := by
      simp [besselTerm]
    rw [hzero]
    ring
  exact hL.tsum_eq.trans (hTarget.tsum_eq.symm.trans hEval)

end LargestTypicalDegrees
