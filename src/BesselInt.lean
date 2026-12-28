/-
Integer-order extension of the Bessel functions and projection kernel.

The negative-order convention is `J_(-n) = (-1)^n J_n`.
-/
import BesselKernel

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The Bessel function of arbitrary integer order. -/
noncomputable def besselJZ (z : ℤ) (x : ℝ) : ℝ :=
  match z with
  | Int.ofNat n => besselJ n x
  | Int.negSucc n => (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x

@[simp] theorem besselJZ_ofNat (n : ℕ) (x : ℝ) :
    besselJZ (Int.ofNat n) x = besselJ n x := rfl

@[simp] theorem besselJZ_negSucc (n : ℕ) (x : ℝ) :
    besselJZ (Int.negSucc n) x = (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x := rfl

/-- The three-term recurrence at every integer order, including zero and
negative orders. -/
theorem besselJZ_threeTermRecurrence (x : ℝ) (z : ℤ) :
    2 * (z : ℝ) * besselJZ z x =
      x * (besselJZ (z - 1) x + besselJZ (z + 1) x) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          have hm : Int.ofNat 0 - 1 = Int.negSucc 0 := by simp
          have hp : Int.ofNat 0 + 1 = Int.ofNat 1 := by simp
          rw [hm, hp]
          simp [besselJZ]
      | succ n =>
          have hm : Int.ofNat (n + 1) - 1 = Int.ofNat n := by simp
          have hp : Int.ofNat (n + 1) + 1 = Int.ofNat (n + 2) := by simp; omega
          rw [hm, hp]
          have h := besselJ_threeTermRecurrence x n
          simpa [besselJZ, Nat.cast_add, Nat.cast_one, add_assoc] using h
  | negSucc n =>
      cases n with
      | zero =>
          have hm : Int.negSucc 0 - 1 = Int.negSucc 1 := by simp
          have hp : Int.negSucc 0 + 1 = Int.ofNat 0 := by simp
          rw [hm, hp]
          have h := besselJ_threeTermRecurrence x 0
          simp [besselJZ] at *
          linear_combination h
      | succ n =>
          have hm : Int.negSucc (n + 1) - 1 = Int.negSucc (n + 2) := by simp
          have hp : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
          rw [hm, hp]
          have h := besselJ_threeTermRecurrence x (n + 1)
          simp [besselJZ, pow_succ] at *
          linear_combination (-(-1 : ℝ) ^ n) * h

/-- The negative-order symmetry in natural-cast form. -/
theorem besselJZ_neg_natCast (n : ℕ) (x : ℝ) :
    besselJZ (-(n : ℤ)) x = (-1 : ℝ) ^ n * besselJ n x := by
  cases n with
  | zero => simp [besselJZ]
  | succ n =>
      change besselJZ (Int.negSucc n) x = _
      rfl

/-- Every fixed integer translate of the Bessel order tends to zero. -/
theorem tendsto_besselJZ_add_nat_atTop (p : ℤ) (x : ℝ) :
    Tendsto (fun k : ℕ => besselJZ (p + (k : ℤ)) x) atTop (𝓝 0) := by
  cases p with
  | ofNat n =>
      simpa only [Function.comp_def, Int.ofNat_eq_natCast, ← Int.natCast_add, besselJZ,
        Nat.add_comm] using
        (tendsto_besselJ_atTop x).comp (tendsto_add_atTop_nat n)
  | negSucc n =>
      have h := (tendsto_besselJ_atTop x).comp (tendsto_sub_atTop_nat (n + 1))
      apply h.congr'
      filter_upwards [eventually_ge_atTop (n + 1)] with k hk
      have heq : Int.negSucc n + (k : ℤ) = Int.ofNat (k - (n + 1)) := by
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]
        omega
      rw [heq]
      rfl

/-- Shifted products are summable for arbitrary integer starting orders. -/
theorem summable_besselJZ_shift_mul (p q : ℤ) (x : ℝ) :
    Summable (fun k : ℕ => besselJZ (p + (k : ℤ)) x * besselJZ (q + (k : ℤ)) x) := by
  let N : ℕ := p.natAbs + q.natAbs
  have hpnonneg : 0 ≤ p + (N : ℤ) := by
    have habs : -(p.natAbs : ℤ) ≤ p := by
      rw [← Int.abs_eq_natAbs]
      exact neg_abs_le p
    have hNnat : p.natAbs ≤ N := by dsimp [N]; omega
    have hN : (p.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hNnat
    omega
  have hqnonneg : 0 ≤ q + (N : ℤ) := by
    have habs : -(q.natAbs : ℤ) ≤ q := by
      rw [← Int.abs_eq_natAbs]
      exact neg_abs_le q
    have hNnat : q.natAbs ≤ N := by dsimp [N]; omega
    have hN : (q.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hNnat
    omega
  let pN : ℕ := (p + (N : ℤ)).toNat
  let qN : ℕ := (q + (N : ℤ)).toNat
  have hpN : (pN : ℤ) = p + (N : ℤ) := Int.toNat_of_nonneg hpnonneg
  have hqN : (qN : ℤ) = q + (N : ℤ) := Int.toNat_of_nonneg hqnonneg
  apply (summable_nat_add_iff N).1
  have heq : (fun k : ℕ => besselJZ (p + ((k + N : ℕ) : ℤ)) x *
      besselJZ (q + ((k + N : ℕ) : ℤ)) x) =
      (fun k : ℕ => besselJ (pN + k) x * besselJ (qN + k) x) := by
    funext k
    have hp : p + ((k + N : ℕ) : ℤ) = Int.ofNat (pN + k) := by
      calc
        p + ((k + N : ℕ) : ℤ) = (p + (N : ℤ)) + (k : ℤ) := by
          push_cast
          ring
        _ = (pN : ℤ) + (k : ℤ) := by rw [hpN]
        _ = Int.ofNat (pN + k) := by norm_num
    have hq : q + ((k + N : ℕ) : ℤ) = Int.ofNat (qN + k) := by
      calc
        q + ((k + N : ℕ) : ℤ) = (q + (N : ℤ)) + (k : ℤ) := by
          push_cast
          ring
        _ = (qN : ℤ) + (k : ℤ) := by rw [hqN]
        _ = Int.ofNat (qN + k) := by norm_num
    rw [hp, hq]
    rfl
  rw [heq]
  exact summable_besselJ_shift_mul pN qN x

/-- Scaled recurrence at an arbitrary integer order. -/
theorem besselJZ_recurrence_scaled (z : ℤ) (x : ℝ) :
    ((z : ℝ) + 1) * besselJZ (z + 1) x =
      (x / 2) * (besselJZ z x + besselJZ (z + 1 + 1) x) := by
  have h := besselJZ_threeTermRecurrence x (z + 1)
  rw [show z + 1 - 1 = z by ring] at h
  push_cast at h
  linear_combination h / 2

/-- Cross term for the full integer-index projection kernel. -/
noncomputable def besselProjectionTermZ (p q : ℤ) (x : ℝ) (k : ℕ) : ℝ :=
  besselJZ (p + ((k + 1 : ℕ) : ℤ)) x * besselJZ (q + ((k + 1 : ℕ) : ℤ)) x

/-- Integer-order discrete Wronskian. -/
noncomputable def besselWronskianZ (p q : ℤ) (x : ℝ) (k : ℕ) : ℝ :=
  besselJZ (p + (k : ℤ)) x * besselJZ (q + ((k + 1 : ℕ) : ℤ)) x -
    besselJZ (p + ((k + 1 : ℕ) : ℤ)) x * besselJZ (q + (k : ℤ)) x

/-- One recurrence step for the full integer projection kernel. -/
theorem besselProjectionTermZ_eq_wronskian_sub (p q : ℤ) (x : ℝ) (k : ℕ) :
    ((p : ℝ) - (q : ℝ)) * besselProjectionTermZ p q x k =
      (x / 2) * (besselWronskianZ p q x k - besselWronskianZ p q x (k + 1)) := by
  have hp := besselJZ_recurrence_scaled (p + (k : ℤ)) x
  have hq := besselJZ_recurrence_scaled (q + (k : ℤ)) x
  have hkcast : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by norm_num
  simp only [besselProjectionTermZ, besselWronskianZ]
  simp only [hkcast]
  push_cast at hp hq ⊢
  simp only [Nat.cast_add, Nat.cast_one] at *
  linear_combination (norm := ring_nf) besselJZ (q + (k : ℤ) + 1) x * hp -
    besselJZ (p + (k : ℤ) + 1) x * hq

/-- Finite telescoping for the full integer projection kernel. -/
theorem sum_range_besselProjectionTermZ (p q : ℤ) (x : ℝ) (N : ℕ) :
    ((p : ℝ) - (q : ℝ)) * (∑ k ∈ range N, besselProjectionTermZ p q x k) =
      (x / 2) * (besselWronskianZ p q x 0 - besselWronskianZ p q x N) := by
  rw [← sum_range_sub' (besselWronskianZ p q x) N, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  exact besselProjectionTermZ_eq_wronskian_sub p q x k

/-- Summability of the full integer projection-kernel terms. -/
theorem summable_besselProjectionTermZ (p q : ℤ) (x : ℝ) :
    Summable (besselProjectionTermZ p q x) := by
  have heq : besselProjectionTermZ p q x = (fun k : ℕ =>
      besselJZ ((p + 1) + (k : ℤ)) x * besselJZ ((q + 1) + (k : ℤ)) x) := by
    funext k
    simp only [besselProjectionTermZ]
    have hp : p + ((k + 1 : ℕ) : ℤ) = (p + 1) + (k : ℤ) := by push_cast; ring
    have hq : q + ((k + 1 : ℕ) : ℤ) = (q + 1) + (k : ℤ) := by push_cast; ring
    rw [hp, hq]
  rw [heq]
  exact summable_besselJZ_shift_mul (p + 1) (q + 1) x

/-- The integer-order Wronskian vanishes at infinity. -/
theorem tendsto_besselWronskianZ_atTop (p q : ℤ) (x : ℝ) :
    Tendsto (besselWronskianZ p q x) atTop (𝓝 0) := by
  have hp0 := tendsto_besselJZ_add_nat_atTop p x
  have hq0 := tendsto_besselJZ_add_nat_atTop q x
  have hp1 : Tendsto (fun k : ℕ => besselJZ (p + ((k + 1 : ℕ) : ℤ)) x)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hp0.comp (tendsto_add_atTop_nat 1)
  have hq1 : Tendsto (fun k : ℕ => besselJZ (q + ((k + 1 : ℕ) : ℤ)) x)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hq0.comp (tendsto_add_atTop_nat 1)
  unfold besselWronskianZ
  simpa only [zero_mul, sub_zero] using (hp0.mul hq1).sub (hp1.mul hq0)

/-- The BOO projection-kernel series on all integer indices. -/
noncomputable def besselProjection (p q : ℤ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, besselProjectionTermZ p q (2 * t) k

/-- Off-diagonal evaluation of the BOO projection kernel at all integer indices. -/
theorem besselProjection_eq_offDiag {p q : ℤ} (hpq : p ≠ q) (t : ℝ) :
    besselProjection p q t =
      t * (besselJZ p (2 * t) * besselJZ (q + 1) (2 * t) -
        besselJZ (p + 1) (2 * t) * besselJZ q (2 * t)) / ((p : ℝ) - (q : ℝ)) := by
  have hpqR : (p : ℝ) ≠ (q : ℝ) := by exact_mod_cast hpq
  have hpq0 : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr hpqR
  have hsum := (summable_besselProjectionTermZ p q (2 * t)).hasSum
  have hlim1 := hsum.tendsto_sum_nat.const_mul ((p : ℝ) - (q : ℝ))
  have hW := tendsto_besselWronskianZ_atTop p q (2 * t)
  have hlim0 : Tendsto (fun N : ℕ =>
      t * (besselWronskianZ p q (2 * t) 0 - besselWronskianZ p q (2 * t) N)) atTop
      (𝓝 (t * besselWronskianZ p q (2 * t) 0)) := by
    convert (tendsto_const_nhds.sub hW).const_mul t using 1
    simp
  have hlim2 : Tendsto (fun N : ℕ => ((p : ℝ) - (q : ℝ)) *
      (∑ k ∈ range N, besselProjectionTermZ p q (2 * t) k)) atTop
      (𝓝 (t * besselWronskianZ p q (2 * t) 0)) := by
    apply hlim0.congr'
    filter_upwards [Filter.Eventually.of_forall (sum_range_besselProjectionTermZ p q (2 * t))]
    intro N hN
    rw [hN]
    ring
  have heq := tendsto_nhds_unique hlim1 hlim2
  change (∑' k : ℕ, besselProjectionTermZ p q (2 * t) k) = _
  apply (eq_div_iff hpq0).2
  simp only [besselWronskianZ, Nat.cast_zero, add_zero] at heq
  linear_combination heq

/-- Symmetry of the Bessel projection kernel. -/
theorem besselProjection_comm (p q : ℤ) (t : ℝ) :
    besselProjection q p t = besselProjection p q t := by
  unfold besselProjection besselProjectionTermZ
  apply tsum_congr
  intro k
  exact mul_comm _ _

/-- Diagonal entries of the Bessel projection kernel are nonnegative. -/
theorem besselProjection_diag_nonneg (p : ℤ) (t : ℝ) :
    0 ≤ besselProjection p p t := by
  unfold besselProjection besselProjectionTermZ
  apply tsum_nonneg
  intro k
  exact mul_self_nonneg _

end LargestTypicalDegrees
