import PartitionLower

/-!
# Upper recurrence estimates for the partition function

Global geometric majorants for the divisor recurrence.  These are the upper
half of the elementary Hardy--Ramanujan proof.
-/

open scoped BigOperators Nat Topology
open Finset Filter Asymptotics

namespace HardyRamanujan

/-- The full arithmetic-geometric series attached to a divisor `d`. -/
noncomputable def geomTotal (q : ℝ) (d : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * (q ^ d) ^ m

lemma geomTotal_eq (q : ℝ) (hq : ‖q‖ < 1) (d : ℕ) (hd : 0 < d) :
    geomTotal q d = q ^ d / (1 - q ^ d) ^ 2 := by
  exact tsum_coe_mul_geometric_of_norm_lt_one (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd.ne')

lemma geomTotal_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (∑' m : ℕ, (m : ℝ) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ m) /
      (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_tsum_nat_mul_exp_neg_div c hc).comp hs
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_def, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma innerExp_le_geomTotal {b : ℝ} {d n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hd : 0 < d) :
    innerExp b d n ≤ Real.exp (b * Real.sqrt (n : ℝ)) *
      geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) d := by
  let q := Real.exp (-(b / 2) / Real.sqrt (n : ℝ))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsqrt
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hpoint (k : ℕ) (hk : k + 1 ≤ n / d) :
      (k + 1 : ℝ) * Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ)) ≤
        Real.exp (b * Real.sqrt (n : ℝ)) * ((k + 1 : ℝ) * (q ^ d) ^ (k + 1)) := by
    have hdk : d * (k + 1) ≤ n := by
      have h := (Nat.le_div_iff_mul_le hd).1 hk
      rwa [Nat.mul_comm] at h
    have hcast : ((n - d * (k + 1) : ℕ) : ℝ) = (n : ℝ) - d * (k + 1) := by
      rw [Nat.cast_sub hdk]
      push_cast
      ring
    have hdkreal : (d : ℝ) * (k + 1) ≤ (n : ℝ) := by exact_mod_cast hdk
    have hy : 0 ≤ (n : ℝ) - d * (k + 1) := sub_nonneg.mpr hdkreal
    have hdiff : d * (k + 1) / (2 * Real.sqrt (n : ℝ)) ≤
        Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - d * (k + 1)) := by
      rw [sqrt_sub_eq_div hnreal hy]
      have hden : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - d * (k + 1)) ≤
          2 * Real.sqrt (n : ℝ) := by
        have hs := Real.sqrt_le_sqrt (show (n : ℝ) - d * (k + 1) ≤ n by
          exact sub_le_self (n : ℝ) (by positivity))
        linarith
      have hnum : (n : ℝ) - ((n : ℝ) - d * (k + 1)) = d * (k + 1) := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hexp : b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ) ≤
        b * Real.sqrt (n : ℝ) + ((k : ℝ) + 1) * (-(b * d / 2) / Real.sqrt (n : ℝ)) := by
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_left hdiff hb.le
      calc
        b * Real.sqrt ((n : ℝ) - d * (k + 1)) =
            b * Real.sqrt (n : ℝ) - b * (Real.sqrt (n : ℝ) -
              Real.sqrt ((n : ℝ) - d * (k + 1))) := by ring
        _ ≤ b * Real.sqrt (n : ℝ) - b * (d * (k + 1) / (2 * Real.sqrt (n : ℝ))) := by
          linarith
        _ = b * Real.sqrt (n : ℝ) + ((k : ℝ) + 1) *
            (-(b * d / 2) / Real.sqrt (n : ℝ)) := by ring
    calc
      (k + 1 : ℝ) * Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ)) ≤
          (k + 1 : ℝ) * Real.exp (b * Real.sqrt (n : ℝ) +
            ((k : ℝ) + 1) * (-(b * d / 2) / Real.sqrt (n : ℝ))) := by
        gcongr
      _ = Real.exp (b * Real.sqrt (n : ℝ)) * ((k + 1 : ℝ) * (q ^ d) ^ (k + 1)) := by
        have hpow : (q ^ d) ^ (k + 1) = Real.exp (((k : ℝ) + 1) *
            (-(b * d / 2) / Real.sqrt (n : ℝ))) := by
          dsimp [q]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hpow]
        calc
          ((k : ℝ) + 1) * Real.exp (b * Real.sqrt (n : ℝ) +
              ((k : ℝ) + 1) * (-(b * d / 2) / Real.sqrt (n : ℝ))) =
              ((k : ℝ) + 1) * (Real.exp (b * Real.sqrt (n : ℝ)) *
                Real.exp (((k : ℝ) + 1) * (-(b * d / 2) / Real.sqrt (n : ℝ)))) := by
            rw [← Real.exp_add]
          _ = Real.exp (b * Real.sqrt (n : ℝ)) * (((k : ℝ) + 1) *
              Real.exp (((k : ℝ) + 1) * (-(b * d / 2) / Real.sqrt (n : ℝ)))) := by ring
  unfold innerExp geomTotal
  calc
    (∑ k ∈ range (n / d), (k + 1 : ℝ) *
        Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ))) ≤
        ∑ k ∈ range (n / d), Real.exp (b * Real.sqrt (n : ℝ)) *
          ((k + 1 : ℝ) * (q ^ d) ^ (k + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hpoint k (by simpa using Finset.mem_range.mp hk)
    _ = Real.exp (b * Real.sqrt (n : ℝ)) *
        ∑ k ∈ range (n / d), (k + 1 : ℝ) * (q ^ d) ^ (k + 1) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (b * Real.sqrt (n : ℝ)) * ∑' m : ℕ, (m : ℝ) * (q ^ d) ^ m := by
      gcongr
      have hqd : ‖q ^ d‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hqnorm hd.ne'
      have hs : Summable (fun m : ℕ => (m : ℝ) * (q ^ d) ^ m) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hqd).summable
      have heq : (∑ k ∈ range (n / d), (k + 1 : ℝ) * (q ^ d) ^ (k + 1)) =
          ∑ k ∈ range (n / d + 1), (k : ℝ) * (q ^ d) ^ k := by
        rw [Finset.sum_range_succ']
        simp
      rw [heq]
      exact hs.sum_le_tsum _ (fun _ _ => by positivity)

lemma one_sub_exp_neg_lower {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 0 < 1 + x := by linarith
  apply (div_le_iff₀ h1).2
  have h := Real.add_one_le_exp x
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-x))
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith

lemma geomTotal_le_expanded {c : ℝ} {n d : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hd : 0 < d) :
    geomTotal (Real.exp (-c / Real.sqrt (n : ℝ))) d ≤
      Real.exp (-c / Real.sqrt (n : ℝ)) ^ d +
        Real.exp (-c / Real.sqrt (n : ℝ)) ^ d *
          (2 * Real.sqrt (n : ℝ) / (c * d)) +
        Real.exp (-c / Real.sqrt (n : ℝ)) ^ d *
          ((n : ℝ) / (c ^ 2 * d ^ 2)) := by
  let q := Real.exp (-c / Real.sqrt (n : ℝ))
  let x := c * d / Real.sqrt (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hsqrt
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hpow : q ^ d = Real.exp (-x) := by
    dsimp [q, x]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hx : 0 < x := by dsimp [x]; positivity
  have hden : x / (1 + x) ≤ 1 - q ^ d := by
    rw [hpow]
    exact one_sub_exp_neg_lower hx.le
  have hqdle : 0 ≤ 1 - q ^ d := sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)
  have hdenSq : (x / (1 + x)) ^ 2 ≤ (1 - q ^ d) ^ 2 :=
    (sq_le_sq₀ (by positivity) hqdle).2 hden
  rw [geomTotal_eq q hqnorm d hd]
  calc
    q ^ d / (1 - q ^ d) ^ 2 ≤ q ^ d / (x / (1 + x)) ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hq0 d)
        (sq_pos_of_pos (div_pos hx (by positivity))) hdenSq
    _ = q ^ d + q ^ d * (2 * Real.sqrt (n : ℝ) / (c * d)) +
        q ^ d * ((n : ℝ) / (c ^ 2 * d ^ 2)) := by
      dsimp [x]
      have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp [hc.ne', hsqrt.ne', hdreal]
      nlinarith [Real.sq_sqrt hnreal.le]

lemma geometric_tail_bound {c : ℝ} {n D : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hs : c / Real.sqrt (n : ℝ) ≤ 1) :
    (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1)) ≤
      2 * Real.sqrt (n : ℝ) / c := by
  let q := Real.exp (-c / Real.sqrt (n : ℝ))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hsqrt
  have hden : c / (2 * Real.sqrt (n : ℝ)) ≤ 1 - q := by
    have hx : 0 ≤ c / Real.sqrt (n : ℝ) := by positivity
    have hhalf : c / Real.sqrt (n : ℝ) / 2 ≤
        (c / Real.sqrt (n : ℝ)) / (1 + c / Real.sqrt (n : ℝ)) := by
      apply div_le_div_of_nonneg_left hx (by positivity)
      linarith
    have hlow := one_sub_exp_neg_lower hx
    simpa only [q, div_div, mul_comm, neg_div] using hhalf.trans hlow
  calc
    (∑ k ∈ range (n - D), q ^ (D + k + 1)) ≤ ∑ k ∈ range (n - D), q ^ k := by
      apply Finset.sum_le_sum
      intro k _
      exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
    _ ≤ ∑' k : ℕ, q ^ k :=
      (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun _ _ => by positivity)
    _ = 1 / (1 - q) := by simpa only [one_div] using tsum_geometric_of_lt_one hq0 hq1
    _ ≤ 1 / (c / (2 * Real.sqrt (n : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) hden
    _ = 2 * Real.sqrt (n : ℝ) / c := by field_simp [hc.ne', hsqrt.ne']

lemma geometric_div_tail_bound {c : ℝ} {n D : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hs : c / Real.sqrt (n : ℝ) ≤ 1) :
    (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
      (2 * Real.sqrt (n : ℝ) / (c * (D + k + 1)))) ≤
      4 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
  let q := Real.exp (-c / Real.sqrt (n : ℝ))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hstep : (∑ k ∈ range (n - D), q ^ (D + k + 1) *
      (2 * Real.sqrt (n : ℝ) / (c * (D + k + 1)))) ≤
      ∑ k ∈ range (n - D), q ^ (D + k + 1) *
        (2 * Real.sqrt (n : ℝ) / (c * (D + 1))) := by
    apply Finset.sum_le_sum
    intro k _
    have hd : (D : ℝ) + 1 ≤ D + k + 1 := by linarith
    have hconst : 0 ≤ 2 * Real.sqrt (n : ℝ) / (c * (D + 1)) := by positivity
    have hden : 0 < c * ((D : ℝ) + k + 1) := by positivity
    have hden' : 0 < c * ((D : ℝ) + 1) := by positivity
    have hdiv : 2 * Real.sqrt (n : ℝ) / (c * ((D : ℝ) + k + 1)) ≤
        2 * Real.sqrt (n : ℝ) / (c * ((D : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left (by positivity) hden'
      exact mul_le_mul_of_nonneg_left hd hc.le
    exact mul_le_mul_of_nonneg_left hdiv (pow_nonneg (Real.exp_pos _).le _)
  calc
    (∑ k ∈ range (n - D), q ^ (D + k + 1) *
        (2 * Real.sqrt (n : ℝ) / (c * (D + k + 1)))) ≤
        ∑ k ∈ range (n - D), q ^ (D + k + 1) *
          (2 * Real.sqrt (n : ℝ) / (c * (D + 1))) := hstep
    _ = (2 * Real.sqrt (n : ℝ) / (c * (D + 1))) *
        ∑ k ∈ range (n - D), q ^ (D + k + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ (2 * Real.sqrt (n : ℝ) / (c * (D + 1))) * (2 * Real.sqrt (n : ℝ) / c) := by
      exact mul_le_mul_of_nonneg_left (geometric_tail_bound hc hn hs) (by positivity)
    _ = 4 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
      field_simp [hc.ne', hsqrt.ne']
      rw [Real.sq_sqrt hnreal.le]
      ring

lemma geometric_sq_tail_bound {c : ℝ} {n D : ℕ}
    (hc : 0 < c) (hn : 0 < n) :
    (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
      ((n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2))) ≤
      2 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
  let q := Real.exp (-c / Real.sqrt (n : ℝ))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hstep : (∑ k ∈ range (n - D), q ^ (D + k + 1) *
      ((n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2))) ≤
      ∑ k ∈ range (n - D), (n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2) := by
    apply Finset.sum_le_sum
    intro k _
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.2 (by
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) (Real.sqrt_pos.2 hnreal))).le
    have hq : q ^ (D + k + 1) ≤ 1 := pow_le_one₀ hq0 hq1
    have hnon : 0 ≤ (n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2) := by positivity
    exact mul_le_of_le_one_left hnon hq
  have hsum : (∑ k ∈ range (n - D), (1 : ℝ) / ((D + k + 1 : ℕ) : ℝ) ^ 2) ≤
      2 / (D + 1) := by
    have heq : (∑ k ∈ range (n - D), (1 : ℝ) / ((D + k + 1 : ℕ) : ℝ) ^ 2) =
        ∑ i ∈ Ioo D (n + 1), ((i : ℝ) ^ 2)⁻¹ := by
      rw [show Ioo D (n + 1) = Ico (D + 1) (n + 1) by ext; simp,
        Finset.sum_Ico_eq_sum_range]
      have hlen : n + 1 - (D + 1) = n - D := by omega
      rw [hlen]
      simp only [one_div, Nat.add_right_comm]
    rw [heq]
    exact sum_Ioo_inv_sq_le D (n + 1)
  calc
    (∑ k ∈ range (n - D), q ^ (D + k + 1) *
        ((n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2))) ≤
        ∑ k ∈ range (n - D), (n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2) := hstep
    _ = (n : ℝ) / c ^ 2 * ∑ k ∈ range (n - D),
        (1 : ℝ) / ((D + k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hdreal : (((D + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [hc.ne', hdreal]
      norm_cast
    _ ≤ (n : ℝ) / c ^ 2 * (2 / (D + 1)) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
      have hD : ((D : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hc.ne', hD]

lemma geomTotal_tail_bound {c : ℝ} {n D : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hs : c / Real.sqrt (n : ℝ) ≤ 1) :
    (∑ k ∈ range (n - D), geomTotal (Real.exp (-c / Real.sqrt (n : ℝ))) (D + k + 1)) ≤
      2 * Real.sqrt (n : ℝ) / c + 6 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
  calc
    (∑ k ∈ range (n - D), geomTotal (Real.exp (-c / Real.sqrt (n : ℝ))) (D + k + 1)) ≤
        ∑ k ∈ range (n - D),
          (Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) +
            Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
              (2 * Real.sqrt (n : ℝ) / (c * (D + k + 1))) +
            Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
              ((n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2))) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Nat.cast_add, Nat.cast_one] using
        geomTotal_le_expanded (c := c) (n := n) (d := D + k + 1) hc hn (by omega)
    _ = (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1)) +
        (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
          (2 * Real.sqrt (n : ℝ) / (c * (D + k + 1)))) +
        (∑ k ∈ range (n - D), Real.exp (-c / Real.sqrt (n : ℝ)) ^ (D + k + 1) *
          ((n : ℝ) / (c ^ 2 * (D + k + 1) ^ 2))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 2 * Real.sqrt (n : ℝ) / c + 4 * (n : ℝ) / (c ^ 2 * (D + 1)) +
        2 * (n : ℝ) / (c ^ 2 * (D + 1)) := by
      exact add_le_add (add_le_add (geometric_tail_bound hc hn hs)
        (geometric_div_tail_bound hc hn hs)) (geometric_sq_tail_bound hc hn)
    _ = 2 * Real.sqrt (n : ℝ) / c + 6 * (n : ℝ) / (c ^ 2 * (D + 1)) := by ring

/-- The main, fixed-divisor part of the geometric upper sum. -/
noncomputable def mainGeom (b : ℝ) (D n : ℕ) : ℝ :=
  ∑ j : Fin D, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (j.1 + 1)

/-- The limiting main coefficient, before adding the explicit tail loss. -/
noncomputable def mainCoeff (b : ℝ) (D : ℕ) : ℝ :=
  ∑ j : Fin D, 1 / ((b / 2) * (j.1 + 1)) ^ 2

lemma recExp_le_geomTotal_sum {b : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    recExp b n ≤ Real.exp (b * Real.sqrt (n : ℝ)) *
      ∑ d : Fin n, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1) := by
  unfold recExp
  calc
    (∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)), (m.1 + 1 : ℝ) *
        Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))) =
        ∑ d : Fin n, innerExp b (d.1 + 1) n := by
      apply Finset.sum_congr rfl
      intro d _
      exact (innerExp_eq_fin _ _ _).symm
    _ ≤ ∑ d : Fin n, Real.exp (b * Real.sqrt (n : ℝ)) *
        geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1) := by
      apply Finset.sum_le_sum
      intro d _
      exact innerExp_le_geomTotal hb hn (by omega)
    _ = Real.exp (b * Real.sqrt (n : ℝ)) *
        ∑ d : Fin n, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1) := by
      rw [Finset.mul_sum]

lemma geomTotal_sum_split {b : ℝ} {D n : ℕ} (hDn : D ≤ n) :
    (∑ d : Fin n, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1)) =
      mainGeom b D n + ∑ k ∈ range (n - D),
        geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (D + k + 1) := by
  unfold mainGeom
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (k + 1)) n]
  have h := Finset.sum_range_add (fun k =>
    geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (k + 1)) D (n - D)
  rw [Nat.add_sub_of_le hDn] at h
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (k + 1)) D]
  exact h

lemma mainGeom_tendsto {b : ℝ} {D : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => mainGeom b D n / (n : ℝ)) atTop (nhds (mainCoeff b D)) := by
  unfold mainGeom mainCoeff
  have heq : (fun n : ℕ => (∑ j : Fin D,
      geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (j.1 + 1)) / (n : ℝ)) =
      (fun n : ℕ => ∑ j : Fin D, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ)))
        (j.1 + 1) / (n : ℝ)) := by
    funext n
    exact Finset.sum_div _ _ _
  rw [heq]
  apply tendsto_finsetSum Finset.univ
  intro j _
  let c := (b / 2) * (j.1 + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  change Tendsto (fun n : ℕ => geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ)))
    (j.1 + 1) / (n : ℝ)) atTop (nhds (1 / c ^ 2))
  have h := geomTotal_tendsto c hc
  apply h.congr'
  filter_upwards with n
  have hpow : Real.exp (-(b / 2) / Real.sqrt (n : ℝ)) ^ (j.1 + 1) =
      Real.exp (-c / Real.sqrt (n : ℝ)) := by
    dsimp [c]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [geomTotal, hpow]

lemma mainCoeff_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun D : ℕ => mainCoeff b D) atTop (nhds (4 / b ^ 2 * (Real.pi ^ 2 / 6))) := by
  have hbase := (hasSum_zeta_two.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul
    (4 / b ^ 2)
  apply hbase.congr'
  filter_upwards with D
  simp only [Function.comp_def]
  unfold mainCoeff
  rw [Fin.sum_univ_eq_sum_range (fun k => 1 / ((b / 2) * (k + 1)) ^ 2) D,
    Finset.mul_sum, Finset.sum_range_succ']
  norm_num
  apply Finset.sum_congr rfl
  intro k _
  have hd : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hb.ne', hd]
  ring

lemma eventually_recExp_lt_of_gt {b : ℝ} (hb : 0 < b)
    (hbC : Real.pi * Real.sqrt (2 / 3) < b) :
    ∀ᶠ n : ℕ in atTop, recExp b n < (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) := by
  let C := Real.pi * Real.sqrt (2 / 3)
  let Z := Real.pi ^ 2 / 6
  let c := b / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hCsq : C ^ 2 = 4 * Z := by
    dsimp [C, Z]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  have hsquare : C ^ 2 < b ^ 2 := (sq_lt_sq₀ hC.le hb.le).2 hbC
  have hfull : 4 / b ^ 2 * Z < 1 := by
    calc
      4 / b ^ 2 * Z = (4 * Z) / b ^ 2 := by ring
      _ = C ^ 2 / b ^ 2 := by rw [hCsq]
      _ < 1 := (div_lt_one (sq_pos_of_pos hb)).2 hsquare
  have htailD : Tendsto (fun D : ℕ => 6 / (c ^ 2 * (D + 1))) atTop (nhds 0) := by
    have hD1 : Tendsto (fun D : ℕ => (D : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop (hD1.const_mul_atTop (sq_pos_of_pos hc))
  have hF : Tendsto (fun D : ℕ => mainCoeff b D + 6 / (c ^ 2 * (D + 1))) atTop
      (nhds (4 / b ^ 2 * Z)) := by
    simpa only [add_zero] using (mainCoeff_tendsto hb).add htailD
  obtain ⟨D, hD⟩ := (hF.eventually (gt_mem_nhds hfull)).exists
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcs : Tendsto (fun n : ℕ => c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  have hsmall : Tendsto (fun n : ℕ => 2 / (c * Real.sqrt (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hs.const_mul_atTop hc)
  have hB : Tendsto (fun n : ℕ => mainGeom b D n / (n : ℝ) +
      2 / (c * Real.sqrt (n : ℝ)) + 6 / (c ^ 2 * (D + 1))) atTop
      (nhds (mainCoeff b D + 6 / (c ^ 2 * (D + 1)))) := by
    simpa only [add_zero] using ((mainGeom_tendsto hb).add hsmall).add_const
      (6 / (c ^ 2 * (D + 1)))
  filter_upwards [hB.eventually (gt_mem_nhds hD), hcs.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0, eventually_ge_atTop D] with n hnB hnCs hnNat hDn
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn
  have hsplit := geomTotal_sum_split (b := b) (D := D) (n := n) hDn
  have htail := geomTotal_tail_bound (c := c) (n := n) (D := D) hc hnNat hnCs.le
  dsimp [c] at htail
  have hmain : (∑ d : Fin n, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1)) ≤
      (n : ℝ) * (mainGeom b D n / (n : ℝ) + 2 / (c * Real.sqrt (n : ℝ)) +
        6 / (c ^ 2 * (D + 1))) := by
    rw [hsplit]
    calc
      mainGeom b D n + ∑ k ∈ range (n - D),
          geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (D + k + 1) ≤
          mainGeom b D n + (2 * Real.sqrt (n : ℝ) / c + 6 * (n : ℝ) / (c ^ 2 * (D + 1))) :=
        add_le_add le_rfl htail
      _ = (n : ℝ) * (mainGeom b D n / (n : ℝ) + 2 / (c * Real.sqrt (n : ℝ)) +
          6 / (c ^ 2 * (D + 1))) := by
        field_simp [hn.ne', hsqrt.ne', hc.ne']
        ring_nf
        rw [Real.sq_sqrt hn.le]
        ring
  have hrec := recExp_le_geomTotal_sum hb hnNat
  calc
    recExp b n ≤ Real.exp (b * Real.sqrt (n : ℝ)) *
        ∑ d : Fin n, geomTotal (Real.exp (-(b / 2) / Real.sqrt (n : ℝ))) (d.1 + 1) := hrec
    _ ≤ Real.exp (b * Real.sqrt (n : ℝ)) *
        ((n : ℝ) * (mainGeom b D n / (n : ℝ) + 2 / (c * Real.sqrt (n : ℝ)) +
          6 / (c ^ 2 * (D + 1)))) :=
      mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) *
        (mainGeom b D n / (n : ℝ) + 2 / (c * Real.sqrt (n : ℝ)) +
          6 / (c ^ 2 * (D + 1))) := by ring
    _ < (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) * 1 := by
      exact mul_lt_mul_of_pos_left hnB (by positivity)
    _ = (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) := by ring

/-- Every constant above the Hardy--Ramanujan constant is an exponential upper
bound, up to a positive finite factor. -/
theorem exists_upper_exponential {b : ℝ} (hb : 0 < b)
    (hbC : Real.pi * Real.sqrt (2 / 3) < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (pcount n : ℝ) ≤ c * Real.exp (b * Real.sqrt (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_recExp_lt_of_gt hb hbC)
  let f : ℕ → ℝ := fun n => (pcount n : ℝ) / Real.exp (b * Real.sqrt (n : ℝ))
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image (range (N + 1)) f (by simp)
  refine ⟨f n₀, ?_, ?_⟩
  · exact div_pos (pcount_pos n₀) (Real.exp_pos _)
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ N
      · have hnmem : n ∈ range (N + 1) := by simp; omega
        exact (div_le_iff₀ (Real.exp_pos _)).1 (hmax n hnmem)
      · have hnN : N + 1 ≤ n := by omega
        have hnpos : 0 < n := by omega
        have hsum : (n : ℝ) * (pcount n : ℝ) ≤ f n₀ * recExp b n := by
          rw [partition_recurrence_real_snd, recExp, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro d _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m _
          have hsub : n - (d.1 + 1) * (m.1 + 1) < n :=
            Nat.sub_lt hnpos (by positivity)
          have hi := ih _ hsub
          have hmul := mul_le_mul_of_nonneg_left hi
            (by positivity : 0 ≤ ((m.1 : ℝ) + 1))
          calc
            ((m.1 : ℝ) + 1) * (pcount (n - (d.1 + 1) * (m.1 + 1)) : ℝ) ≤
                ((m.1 : ℝ) + 1) * (f n₀ *
                  Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))) := hmul
            _ = f n₀ * (((m.1 : ℝ) + 1) *
                Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))) := by
              ring
        have hchain : (n : ℝ) * (pcount n : ℝ) <
            f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) := by
          calc
            (n : ℝ) * (pcount n : ℝ) ≤ f n₀ * recExp b n := hsum
            _ < f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) := by
              apply mul_lt_mul_of_pos_left (hN n (by omega))
              exact div_pos (pcount_pos n₀) (Real.exp_pos _)
        rw [show f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) =
          (n : ℝ) * (f n₀ * Real.exp (b * Real.sqrt (n : ℝ))) by ring] at hchain
        exact (lt_of_mul_lt_mul_left hchain (by positivity)).le

/-- Logarithmic form of `exists_upper_exponential`. -/
theorem eventually_log_pcount_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (pcount n : ℝ) ≤
      (Real.pi * Real.sqrt (2 / 3) + ε) * Real.sqrt (n : ℝ) := by
  let C := Real.pi * Real.sqrt (2 / 3)
  let b := C + ε / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : C < b := by dsimp [b]; linarith
  obtain ⟨c, hc, hpc⟩ := exists_upper_exponential hb hbC
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => Real.log c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  filter_upwards [hdiv.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith)),
    eventually_gt_atTop 0] with n hn hnNat
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hconst : Real.log c < (ε / 2) * Real.sqrt (n : ℝ) :=
    (div_lt_iff₀ hsqrt).1 hn
  have hlog : Real.log (pcount n : ℝ) ≤ Real.log c + b * Real.sqrt (n : ℝ) := by
    calc
      Real.log (pcount n : ℝ) ≤ Real.log (c * Real.exp (b * Real.sqrt (n : ℝ))) :=
        Real.log_le_log (pcount_pos n) (hpc n)
      _ = Real.log c + b * Real.sqrt (n : ℝ) := by
        rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
  calc
    Real.log (pcount n : ℝ) ≤ Real.log c + b * Real.sqrt (n : ℝ) := hlog
    _ ≤ (C + ε) * Real.sqrt (n : ℝ) := by dsimp [b]; nlinarith

/-- The Hardy--Ramanujan logarithmic partition asymptotic in little-`o` form. -/
theorem hardyRamanujan_log_pcount :
    (fun n : ℕ => Real.log (pcount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  apply isLittleO_iff.2
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [eventually_log_pcount_lower hε2, eventually_log_pcount_upper hε2] with n hl hu
  have hs : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hs]
  have habs : |Real.log (pcount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)| ≤
        (ε / 2) * Real.sqrt (n : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith
  exact habs.trans (by gcongr; linarith)

end HardyRamanujan
