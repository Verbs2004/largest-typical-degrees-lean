import PartitionRecurrence
import GeometricCutoff

/-!
# Lower recurrence estimates for the partition function

The estimates in this file are elementary comparisons with arithmetic-geometric
series.  They are the lower-bound half of the Hardy--Ramanujan induction.
-/

open scoped BigOperators Nat Topology
open Finset Filter Asymptotics

namespace HardyRamanujan

/-- The arithmetic-geometric cutoff used for a fixed divisor. -/
noncomputable def cutSum (c A : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (⌊A * Real.sqrt (n : ℝ)⌋₊ + 1),
    (m : ℝ) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ m

/-- The inner exponential sum in the divisor recurrence, with `d > 0`. -/
noncomputable def innerExp (b : ℝ) (d : ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n / d), (k + 1 : ℝ) *
    Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ))

lemma sqrt_sub_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  have hden : Real.sqrt x + Real.sqrt y ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy]

lemma sqrt_sub_le_of_cutoff {x k γ : ℝ} (hx : 0 < x) (hk : 0 ≤ k)
    (hγ1 : 1 ≤ γ)
    (hkbound : k ≤ (1 - (γ - 1) ^ 2) * x) :
    Real.sqrt x - Real.sqrt (x - k) ≤ k / (γ * Real.sqrt x) := by
  have hδ : (1 - (γ - 1) ^ 2) ≤ 1 := by nlinarith [sq_nonneg (γ - 1)]
  have hkx : k ≤ x := hkbound.trans (by nlinarith)
  have hy : 0 ≤ x - k := sub_nonneg.mpr hkx
  have hylower : (γ - 1) ^ 2 * x ≤ x - k := by nlinarith
  have hsqrt : (γ - 1) * Real.sqrt x ≤ Real.sqrt (x - k) := by
    apply (Real.le_sqrt (by positivity) hy).2
    rw [mul_pow, Real.sq_sqrt hx.le]
    exact hylower
  have hden : γ * Real.sqrt x ≤ Real.sqrt x + Real.sqrt (x - k) := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    nlinarith
  rw [sqrt_sub_eq_div hx hy]
  simpa only [sub_sub_cancel] using div_le_div_of_nonneg_left hk (by positivity) hden

lemma cutSum_eq_shift (c A : ℝ) (n : ℕ) :
    cutSum c A n = ∑ k ∈ range ⌊A * Real.sqrt (n : ℝ)⌋₊,
      ((k : ℝ) + 1) * Real.exp (-c / Real.sqrt (n : ℝ)) ^ (k + 1) := by
  rw [cutSum, Finset.sum_range_succ']
  simp

lemma innerExp_ge_cutoff {b γ A : ℝ} {d n : ℕ}
    (hb : 0 < b) (hγ1 : 1 ≤ γ)
    (hnNat : 0 < n) (hd : 0 < d) (hN : ⌊A * Real.sqrt (n : ℝ)⌋₊ ≤ n / d)
    (hkbound : ∀ k < ⌊A * Real.sqrt (n : ℝ)⌋₊,
      ((d * (k + 1) : ℕ) : ℝ) ≤ (1 - (γ - 1) ^ 2) * (n : ℝ)) :
    Real.exp (b * Real.sqrt (n : ℝ)) * cutSum (b * d / γ) A n ≤ innerExp b d n := by
  let N := ⌊A * Real.sqrt (n : ℝ)⌋₊
  let c := b * d / γ
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hpartial :
      Real.exp (b * Real.sqrt (n : ℝ)) * cutSum c A n ≤
        ∑ k ∈ range N, (k + 1 : ℝ) *
          Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ)) := by
    rw [cutSum_eq_shift, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hk0 : 0 ≤ ((k : ℝ) + 1) := by positivity
    have hcast : (((n - d * (k + 1) : ℕ) : ℝ)) = (n : ℝ) - d * (k + 1) := by
      have hdk : d * (k + 1) ≤ n := by
        have hkreal : ((d * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          have hbnd := hkbound k hkN
          have hδ : (1 - (γ - 1) ^ 2) ≤ 1 := by nlinarith [sq_nonneg (γ - 1)]
          exact hbnd.trans (by nlinarith)
        exact_mod_cast hkreal
      rw [Nat.cast_sub hdk]
      push_cast
      ring
    have hsqrt := sqrt_sub_le_of_cutoff (x := (n : ℝ)) (k := (d : ℝ) * (k + 1))
      hn (by positivity) hγ1 (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hkbound k hkN)
    have hsqrt' : b * (Real.sqrt (n : ℝ) -
        Real.sqrt ((n : ℝ) - d * (k + 1))) ≤ c * ((k + 1) / Real.sqrt (n : ℝ)) := by
      calc
        b * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - d * (k + 1))) ≤
            b * ((d : ℝ) * (k + 1) / (γ * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt hb.le
        _ = c * ((k + 1) / Real.sqrt (n : ℝ)) := by
          dsimp [c]
          ring
    have hexp : b * Real.sqrt (n : ℝ) + ((k : ℝ) + 1) * (-c / Real.sqrt (n : ℝ)) ≤
        b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ) := by
      rw [hcast]
      calc
        b * Real.sqrt (n : ℝ) + ((k : ℝ) + 1) * (-c / Real.sqrt (n : ℝ)) =
            b * Real.sqrt (n : ℝ) - c * ((k + 1) / Real.sqrt (n : ℝ)) := by ring
        _ ≤ b * Real.sqrt (n : ℝ) - b * (Real.sqrt (n : ℝ) -
            Real.sqrt ((n : ℝ) - d * (k + 1))) := by linarith
        _ = b * Real.sqrt ((n : ℝ) - d * (k + 1)) := by ring
    calc
      Real.exp (b * Real.sqrt (n : ℝ)) * (((k : ℝ) + 1) *
          Real.exp (-c / Real.sqrt (n : ℝ)) ^ (k + 1)) =
          ((k : ℝ) + 1) * Real.exp (b * Real.sqrt (n : ℝ) +
            ((k : ℝ) + 1) * (-c / Real.sqrt (n : ℝ))) := by
        rw [← Real.exp_nat_mul]
        calc
          Real.exp (b * Real.sqrt (n : ℝ)) * (((k : ℝ) + 1) *
              Real.exp ((k + 1 : ℕ) * (-c / Real.sqrt (n : ℝ)))) =
              ((k : ℝ) + 1) * (Real.exp (b * Real.sqrt (n : ℝ)) *
                Real.exp ((k + 1 : ℕ) * (-c / Real.sqrt (n : ℝ)))) := by ring
          _ = ((k : ℝ) + 1) * Real.exp (b * Real.sqrt (n : ℝ) +
              ((k : ℝ) + 1) * (-c / Real.sqrt (n : ℝ))) := by
            rw [← Real.exp_add]
            simp only [Nat.cast_add, Nat.cast_one]
      _ ≤ ((k : ℝ) + 1) * Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ)) := by
        gcongr
  apply hpartial.trans
  unfold innerExp
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
  intro i _ _
  positivity

/-- The limit of `cutSum c A n / n` as `n → ∞`. -/
noncomputable def cutoffLimit (c A : ℝ) : ℝ :=
  (1 - Real.exp (-c * A) * (1 + c * A)) / c ^ 2

lemma cutoffLimit_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun A : ℝ => cutoffLimit c A) atTop (nhds (1 / c ^ 2)) := by
  have h := tendsto_cutoff_limit c hc
  convert h using 1
  · ext A
    unfold cutoffLimit
    field_simp [hc.ne']
    ring

lemma cutSum_tendsto (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ => cutSum c A n / (n : ℝ)) atTop (nhds (cutoffLimit c A)) := by
  simpa only [cutSum, cutoffLimit] using tendsto_sum_range_floor_mul_sqrt c A hc hA

lemma exists_gamma_divisor_cutoff {b : ℝ} (hb : 0 < b)
    (hbC : b < Real.pi * Real.sqrt (2 / 3)) :
    ∃ γ : ℝ, ∃ D : ℕ, 1 < γ ∧ γ < 2 ∧
      1 < ∑ j : Fin D, γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2) := by
  let C := Real.pi * Real.sqrt (2 / 3)
  let Z := Real.pi ^ 2 / 6
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsq : C ^ 2 = 4 * Z := by
    dsimp [C, Z]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  have hratio : 2 * b / C < 2 := by
    apply (div_lt_iff₀ hC).2
    dsimp [C] at hbC ⊢
    nlinarith
  let γ := (max 1 (2 * b / C) + 2) / 2
  have hmax : max 1 (2 * b / C) < 2 := max_lt (by norm_num) hratio
  have hγ1 : 1 < γ := by
    have h := le_max_left 1 (2 * b / C)
    dsimp [γ]
    linarith
  have hγ2 : γ < 2 := by dsimp [γ]; linarith
  have hγratio : 2 * b / C < γ := by
    have h := le_max_right 1 (2 * b / C)
    dsimp [γ]
    linarith
  have hγC : 2 * b < γ * C := (div_lt_iff₀ hC).1 hγratio
  have hγsq : (2 * b) ^ 2 < (γ * C) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).2 hγC
  have h4 : 4 * b ^ 2 < 4 * (γ ^ 2 * Z) := by
    calc
      4 * b ^ 2 = (2 * b) ^ 2 := by ring
      _ < (γ * C) ^ 2 := hγsq
      _ = 4 * (γ ^ 2 * Z) := by rw [mul_pow, hCsq]; ring
  have hcoef0 : 1 < γ ^ 2 * Z / b ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hb)).2
    nlinarith
  have hcoef : 1 < γ ^ 2 / b ^ 2 * Z := by
    simpa only [div_mul_eq_mul_div] using hcoef0
  have hbase := (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    (γ ^ 2 / b ^ 2)
  have heq (D : ℕ) :
      (∑ j : Fin D, γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2)) =
        γ ^ 2 / b ^ 2 * ∑ k ∈ range (D + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => γ ^ 2 / (b ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) D,
      Finset.mul_sum, Finset.sum_range_succ']
    norm_num
    apply Finset.sum_congr rfl
    intro k _
    field_simp [hb.ne']
  have hlim : Tendsto (fun D : ℕ => ∑ j : Fin D,
      γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2)) atTop
      (nhds (γ ^ 2 / b ^ 2 * Z)) := by
    apply hbase.congr'
    filter_upwards with D
    exact (heq D).symm
  obtain ⟨D, hD⟩ := (hlim.eventually (lt_mem_nhds hcoef)).exists
  exact ⟨γ, D, hγ1, hγ2, hD⟩

lemma exists_cutoff_A {b γ : ℝ} {D : ℕ} (hb : 0 < b) (hγ : 0 < γ)
    (hD : 1 < ∑ j : Fin D, γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ 1 < ∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A := by
  have hlim : Tendsto (fun A : ℝ => ∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A)
      atTop (nhds (∑ j : Fin D, γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2))) := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    have hc : 0 < b * (j.1 + 1) / γ := by positivity
    have heq : 1 / (b * (j.1 + 1) / γ) ^ 2 =
        γ ^ 2 / (b ^ 2 * ((j.1 + 1 : ℕ) : ℝ) ^ 2) := by
      have hd : (((j.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast
      field_simp [hb.ne', hγ.ne', hd]
    rw [← heq]
    exact cutoffLimit_tendsto _ hc
  obtain ⟨A, hA, hsum⟩ := ((hlim.eventually (lt_mem_nhds hD)).and
    (eventually_ge_atTop 0)).exists
  exact ⟨A, hsum, hA⟩

lemma eventually_cutSum_gt {b γ A : ℝ} {D : ℕ} (hb : 0 < b) (hγ : 0 < γ)
    (hA : 0 ≤ A) (hsum : 1 < ∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < ∑ j : Fin D, cutSum (b * (j.1 + 1) / γ) A n := by
  have hlim : Tendsto (fun n : ℕ => ∑ j : Fin D,
      cutSum (b * (j.1 + 1) / γ) A n / (n : ℝ)) atTop
      (nhds (∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A)) := by
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact cutSum_tendsto _ _ (by positivity) hA
  filter_upwards [hlim.eventually (lt_mem_nhds hsum), eventually_gt_atTop 0] with n hn hnNat
  rw [← Finset.sum_div] at hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have h := (lt_div_iff₀ hnreal).1 hn
  simpa using h

lemma eventually_floor_mul_lt {A δ : ℝ} (D : ℕ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (D : ℝ) * (⌊A * Real.sqrt (n : ℝ)⌋₊ : ℝ) < δ * (n : ℝ) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => (⌊A * Real.sqrt (n : ℝ)⌋₊ : ℝ) /
      Real.sqrt (n : ℝ)) atTop (nhds A) := by
    exact (tendsto_nat_floor_mul_div_atTop hA).comp hs
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hlim := (hN.mul hi).const_mul (D : ℝ)
  have hlim0 : Tendsto (fun n : ℕ => (D : ℝ) *
      ((⌊A * Real.sqrt (n : ℝ)⌋₊ : ℝ) / Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ))⁻¹)) atTop (nhds 0) := by simpa using hlim
  have hev := hlim0.eventually (gt_mem_nhds hδ)
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hnNat
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have heq : (D : ℝ) * (⌊A * Real.sqrt (n : ℝ)⌋₊ : ℝ) / (n : ℝ) =
      (D : ℝ) * ((⌊A * Real.sqrt (n : ℝ)⌋₊ : ℝ) / Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ))⁻¹) := by
    field_simp [hs0]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [← heq] at hn
  apply (div_lt_iff₀ hnreal).1
  simpa only [Function.comp_def, zero_mul] using hn

lemma eventually_innerExp_sum_gt {b γ A : ℝ} {D : ℕ}
    (hb : 0 < b) (hγ1 : 1 < γ) (hγ2 : γ < 2) (hA : 0 ≤ A)
    (hsum : 1 < ∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) <
      ∑ j : Fin D, innerExp b (j.1 + 1) n := by
  let δ := 1 - (γ - 1) ^ 2
  have hδ : 0 < δ := by
    have hp : 0 < (γ - 1) * (2 - γ) := mul_pos (sub_pos.mpr hγ1) (sub_pos.mpr hγ2)
    dsimp [δ]
    nlinarith
  have hδle : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg (γ - 1)]
  filter_upwards [eventually_cutSum_gt hb (by linarith) hA hsum,
    eventually_floor_mul_lt D hA hδ, eventually_gt_atTop 0,
    eventually_ge_atTop D] with n hcut hsmall hnNat hDn
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hterm (j : Fin D) :
      Real.exp (b * Real.sqrt (n : ℝ)) * cutSum (b * (j.1 + 1) / γ) A n ≤
        innerExp b (j.1 + 1) n := by
    let d := j.1 + 1
    let N := ⌊A * Real.sqrt (n : ℝ)⌋₊
    have hd : 0 < d := by omega
    have hdD : d ≤ D := by exact j.isLt
    have hdNreal : ((d * N : ℕ) : ℝ) ≤ (n : ℝ) := by
      apply le_of_lt
      calc
        ((d * N : ℕ) : ℝ) ≤ (D : ℝ) * (N : ℝ) := by
          push_cast
          gcongr
        _ < δ * (n : ℝ) := hsmall
        _ ≤ 1 * (n : ℝ) := by gcongr
        _ = (n : ℝ) := one_mul _
    have hdN : d * N ≤ n := by exact_mod_cast hdNreal
    have hN : N ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by
      simpa only [Nat.mul_comm] using hdN)
    have hcomp : Real.exp (b * Real.sqrt (n : ℝ)) * cutSum (b * d / γ) A n ≤
        innerExp b d n := by
      apply innerExp_ge_cutoff hb hγ1.le hnNat hd hN
      intro k hk
      have hkN : k + 1 ≤ N := by omega
      apply le_of_lt
      calc
        ((d * (k + 1) : ℕ) : ℝ) ≤ (D : ℝ) * (N : ℝ) := by
          push_cast
          apply mul_le_mul
          · exact_mod_cast hdD
          · exact_mod_cast hkN
          · positivity
          · positivity
        _ < δ * (n : ℝ) := hsmall
    simpa only [d, Nat.cast_add, Nat.cast_one] using hcomp
  calc
    (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) =
        Real.exp (b * Real.sqrt (n : ℝ)) * (n : ℝ) := mul_comm _ _
    _ < Real.exp (b * Real.sqrt (n : ℝ)) *
          ∑ j : Fin D, cutSum (b * (j.1 + 1) / γ) A n :=
      mul_lt_mul_of_pos_left hcut (Real.exp_pos _)
    _ ≤ ∑ j : Fin D, innerExp b (j.1 + 1) n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hterm j

/-- The full exponential divisor sum in the recurrence. -/
noncomputable def recExp (b : ℝ) (n : ℕ) : ℝ :=
  ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)), (m.1 + 1 : ℝ) *
    Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))

lemma innerExp_eq_fin (b : ℝ) (d n : ℕ) :
    innerExp b d n = ∑ m : Fin (n / d), (m.1 + 1 : ℝ) *
      Real.exp (b * Real.sqrt ((n - d * (m.1 + 1) : ℕ) : ℝ)) := by
  unfold innerExp
  exact (Fin.sum_univ_eq_sum_range (fun k => (k + 1 : ℝ) *
    Real.exp (b * Real.sqrt ((n - d * (k + 1) : ℕ) : ℝ))) (n / d)).symm

lemma eventually_recExp_gt {b γ A : ℝ} {D : ℕ}
    (hb : 0 < b) (hγ1 : 1 < γ) (hγ2 : γ < 2) (hA : 0 ≤ A)
    (hsum : 1 < ∑ j : Fin D, cutoffLimit (b * (j.1 + 1) / γ) A) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) < recExp b n := by
  filter_upwards [eventually_innerExp_sum_gt hb hγ1 hγ2 hA hsum,
    eventually_ge_atTop D] with n hn hDn
  apply hn.trans_le
  let e := Fin.castLEEmb hDn
  calc
    (∑ j : Fin D, innerExp b (j.1 + 1) n) =
        ∑ j : Fin D, ∑ m : Fin (n / (j.1 + 1)), (m.1 + 1 : ℝ) *
          Real.exp (b * Real.sqrt ((n - (j.1 + 1) * (m.1 + 1) : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact innerExp_eq_fin _ _ _
    _ = ∑ d ∈ Finset.univ.map e, ∑ m : Fin (n / (d.1 + 1)), (m.1 + 1 : ℝ) *
          Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      rfl
    _ ≤ recExp b n := by
      unfold recExp
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      positivity

lemma eventually_recExp_gt_of_lt {b : ℝ} (hb : 0 < b)
    (hbC : b < Real.pi * Real.sqrt (2 / 3)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ)) < recExp b n := by
  obtain ⟨γ, D, hγ1, hγ2, hD⟩ := exists_gamma_divisor_cutoff hb hbC
  obtain ⟨A, hA, hsum⟩ := exists_cutoff_A hb (by linarith) hD
  exact eventually_recExp_gt hb hγ1 hγ2 hA hsum

lemma partition_recurrence_real_snd (n : ℕ) :
    (n : ℝ) * (pcount n : ℝ) = ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)),
      (m.1 + 1 : ℝ) * (pcount (n - (d.1 + 1) * (m.1 + 1)) : ℝ) := by
  exact_mod_cast partition_recurrence_fin_snd n

lemma pcount_pos (n : ℕ) : 0 < (pcount n : ℝ) := by
  have h : 0 < pcount n := by
    unfold pcount
    exact Fintype.card_pos
  exact_mod_cast h

/-- Every constant below the Hardy--Ramanujan constant is an exponential lower
bound, up to a positive finite factor. -/
theorem exists_lower_exponential {b : ℝ} (hb : 0 < b)
    (hbC : b < Real.pi * Real.sqrt (2 / 3)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * Real.exp (b * Real.sqrt (n : ℝ)) ≤ (pcount n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_recExp_gt_of_lt hb hbC)
  let f : ℕ → ℝ := fun n => (pcount n : ℝ) / Real.exp (b * Real.sqrt (n : ℝ))
  obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image (range (N + 1)) f (by simp)
  refine ⟨f n₀, ?_, ?_⟩
  · exact div_pos (pcount_pos n₀) (Real.exp_pos _)
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ N
      · have hnmem : n ∈ range (N + 1) := by simp; omega
        exact (le_div_iff₀ (Real.exp_pos _)).1 (hmin n hnmem)
      · have hnN : N + 1 ≤ n := by omega
        have hnpos : 0 < n := by omega
        have hsum : f n₀ * recExp b n ≤ (n : ℝ) * (pcount n : ℝ) := by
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
            f n₀ * (((m.1 : ℝ) + 1) *
                Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))) =
                ((m.1 : ℝ) + 1) * (f n₀ *
                  Real.exp (b * Real.sqrt ((n - (d.1 + 1) * (m.1 + 1) : ℕ) : ℝ))) := by
              ring
            _ ≤ ((m.1 : ℝ) + 1) * (pcount (n - (d.1 + 1) * (m.1 + 1)) : ℝ) := hmul
        have hchain : f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) <
            (n : ℝ) * (pcount n : ℝ) := by
          calc
            f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) <
                f n₀ * recExp b n := by
              apply mul_lt_mul_of_pos_left (hN n (by omega))
              exact div_pos (pcount_pos n₀) (Real.exp_pos _)
            _ ≤ (n : ℝ) * (pcount n : ℝ) := hsum
        rw [show f n₀ * ((n : ℝ) * Real.exp (b * Real.sqrt (n : ℝ))) =
          (n : ℝ) * (f n₀ * Real.exp (b * Real.sqrt (n : ℝ))) by ring] at hchain
        exact (lt_of_mul_lt_mul_left hchain (by positivity)).le

lemma log_pcount_nonneg (n : ℕ) : 0 ≤ Real.log (pcount n : ℝ) := by
  apply Real.log_nonneg
  have h : 1 ≤ pcount n := by
    unfold pcount
    exact Fintype.card_pos
  exact_mod_cast h

/-- Logarithmic form of `exists_lower_exponential`. -/
theorem eventually_log_pcount_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.pi * Real.sqrt (2 / 3) - ε) * Real.sqrt (n : ℝ) ≤
        Real.log (pcount n : ℝ) := by
  let C := Real.pi * Real.sqrt (2 / 3)
  by_cases hCε : C - ε ≤ 0
  · filter_upwards with n
    exact (mul_nonpos_of_nonpos_of_nonneg hCε (Real.sqrt_nonneg _)).trans (log_pcount_nonneg n)
  · let b := C - ε / 2
    have hb : 0 < b := by dsimp [b]; linarith
    have hbC : b < C := by dsimp [b]; linarith
    obtain ⟨c, hc, hpc⟩ := exists_lower_exponential hb hbC
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun n : ℕ => Real.log c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hs
    filter_upwards [hdiv.eventually (lt_mem_nhds (show -ε / 2 < 0 by linarith)),
      eventually_gt_atTop 0] with n hn hnNat
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnNat
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
    have hconst : -(ε / 2) * Real.sqrt (n : ℝ) < Real.log c := by
      have h := (lt_div_iff₀ hsqrt).1 hn
      simpa only [neg_div] using h
    have hlog : Real.log c + b * Real.sqrt (n : ℝ) ≤ Real.log (pcount n : ℝ) := by
      calc
        Real.log c + b * Real.sqrt (n : ℝ) =
            Real.log (c * Real.exp (b * Real.sqrt (n : ℝ))) := by
          rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
        _ ≤ Real.log (pcount n : ℝ) :=
          Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hpc n)
    calc
      (C - ε) * Real.sqrt (n : ℝ) = b * Real.sqrt (n : ℝ) -
          (ε / 2) * Real.sqrt (n : ℝ) := by dsimp [b]; ring
      _ ≤ Real.log c + b * Real.sqrt (n : ℝ) := by linarith
      _ ≤ Real.log (pcount n : ℝ) := hlog

end HardyRamanujan
