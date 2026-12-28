/-
Finite edge-profile sums used in the interval crossing estimate.
The main theorem has explicit constant 9 and no analytic Bessel hypothesis.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- Integer part of the distance from `|m|` to the two Bessel edges `±2t`. -/
noncomputable def edgeDepth (t : ℝ) (m : ℤ) : ℕ :=
  ⌊abs (abs (m : ℝ) - 2 * t)⌋₊

/-- A shifted edge distance.  In the application `a = t^(1/3)`. -/
noncomputable def edgeDistance (a t : ℝ) (m : ℤ) : ℝ :=
  a + abs (abs (m : ℝ) - 2 * t)

/-- The depth fiber of a finite set. -/
noncomputable def depthFiber (t : ℝ) (A : Finset ℤ) (k : ℕ) : Finset ℤ :=
  A.filter (fun m => edgeDepth t m = k)

/-- Four canonical candidates in a depth fiber: inner/outer and positive/negative. -/
noncomputable def edgeCandidates (t : ℝ) (k : ℕ) : Finset ℤ :=
  {⌈2 * t + (k : ℝ)⌉, -⌈2 * t + (k : ℝ)⌉,
    ⌊2 * t - (k : ℝ)⌋, -⌊2 * t - (k : ℝ)⌋}

lemma edgeDepth_eq_iff (t : ℝ) (m : ℤ) (k : ℕ) :
    edgeDepth t m = k ↔
      (k : ℝ) ≤ abs (abs (m : ℝ) - 2 * t) ∧
        abs (abs (m : ℝ) - 2 * t) < (k : ℝ) + 1 := by
  exact Nat.floor_eq_iff (abs_nonneg _)

lemma depthFiber_subset_candidates (t : ℝ) (A : Finset ℤ) (k : ℕ) :
    depthFiber t A k ⊆ edgeCandidates t k := by
  intro m hm
  have hk : edgeDepth t m = k := (Finset.mem_filter.mp hm).2
  have hk' := (edgeDepth_eq_iff t m k).mp hk
  by_cases hout : 2 * t ≤ |(m : ℝ)|
  · have hdist : abs (abs (m : ℝ) - 2 * t) = |(m : ℝ)| - 2 * t :=
      abs_of_nonneg (sub_nonneg.mpr hout)
    rw [hdist] at hk'
    by_cases hm0 : 0 ≤ m
    · have hm0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have habs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg hm0R
      rw [habs] at hk'
      have hc : ⌈2 * t + (k : ℝ)⌉ = m := by
        apply Int.ceil_eq_iff.mpr
        constructor <;> linarith
      have hmc : m = ⌈2 * t + (k : ℝ)⌉ := hc.symm
      simp [edgeCandidates, hmc]
    · have hmneg : m < 0 := lt_of_not_ge hm0
      have hmnegR : (m : ℝ) < 0 := by exact_mod_cast hmneg
      have habs : |(m : ℝ)| = -(m : ℝ) := abs_of_neg hmnegR
      rw [habs] at hk'
      have hc : ⌈2 * t + (k : ℝ)⌉ = -m := by
        apply Int.ceil_eq_iff.mpr
        constructor <;> push_cast <;> linarith
      have hmc : m = -⌈2 * t + (k : ℝ)⌉ := by rw [hc]; simp
      simp [edgeCandidates, hmc]
  · have hinner : |(m : ℝ)| ≤ 2 * t := le_of_not_ge hout
    have hdist : abs (abs (m : ℝ) - 2 * t) = 2 * t - |(m : ℝ)| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hinner)]
      ring
    rw [hdist] at hk'
    by_cases hm0 : 0 ≤ m
    · have hm0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have habs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg hm0R
      rw [habs] at hk'
      have hc : ⌊2 * t - (k : ℝ)⌋ = m := by
        apply Int.floor_eq_iff.mpr
        constructor <;> linarith
      have hmc : m = ⌊2 * t - (k : ℝ)⌋ := hc.symm
      simp [edgeCandidates, hmc]
    · have hmneg : m < 0 := lt_of_not_ge hm0
      have hmnegR : (m : ℝ) < 0 := by exact_mod_cast hmneg
      have habs : |(m : ℝ)| = -(m : ℝ) := abs_of_neg hmnegR
      rw [habs] at hk'
      have hc : ⌊2 * t - (k : ℝ)⌋ = -m := by
        apply Int.floor_eq_iff.mpr
        constructor <;> push_cast <;> linarith
      have hmc : m = -⌊2 * t - (k : ℝ)⌋ := by rw [hc]; simp
      simp [edgeCandidates, hmc]

lemma card_depthFiber_le_four (t : ℝ) (A : Finset ℤ) (k : ℕ) :
    (depthFiber t A k).card ≤ 4 := by
  calc
    (depthFiber t A k).card ≤ (edgeCandidates t k).card :=
      Finset.card_le_card (depthFiber_subset_candidates t A k)
    _ ≤ 4 := Finset.card_le_four

lemma one_add_depth_le_edgeDistance {a : ℝ} (ha : 1 ≤ a) (t : ℝ) (m : ℤ) :
    1 + (edgeDepth t m : ℝ) ≤ edgeDistance a t m := by
  have hdepth : (edgeDepth t m : ℝ) ≤ abs (abs (m : ℝ) - 2 * t) := by
    exact Nat.floor_le (abs_nonneg _)
  dsimp [edgeDistance]
  linarith

lemma inv_sqrt_edgeDistance_le (ha : 1 ≤ a) (t : ℝ) (m : ℤ) :
    1 / Real.sqrt (edgeDistance a t m) ≤
      1 / Real.sqrt (1 + (edgeDepth t m : ℝ)) := by
  have hlow : 1 + (edgeDepth t m : ℝ) ≤ edgeDistance a t m :=
    one_add_depth_le_edgeDistance ha t m
  have hpos : 0 < Real.sqrt (1 + (edgeDepth t m : ℝ)) := by positivity
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hpos).2
  have hsqrt := Real.sqrt_le_sqrt hlow
  nlinarith

/-- The elementary reciprocal-square-root sum bound. -/
lemma sum_inv_sqrt_le_two_sqrt (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / Real.sqrt (1 + (k : ℝ))) ≤
      2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hx0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hy0 : 0 < Real.sqrt ((N : ℝ) + 1) := by positivity
      have hxy : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hx2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hN0
      have hy2 : Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) =
          (N : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
      have hstep : 1 / Real.sqrt (1 + (N : ℝ)) ≤
          2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) := by
        rw [show (1 : ℝ) + (N : ℝ) = (N : ℝ) + 1 by ring]
        apply (div_le_iff₀ hy0).2
        have hid : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) = 1 := by
          nlinarith
        have hle : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) ≤
            (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
              (2 * Real.sqrt ((N : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
          linarith
        nlinarith
      have hcast : (N + 1 : ℕ) = N + 1 := rfl
      calc
        (∑ k ∈ Finset.range N, 1 / Real.sqrt (1 + (k : ℝ))) +
            1 / Real.sqrt (1 + (N : ℝ)) ≤
            2 * Real.sqrt (N : ℝ) +
              2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) :=
          add_le_add ih hstep
        _ = 2 * Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
          push_cast
          ring

/-- The reciprocal-square-root weight in the crossing estimate. -/
noncomputable def edgeWeight (a t : ℝ) (m : ℤ) : ℝ :=
  1 / Real.sqrt (edgeDistance a t m)

lemma sum_highDepth_le_sqrt {a : ℝ} (ha : 1 ≤ a) (t : ℝ) (A : Finset ℤ)
    (hA : A.card ≠ 0) :
    (∑ m ∈ A.filter (fun m => ¬edgeDepth t m < A.card), edgeWeight a t m) ≤
      Real.sqrt (A.card : ℝ) := by
  classical
  let N : ℕ := A.card
  let H := A.filter (fun m => ¬edgeDepth t m < N)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hpoint : ∀ m ∈ H, edgeWeight a t m ≤ 1 / Real.sqrt (N : ℝ) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hNm : N ≤ edgeDepth t m := by omega
    have hNmR : (N : ℝ) ≤ (edgeDepth t m : ℝ) := by exact_mod_cast hNm
    have hdepth : (edgeDepth t m : ℝ) ≤ abs (abs (m : ℝ) - 2 * t) :=
      Nat.floor_le (abs_nonneg _)
    have hd : (N : ℝ) ≤ edgeDistance a t m := by
      dsimp [edgeDistance]
      linarith
    have hdpos : 0 < Real.sqrt (edgeDistance a t m) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hNR hd)
    have hNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    dsimp [edgeWeight]
    apply (div_le_div_iff₀ hdpos hNpos).2
    have hs := Real.sqrt_le_sqrt hd
    nlinarith
  change (∑ m ∈ H, edgeWeight a t m) ≤ _
  calc
    (∑ m ∈ H, edgeWeight a t m) ≤ H.card • (1 / Real.sqrt (N : ℝ)) :=
      Finset.sum_le_card_nsmul _ _ _ hpoint
    _ ≤ A.card • (1 / Real.sqrt (N : ℝ)) := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_filter_le _ _
    _ = Real.sqrt (N : ℝ) := by
      rw [nsmul_eq_mul]
      have hs := Real.mul_self_sqrt hNR.le
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hNR)]
      nlinarith

lemma sum_lowDepth_le {a : ℝ} (ha : 1 ≤ a) (t : ℝ) (A : Finset ℤ) :
    (∑ m ∈ A.filter (fun m => edgeDepth t m < A.card), edgeWeight a t m) ≤
      4 * ∑ k ∈ Finset.range A.card, 1 / Real.sqrt (1 + (k : ℝ)) := by
  classical
  let N : ℕ := A.card
  let L := A.filter (fun m => edgeDepth t m < N)
  have hmaps : ∀ m ∈ L, edgeDepth t m ∈ Finset.range N := by
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  change (∑ m ∈ L, edgeWeight a t m) ≤ _
  calc
    (∑ m ∈ L, edgeWeight a t m) =
        ∑ k ∈ Finset.range N,
          ∑ m ∈ L.filter (fun m => edgeDepth t m = k), edgeWeight a t m :=
      (Finset.sum_fiberwise_of_maps_to hmaps (edgeWeight a t)).symm
    _ ≤ ∑ k ∈ Finset.range N, 4 * (1 / Real.sqrt (1 + (k : ℝ))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hcard : (L.filter (fun m => edgeDepth t m = k)).card ≤ 4 := by
        apply le_trans (Finset.card_le_card (s := L.filter (fun m => edgeDepth t m = k))
          (t := depthFiber t A k) ?_) (card_depthFiber_le_four t A k)
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        apply Finset.mem_filter.mpr
        exact ⟨(Finset.mem_filter.mp hm'.1).1, hm'.2⟩
      have hpoint : ∀ m ∈ L.filter (fun m => edgeDepth t m = k),
          edgeWeight a t m ≤ 1 / Real.sqrt (1 + (k : ℝ)) := by
        intro m hm
        have hmk : edgeDepth t m = k := (Finset.mem_filter.mp hm).2
        calc
          edgeWeight a t m ≤ 1 / Real.sqrt (1 + (edgeDepth t m : ℝ)) :=
            inv_sqrt_edgeDistance_le ha t m
          _ = 1 / Real.sqrt (1 + (k : ℝ)) := by rw [hmk]
      calc
        (∑ m ∈ L.filter (fun m => edgeDepth t m = k), edgeWeight a t m) ≤
            (L.filter (fun m => edgeDepth t m = k)).card •
              (1 / Real.sqrt (1 + (k : ℝ))) :=
          Finset.sum_le_card_nsmul _ _ _ hpoint
        _ ≤ 4 • (1 / Real.sqrt (1 + (k : ℝ))) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
        _ = 4 * (1 / Real.sqrt (1 + (k : ℝ))) := nsmul_eq_mul _ _
    _ = 4 * ∑ k ∈ Finset.range N, 1 / Real.sqrt (1 + (k : ℝ)) := by
      rw [Finset.mul_sum]

/-- **Finite edge-profile sum bound.**  For `a ≥ 1`, every finite set `A`
satisfies `∑_{m∈A} 1/√(a + ||m|-2t|) ≤ 9√|A|`. -/
theorem sum_edgeWeight_le_nine_sqrt {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (A : Finset ℤ) :
    (∑ m ∈ A, edgeWeight a t m) ≤ 9 * Real.sqrt (A.card : ℝ) := by
  classical
  by_cases hA : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    subst A
    simp
  · have hlow := sum_lowDepth_le ha t A
    have hhigh := sum_highDepth_le_sqrt ha t A hA
    have hsqrt := sum_inv_sqrt_le_two_sqrt A.card
    calc
      (∑ m ∈ A, edgeWeight a t m) =
          (∑ m ∈ A.filter (fun m => edgeDepth t m < A.card), edgeWeight a t m) +
            ∑ m ∈ A.filter (fun m => ¬edgeDepth t m < A.card), edgeWeight a t m :=
        (Finset.sum_filter_add_sum_filter_not A
          (fun m => edgeDepth t m < A.card) (edgeWeight a t)).symm
      _ ≤ (4 * ∑ k ∈ Finset.range A.card, 1 / Real.sqrt (1 + (k : ℝ))) +
          Real.sqrt (A.card : ℝ) := add_le_add hlow hhigh
      _ ≤ 4 * (2 * Real.sqrt (A.card : ℝ)) + Real.sqrt (A.card : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) le_rfl
      _ = 9 * Real.sqrt (A.card : ℝ) := by ring

end LargestTypicalDegrees.PoissonMean
