/- Finite summation of the bulk near-window estimates. -/
import NearFieldBulk

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- The inverse-square-root weight at a natural floor value. -/
noncomputable def bulkNatWeight (m : ℕ) : ℝ := (√((m : ℝ) / 3))⁻¹

@[simp] theorem bulkNatWeight_zero : bulkNatWeight 0 = 0 := by
  norm_num [bulkNatWeight]

theorem bulkNatWeight_nonneg (m : ℕ) : 0 ≤ bulkNatWeight m := by
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem bulkNatWeight_eq_sqrtThree (m : ℕ) :
    bulkNatWeight m = √3 * (√(m : ℝ))⁻¹ := by
  unfold bulkNatWeight
  rw [Real.sqrt_div (Nat.cast_nonneg m), div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The square-root telescoping difference. -/
noncomputable def bulkSqrtDiff (m : ℕ) : ℝ :=
  √((m + 1 : ℕ) : ℝ) - √(m : ℝ)

theorem bulkNatWeight_succ_le (m : ℕ) :
    bulkNatWeight (m + 1) ≤ 2 * √3 * bulkSqrtDiff m := by
  let A := √((m + 1 : ℕ) : ℝ)
  let B := √(m : ℝ)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hsq : A ^ 2 - B ^ 2 = 1 := by
    dsimp [A, B]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hbase : 1 / A ≤ 2 * (A - B) := by
    apply (div_le_iff₀ hA).2
    nlinarith [sq_nonneg (A - B)]
  calc
    bulkNatWeight (m + 1) = √3 * A⁻¹ := bulkNatWeight_eq_sqrtThree (m + 1)
    _ = √3 * (1 / A) := by rw [one_div]
    _ ≤ √3 * (2 * (A - B)) :=
      mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg 3)
    _ = 2 * √3 * bulkSqrtDiff m := by
      dsimp [bulkSqrtDiff, A, B]
      ring

/-- The finite natural-weight sum has a square-root, not logarithmic, bound. -/
theorem sum_range_bulkNatWeight_succ_le (N : ℕ) :
    (∑ m ∈ range N, bulkNatWeight (m + 1)) ≤ 2 * √3 * √(N : ℝ) := by
  calc
    _ ≤ ∑ m ∈ range N, 2 * √3 * bulkSqrtDiff m := by
      apply Finset.sum_le_sum
      intro m hm
      exact bulkNatWeight_succ_le m
    _ = 2 * √3 * ∑ m ∈ range N, bulkSqrtDiff m := by rw [Finset.mul_sum]
    _ = 2 * √3 * √(N : ℝ) := by
      have h := Finset.sum_range_sub (fun m : ℕ => √(m : ℝ)) N
      simp only [bulkSqrtDiff]
      rw [h]
      simp


/-- Real-valued distance from the support boundary. -/
noncomputable def bulkDistance (t : ℝ) (i : ℤ) : ℝ := 2 * t - |(i : ℝ)|

/-- Natural floor of the distance from the support boundary. -/
noncomputable def bulkFloor (t : ℝ) (i : ℤ) : ℕ := ⌊bulkDistance t i⌋₊

/-- Equality of floor distances on one sign forces equality of the integer sites. -/
theorem eq_of_bulkFloor_eq_same_sign {t : ℝ} {a b : ℤ}
    (ha : 0 ≤ bulkDistance t a) (hb : 0 ≤ bulkDistance t b)
    (hq : bulkFloor t a = bulkFloor t b)
    (hs : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) : a = b := by
  have ha0 := Nat.floor_le ha
  have hb0 := Nat.floor_le hb
  have ha1 := Nat.lt_floor_add_one (bulkDistance t a)
  have hb1 := Nat.lt_floor_add_one (bulkDistance t b)
  change ⌊bulkDistance t a⌋₊ = ⌊bulkDistance t b⌋₊ at hq
  have hab : bulkDistance t a - bulkDistance t b < 1 := by
    rw [hq] at ha1
    linarith
  have hba : bulkDistance t b - bulkDistance t a < 1 := by
    rw [← hq] at hb1
    linarith
  rcases hs with h | h
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.2
    have hrel : bulkDistance t a - bulkDistance t b = (b : ℝ) - (a : ℝ) := by
      dsimp [bulkDistance]
      rw [abs_of_nonneg haR, abs_of_nonneg hbR]
      ring
    have h₁ : ((b - a : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h₂ : (-1 : ℝ) < ((b - a : ℤ) : ℝ) := by push_cast; linarith
    have h₁' : b - a < 1 := by exact_mod_cast h₁
    have h₂' : -1 < b - a := by exact_mod_cast h₂
    omega
  · have haR : (a : ℝ) ≤ (0 : ℝ) := by exact_mod_cast h.1
    have hbR : (b : ℝ) ≤ (0 : ℝ) := by exact_mod_cast h.2
    have hrel : bulkDistance t a - bulkDistance t b = (a : ℝ) - (b : ℝ) := by
      dsimp [bulkDistance]
      rw [abs_of_nonpos haR, abs_of_nonpos hbR]
      ring
    have h₁ : ((a - b : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h₂ : (-1 : ℝ) < ((a - b : ℤ) : ℝ) := by push_cast; linarith
    have h₁' : a - b < 1 := by exact_mod_cast h₁
    have h₂' : -1 < a - b := by exact_mod_cast h₂
    omega

/-- The sign map used to show that a floor fiber has at most two sites. -/
def bulkSign (i : ℤ) : Fin 2 := if 0 ≤ i then 0 else 1

theorem card_bulkFloor_filter_le_two (S : Finset ℤ) (t : ℝ) (m : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ bulkDistance t i) :
    (S.filter (fun i => bulkFloor t i = m)).card ≤ 2 := by
  let F := S.filter (fun i => bulkFloor t i = m)
  have hinj : Set.InjOn bulkSign F := by
    intro a ha b hb hs
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    have hq : bulkFloor t a = bulkFloor t b := ha'.2.trans hb'.2.symm
    by_cases ha0 : 0 ≤ a
    · have hb0 : 0 ≤ b := by
        by_contra hb0
        norm_num [bulkSign, ha0, hb0] at hs
      exact eq_of_bulkFloor_eq_same_sign (hS a ha'.1) (hS b hb'.1) hq
        (Or.inl ⟨ha0, hb0⟩)
    · have ha0' : a ≤ 0 := le_of_not_ge ha0
      have hb0 : b ≤ 0 := by
        by_contra hb0
        have hb0' : 0 ≤ b := le_of_not_ge hb0
        norm_num [bulkSign, ha0, hb0'] at hs
      exact eq_of_bulkFloor_eq_same_sign (hS a ha'.1) (hS b hb'.1) hq
        (Or.inr ⟨ha0', hb0⟩)
  have hc := Finset.card_le_card_of_injOn (s := F) (t := (Finset.univ : Finset (Fin 2)))
    bulkSign (fun i hi => by simp) hinj
  simpa using hc


/-- The real weight before taking natural floors. -/
noncomputable def bulkRealWeight (t : ℝ) (i : ℤ) : ℝ :=
  (√(bulkDistance t i / 3))⁻¹

theorem bulkRealWeight_le_floor {t : ℝ} {i : ℤ} (hi : 3 ≤ bulkDistance t i) :
    bulkRealWeight t i ≤ bulkNatWeight (bulkFloor t i) := by
  have hi0 : 0 ≤ bulkDistance t i := by linarith
  have hfloor : (bulkFloor t i : ℝ) ≤ bulkDistance t i := Nat.floor_le hi0
  have hfloor3 : 3 ≤ bulkFloor t i := Nat.le_floor (by exact_mod_cast hi)
  have hfloor3R : (3 : ℝ) ≤ (bulkFloor t i : ℝ) := by exact_mod_cast hfloor3
  have hdiv : (bulkFloor t i : ℝ) / 3 ≤ bulkDistance t i / 3 := by linarith
  have hpos : 0 < (bulkFloor t i : ℝ) / 3 := by positivity
  have hsqrt : √((bulkFloor t i : ℝ) / 3) ≤ √(bulkDistance t i / 3) :=
    Real.sqrt_le_sqrt hdiv
  exact (inv_le_inv₀ (Real.sqrt_pos.2 (lt_of_lt_of_le hpos hdiv))
    (Real.sqrt_pos.2 hpos)).2 hsqrt

/-- Fiberwise summation of the natural weights. -/
theorem sum_bulkNatWeight_floor_le (S : Finset ℤ) (t : ℝ) (N : ℕ)
    (hS : ∀ i ∈ S, 3 ≤ bulkDistance t i)
    (hN : ∀ i ∈ S, bulkFloor t i ≤ N) :
    (∑ i ∈ S, bulkNatWeight (bulkFloor t i)) ≤ 4 * √3 * √(N : ℝ) := by
  let q : ℤ → ℕ := bulkFloor t
  have hinner (m : ℕ) :
      (∑ i ∈ S with q i = m, bulkNatWeight (q i)) ≤ 2 * bulkNatWeight m := by
    have hc : (S.filter (fun i => q i = m)).card ≤ 2 := by
      dsimp [q]
      exact card_bulkFloor_filter_le_two S t m (fun i hi => by linarith [hS i hi])
    calc
      _ = ∑ i ∈ S with q i = m, bulkNatWeight m := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = (S.filter (fun i => q i = m)).card • bulkNatWeight m := by rw [Finset.sum_const]
      _ ≤ 2 * bulkNatWeight m := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (bulkNatWeight_nonneg m)
  have hsubset : S.image q ⊆ range (N + 1) := by
    intro m hm
    rcases mem_image.mp hm with ⟨i, hi, rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (hN i hi))
  calc
    (∑ i ∈ S, bulkNatWeight (bulkFloor t i)) =
        ∑ m ∈ S.image q, ∑ i ∈ S with q i = m, bulkNatWeight (q i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (s := S) (t := S.image q) (fun i hi => mem_image.mpr ⟨i, hi, rfl⟩) _
    _ ≤ ∑ m ∈ S.image q, 2 * bulkNatWeight m := by
      apply Finset.sum_le_sum
      intro m hm
      exact hinner m
    _ = 2 * ∑ m ∈ S.image q, bulkNatWeight m := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ m ∈ range (N + 1), bulkNatWeight m := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun m hm hnot => bulkNatWeight_nonneg m)
    _ = 2 * ∑ m ∈ range N, bulkNatWeight (m + 1) := by
      rw [Finset.sum_range_succ', bulkNatWeight_zero, add_zero]
    _ ≤ 2 * (2 * √3 * √(N : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_range_bulkNatWeight_succ_le N) (by norm_num)
    _ = 4 * √3 * √(N : ℝ) := by ring

/-- Sum of the actual bulk near-window integrals. -/
theorem sum_bulk_nearWindowLog_mul_density_le (S : Finset ℤ) (t : ℝ) (N : ℕ)
    (ht : 0 < t)
    (hS : ∀ i ∈ S, 3 ≤ bulkDistance t i)
    (hN : ∀ i ∈ S, bulkFloor t i ≤ N) :
    (∑ i ∈ S, ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
      nearWindowLog (i : ℝ) y * scaledArcsineDensity t y) ≤
      (4 * Real.log 2) * (√(2 * t))⁻¹ * (4 * √3 * √(N : ℝ)) := by
  have hlocal (i : ℤ) (hi : i ∈ S) :
      (∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
        nearWindowLog (i : ℝ) y * scaledArcsineDensity t y) ≤
        (√(2 * t))⁻¹ * bulkNatWeight (bulkFloor t i) * (4 * Real.log 2) := by
    calc
      _ ≤ (√(2 * t))⁻¹ * bulkRealWeight t i * (4 * Real.log 2) := by
        simpa only [bulkDistance, bulkRealWeight] using
          integral_nearWindowLog_mul_density_le_bulk (t := t) (i := (i : ℝ)) ht (hS i hi)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (bulkRealWeight_le_floor (hS i hi))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ i ∈ S, (√(2 * t))⁻¹ * bulkNatWeight (bulkFloor t i) * (4 * Real.log 2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hlocal i hi
    _ = (√(2 * t))⁻¹ * (4 * Real.log 2) *
        ∑ i ∈ S, bulkNatWeight (bulkFloor t i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (√(2 * t))⁻¹ * (4 * Real.log 2) * (4 * √3 * √(N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (sum_bulkNatWeight_floor_le S t N hS hN)
      have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      positivity
    _ = _ := by ring


/-- The standard cutoff `N = ⌈2t⌉`. -/
theorem sum_bulk_nearWindowLog_mul_density_le_ceil (S : Finset ℤ) (t : ℝ)
    (ht : 0 < t) (hS : ∀ i ∈ S, 3 ≤ bulkDistance t i) :
    (∑ i ∈ S, ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
      nearWindowLog (i : ℝ) y * scaledArcsineDensity t y) ≤
      (4 * Real.log 2) * (√(2 * t))⁻¹ *
        (4 * √3 * √((⌈2 * t⌉₊ : ℕ) : ℝ)) := by
  exact sum_bulk_nearWindowLog_mul_density_le S t ⌈2 * t⌉₊ ht hS
    (fun i hi => (Nat.floor_le_ceil (bulkDistance t i)).trans
      (Nat.ceil_le_ceil (by simp [bulkDistance])))

end LargestTypicalDegrees
