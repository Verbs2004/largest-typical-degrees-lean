/- Exact potential differences for profiles of bounded integer laws. -/
import UniformFirstVariation
import ArcsineProfileLaw

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

open RandomizedRounding

theorem tail_sub_tail_eq_indicator (w z : ℤ) :
    tail w (z - 1) - tail w z = if w = z then 1 else 0 := by
  simp only [tail]
  split_ifs <;> norm_num <;> omega

/-- A one-step profile difference is the point mass at that site. -/
theorem profile_sub_profile_eq_mass (L : BoundedLaw) (z : ℤ) :
    profile L (z - 1) - profile L z = L.mass z := by
  have h : profile L (z - 1) - profile L z =
      ∑ w ∈ lawBox L.radius, L.mass w * (if w = z then 1 else 0) := by
    unfold profile RandomizedRounding.expect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← mul_sub, tail_sub_tail_eq_indicator]
  rw [h]
  by_cases hz : z ∈ lawBox L.radius
  · simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    exact if_pos hz
  · rw [L.mass_eq_zero z (by simpa [lawBox] using hz)]
    apply Finset.sum_eq_zero
    intro w hw
    have hwz : w ≠ z := by
      intro h
      subst z
      exact hz hw
    simp [hwz]

/-- The logarithmic weight at one site, before substituting a law profile. -/
noncomputable def logSiteWeight (rho : ℤ → ℝ) (i z : ℤ) : ℝ :=
  (rho (z - 1) - rho z) * Real.log |(i : ℝ) - (z : ℝ)|

/-- Reindex the two lag sums as one sum over sites. -/
theorem sum_lag_profile_diff_eq_site (L : ℕ) (rho : ℤ → ℝ) (i : ℤ) :
    (∑ k ∈ Icc 1 L,
      ((rho (i + (k : ℤ) - 1) - rho (i + (k : ℤ))) +
        (rho (i - (k : ℤ) - 1) - rho (i - (k : ℤ)))) * Real.log k) =
      ∑ z ∈ Icc (i - (L : ℤ)) (i + (L : ℤ)), logSiteWeight rho i z := by
  let K : Finset ℕ := Icc 1 L
  let Z : Finset ℤ := Icc (i - (L : ℤ)) (i + (L : ℤ))
  have hRight : Z.filter (fun z => i < z) = K.image (fun k : ℕ => i + (k : ℤ)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, K, Z]
    constructor
    · rintro ⟨⟨hzl, hzu⟩, hiz⟩
      refine ⟨(z - i).toNat, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      omega
  have hLeft : Z.filter (fun z => z < i) = K.image (fun k : ℕ => i - (k : ℤ)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, K, Z]
    constructor
    · rintro ⟨⟨hzl, hzu⟩, hiz⟩
      refine ⟨(i - z).toNat, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      omega
  have hfirst : (∑ k ∈ K, (rho (i + (k : ℤ) - 1) - rho (i + (k : ℤ))) * Real.log k) =
      ∑ z ∈ Z.filter (fun z => i < z), logSiteWeight rho i z := by
    rw [hRight, Finset.sum_image (by intro a ha b hb hab; dsimp only at hab; omega)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have habs : |(i : ℝ) - ((i + (k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
      have he : (i : ℝ) - ((i + (k : ℤ) : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
      rw [he, abs_neg, abs_of_nonneg hk0]
    simp only [logSiteWeight, habs]
  have hsecond : (∑ k ∈ K, (rho (i - (k : ℤ) - 1) - rho (i - (k : ℤ))) * Real.log k) =
      ∑ z ∈ Z.filter (fun z => z < i), logSiteWeight rho i z := by
    rw [hLeft, Finset.sum_image (by intro a ha b hb hab; dsimp only at hab; omega)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have habs : |(i : ℝ) - ((i - (k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
      have he : (i : ℝ) - ((i - (k : ℤ) : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
      rw [he, abs_of_nonneg hk0]
    simp only [logSiteWeight, habs]
  have hpoint (z : ℤ) : logSiteWeight rho i z =
      (if i < z then logSiteWeight rho i z else 0) +
        (if z < i then logSiteWeight rho i z else 0) := by
    by_cases h₁ : i < z
    · have h₂ : ¬z < i := by omega
      simp [h₁, h₂]
    · by_cases h₂ : z < i
      · simp [h₁, h₂]
      · have hz : z = i := by omega
        subst z
        simp [logSiteWeight]
  have hsplit : (∑ z ∈ Z, logSiteWeight rho i z) =
      (∑ z ∈ Z.filter (fun z => i < z), logSiteWeight rho i z) +
        ∑ z ∈ Z.filter (fun z => z < i), logSiteWeight rho i z := by
    calc
      _ = ∑ z ∈ Z, ((if i < z then logSiteWeight rho i z else 0) +
          if z < i then logSiteWeight rho i z else 0) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact hpoint z
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_filter]
  change (∑ k ∈ K,
      ((rho (i + (k : ℤ) - 1) - rho (i + (k : ℤ))) +
        (rho (i - (k : ℤ) - 1) - rho (i - (k : ℤ)))) * Real.log k) =
      ∑ z ∈ Z, logSiteWeight rho i z
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, hfirst, hsecond, ← hsplit]

/-- With enough lags to cover both the observation site and the law's support,
the truncated potential difference is the exact expected log-distance. -/
theorem truncPotential_sub_profile (law : BoundedLaw) (t : ℝ) (L : ℕ) (i : ℤ)
    (hL : |(i : ℝ)| + (law.radius : ℝ) ≤ (L : ℝ)) :
    truncPotential t L (profile law) i - truncPotential t L (profile law) (i - 1) =
      Real.log t - RandomizedRounding.expect law (fun z => Real.log |(i : ℝ) - (z : ℝ)|) := by
  rw [truncPotential_sub, sum_lag_profile_diff_eq_site]
  have hbox : lawBox law.radius ⊆ Icc (i - (L : ℤ)) (i + (L : ℤ)) := by
    intro z hz
    rw [mem_lawBox] at hz
    have hlow : -(law.radius : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.1
    have hupp : (z : ℝ) ≤ (law.radius : ℝ) := by exact_mod_cast hz.2
    have hzR : |(z : ℝ)| ≤ (law.radius : ℝ) := abs_le.mpr ⟨hlow, hupp⟩
    have hd : |(i : ℝ) - (z : ℝ)| ≤ (L : ℝ) := by
      calc
        _ ≤ |(i : ℝ)| + |(z : ℝ)| := by simpa using abs_sub_le (i : ℝ) 0 z
        _ ≤ |(i : ℝ)| + (law.radius : ℝ) := add_le_add le_rfl hzR
        _ ≤ _ := hL
    rw [abs_le] at hd
    rw [Finset.mem_Icc]
    constructor
    · have h : (i : ℝ) - (L : ℝ) ≤ (z : ℝ) := by linarith [hd.2]
      exact_mod_cast h
    · have h : (z : ℝ) ≤ (i : ℝ) + (L : ℝ) := by linarith [hd.1]
      exact_mod_cast h
  have hsum : (∑ z ∈ Icc (i - (L : ℤ)) (i + (L : ℤ)),
      law.mass z * Real.log |(i : ℝ) - (z : ℝ)|) =
      RandomizedRounding.expect law (fun z => Real.log |(i : ℝ) - (z : ℝ)|) := by
    unfold RandomizedRounding.expect
    symm
    apply Finset.sum_subset hbox
    intro z hzZ hznot
    rw [law.mass_eq_zero z (by simpa [lawBox] using hznot), zero_mul]
  simp_rw [logSiteWeight, profile_sub_profile_eq_mass]
  rw [hsum]

end LargestTypicalDegrees
