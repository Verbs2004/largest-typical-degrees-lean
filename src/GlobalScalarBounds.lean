import GlobalBasicEnergy

/-!
# Scalar bootstrap for the global energy and height

No combinatorial assumptions occur in the main lemma.  It turns the two
self-bounds used in the maximal-degree argument into linear `Q = O(t)` and
quadratic `B² = O(L*t)` estimates.
-/

noncomputable section

namespace LargestTypicalDegrees

/-- Explicit constant in the linear quadratic-energy bound. -/
def scalarEnergyBound (c0 c : ℝ) : ℝ :=
  2 + 2 * c0 * (c0 + 1) + 4 * c0 * c * (c0 + 1) ^ 2

/-- Explicit constant in the quadratic global-height bound. -/
def scalarHeightBound (c0 c : ℝ) : ℝ :=
  2 * c * (1 + scalarEnergyBound c0 c) + c ^ 2

/-- A direct square comparison used in the large-energy branch. -/
theorem height_le_of_large_energy {t L Q B c0 c : ℝ}
    (hc0 : 0 < c0) (hc : 0 < c) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hlarge : t + L ≤ Q)
    (hB2 : B ^ 2 ≤ 2 * c * L * (t + Q) + (c * L) ^ 2) :
    B ≤ Q / (c0 + 1) + 4 * c * (c0 + 1) * L := by
  have hA : 0 < c0 + 1 := by linarith
  have hcase : 2 * c * L * (t + Q) + (c * L) ^ 2 ≤
      4 * c * L * Q + (c * L) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show t + Q ≤ 2 * Q by linarith)
      (show 0 ≤ 2 * c * L by positivity)
    nlinarith
  have hB2' : B ^ 2 ≤ 4 * c * L * Q + (c * L) ^ 2 := hB2.trans hcase
  by_contra! hlt
  let R := Q / (c0 + 1) + 4 * c * (c0 + 1) * L
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hsquare : R ^ 2 < B ^ 2 := (sq_lt_sq₀ hR0 hB).2 hlt
  have hRexpand : R ^ 2 = (Q / (c0 + 1)) ^ 2 + 8 * c * L * Q +
      (4 * c * (c0 + 1) * L) ^ 2 := by
    dsimp [R]
    field_simp [ne_of_gt hA]
    ring
  have hcL_le : c * L ≤ 4 * c * (c0 + 1) * L := by
    have hfactor : 0 ≤ 4 * (c0 + 1) - 1 := by linarith
    have := mul_nonneg (mul_nonneg hc.le hL) hfactor
    nlinarith
  have hsqle : (c * L) ^ 2 ≤ (4 * c * (c0 + 1) * L) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hcL_le
  have hRlower : 4 * c * L * Q + (c * L) ^ 2 ≤ R ^ 2 := by
    rw [hRexpand]
    nlinarith [sq_nonneg (Q / (c0 + 1)), mul_nonneg (mul_nonneg hc.le hL) hQ]
  exact (not_lt_of_ge (hB2'.trans hRlower)) hsquare

/-- **Scalar global-energy bootstrap.**  The hypotheses are exactly the basic
energy inequality and the squared-height self-bound. -/
theorem energy_and_height_of_self_bounds {t L Q B c0 c : ℝ}
    (ht : 1 ≤ t) (hL1 : 1 ≤ L) (hLt : L ≤ t)
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hc0 : 0 < c0) (hc : 0 < c)
    (hQbasic : Q ≤ c0 * (t + L + B))
    (hB2 : B ^ 2 ≤ c * L * (t + Q + B)) :
    Q ≤ scalarEnergyBound c0 c * t ∧
      B ^ 2 ≤ scalarHeightBound c0 c * L * t := by
  have hL : 0 ≤ L := by linarith
  have hB2' : B ^ 2 ≤ 2 * c * L * (t + Q) + (c * L) ^ 2 := by
    nlinarith [sq_nonneg (B - c * L)]
  have hK0 : 0 < scalarEnergyBound c0 c := by
    unfold scalarEnergyBound
    positivity
  have hQK : Q ≤ scalarEnergyBound c0 c * t := by
    by_cases hsmall : Q ≤ 2 * t
    · have hK2 : 2 ≤ scalarEnergyBound c0 c := by
        unfold scalarEnergyBound
        have h1 : 0 ≤ 2 * c0 * (c0 + 1) := by positivity
        have h2 : 0 ≤ 4 * c0 * c * (c0 + 1) ^ 2 := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hK2 (by linarith : 0 ≤ t)
      exact hsmall.trans (by nlinarith)
    · have hlarge : t + L ≤ Q := by linarith
      have hBlin := height_le_of_large_energy hc0 hc hL hQ hB hlarge hB2'
      have hmul := mul_le_mul_of_nonneg_left hBlin hc0.le
      have hQ' : Q ≤ c0 * (t + L) + c0 * (Q / (c0 + 1)) +
          4 * c0 * c * (c0 + 1) * L := by
        nlinarith
      have hA : 0 < c0 + 1 := by linarith
      have hfrac : Q - c0 * (Q / (c0 + 1)) = Q / (c0 + 1) := by
        field_simp [ne_of_gt hA]
        ring
      have hdiv : Q / (c0 + 1) ≤ c0 * (t + L) + 4 * c0 * c * (c0 + 1) * L := by
        have hdiff : Q - c0 * (Q / (c0 + 1)) ≤
            c0 * (t + L) + 4 * c0 * c * (c0 + 1) * L := by
          nlinarith [hQ']
        rw [hfrac] at hdiff
        exact hdiff
      have hmulA := (div_le_iff₀ hA).mp hdiv
      have hcoef : 0 ≤ c0 * (c0 + 1) + 4 * c0 * c * (c0 + 1) ^ 2 := by positivity
      have hmulL := mul_le_mul_of_nonneg_left hLt hcoef
      have hmain : Q ≤ (2 * c0 * (c0 + 1) + 4 * c0 * c * (c0 + 1) ^ 2) * t := by
        nlinarith
      exact hmain.trans (by
        unfold scalarEnergyBound
        nlinarith [sq_nonneg (c0 + 1)])
  have hQmul := mul_le_mul_of_nonneg_left hQK (show 0 ≤ 2 * c * L by positivity)
  have hLmul := mul_le_mul_of_nonneg_left hLt (show 0 ≤ c ^ 2 * L by positivity)
  refine ⟨hQK, ?_⟩
  unfold scalarHeightBound
  nlinarith

end LargestTypicalDegrees
