/-
Rank-moment input for the actual Poissonized Plancherel Maya energy.
-/
import PlancherelEnergySecondMoment

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instAllYoungDiagramsMeasurableSpace : MeasurableSpace AllYoungDiagrams := ⊤
local instance instAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The explicit rank PMF has exactly the ordinary Poisson measure. -/
theorem poissonRankPMF_toMeasure (r : ℝ≥0) :
    (poissonRankPMF r).toMeasure = ProbabilityTheory.poissonMeasure r := by
  apply Measure.ext_of_singleton
  intro n
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    poissonRankPMF_apply, ProbabilityTheory.poissonMeasure_singleton]
  rfl

/-- The rank marginal of the actual Poissonized Plancherel law is Poisson,
with no determinantal identification needed. -/
theorem map_rank_poissonizedPlancherel_toMeasure (r : ℝ≥0) :
    Measure.map Sigma.fst (poissonizedPlancherelPMF r).toMeasure =
      ProbabilityTheory.poissonMeasure r := by
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete,
    map_fst_poissonizedPlancherelPMF, poissonRankPMF_toMeasure]

/-- Second rank moment under the actual Poissonized Plancherel law. -/
theorem integral_rank_sq_poissonizedPlancherel (r : ℝ≥0) :
    (∫ Λ, (Λ.1 : ℝ) ^ 2 ∂(poissonizedPlancherelPMF r).toMeasure) =
      (r : ℝ) ^ 2 + (r : ℝ) := by
  calc
    (∫ Λ, (Λ.1 : ℝ) ^ 2 ∂(poissonizedPlancherelPMF r).toMeasure) =
        ∫ n, (n : ℝ) ^ 2 ∂Measure.map Sigma.fst
          (poissonizedPlancherelPMF r).toMeasure :=
      (integral_map_of_stronglyMeasurable
        (μ := (poissonizedPlancherelPMF r).toMeasure) («φ» := Sigma.fst)
        (f := fun n : ℕ => (n : ℝ) ^ 2) Measurable.of_discrete
        StronglyMeasurable.of_discrete).symm
    _ = ∫ n, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r := by
      rw [map_rank_poissonizedPlancherel_toMeasure]
    _ = (r : ℝ) ^ 2 + (r : ℝ) := integral_natCast_sq_poissonMeasure r

/-- Fourth rank moment under the actual Poissonized Plancherel law. -/
theorem integral_rank_pow_four_poissonizedPlancherel (r : ℝ≥0) :
    (∫ Λ, (Λ.1 : ℝ) ^ 4 ∂(poissonizedPlancherelPMF r).toMeasure) =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) := by
  calc
    (∫ Λ, (Λ.1 : ℝ) ^ 4 ∂(poissonizedPlancherelPMF r).toMeasure) =
        ∫ n, (n : ℝ) ^ 4 ∂Measure.map Sigma.fst
          (poissonizedPlancherelPMF r).toMeasure :=
      (integral_map_of_stronglyMeasurable
        (μ := (poissonizedPlancherelPMF r).toMeasure) («φ» := Sigma.fst)
        (f := fun n : ℕ => (n : ℝ) ^ 4) Measurable.of_discrete
        StronglyMeasurable.of_discrete).symm
    _ = ∫ n, (n : ℝ) ^ 4 ∂ProbabilityTheory.poissonMeasure r := by
      rw [map_rank_poissonizedPlancherel_toMeasure]
    _ = (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) :=
      integral_natCast_pow_four_poissonMeasure r

lemma integrable_rank_sq_poissonizedPlancherel (r : ℝ≥0) :
    Integrable (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ) ^ 2)
      (poissonizedPlancherelPMF r).toMeasure := by
  change Integrable ((fun n : ℕ => (n : ℝ) ^ 2) ∘ Sigma.fst)
    (poissonizedPlancherelPMF r).toMeasure
  apply (integrable_map_measure AEStronglyMeasurable.of_discrete
    Measurable.of_discrete.aemeasurable).mp
  rw [map_rank_poissonizedPlancherel_toMeasure]
  exact integrable_natCast_sq_poissonMeasure r

lemma integrable_rank_pow_four_poissonizedPlancherel (r : ℝ≥0) :
    Integrable (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ) ^ 4)
      (poissonizedPlancherelPMF r).toMeasure := by
  change Integrable ((fun n : ℕ => (n : ℝ) ^ 4) ∘ Sigma.fst)
    (poissonizedPlancherelPMF r).toMeasure
  apply (integrable_map_measure AEStronglyMeasurable.of_discrete
    Measurable.of_discrete.aemeasurable).mp
  rw [map_rank_poissonizedPlancherel_toMeasure]
  exact integrable_natCast_pow_four_poissonMeasure r

/-- Linear-logarithmic comparison at the Poisson scale. -/
lemma log_two_mul_rank_add_one_le (t : ℝ) (n : ℕ) :
    Real.log (2 * ((n : ℝ) + 1)) ≤
      Real.log (2 * (t ^ 2 + 1)) + (n : ℝ) / (t ^ 2 + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hratio := Real.log_le_sub_one_of_pos (div_pos hn ha)
  rw [Real.log_div hn.ne' ha.ne'] at hratio
  have hsmall : ((n : ℝ) + 1) / (t ^ 2 + 1) - 1 ≤
      (n : ℝ) / (t ^ 2 + 1) := by
    rw [show ((n : ℝ) + 1) / (t ^ 2 + 1) - 1 =
      ((n : ℝ) - t ^ 2) / (t ^ 2 + 1) by field_simp [ha.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) ha.le
  have hlog : Real.log ((n : ℝ) + 1) ≤
      Real.log (t ^ 2 + 1) + (n : ℝ) / (t ^ 2 + 1) := by linarith
  calc
    Real.log (2 * ((n : ℝ) + 1)) = Real.log 2 + Real.log ((n : ℝ) + 1) :=
      Real.log_mul (by norm_num) hn.ne'
    _ ≤ Real.log 2 + (Real.log (t ^ 2 + 1) + (n : ℝ) / (t ^ 2 + 1)) :=
      add_le_add (le_refl (Real.log 2)) hlog
    _ = Real.log (2 * (t ^ 2 + 1)) + (n : ℝ) / (t ^ 2 + 1) := by
      rw [Real.log_mul (by norm_num) ha.ne']
      ring

/-- The polynomial majorant whose second and fourth rank moments are enough
for the energy second-moment estimate. -/
noncomputable def paperEnergySecondMomentMajorant (t : ℝ) (Λ : AllYoungDiagrams) : ℝ :=
  3 * (t ^ 4 +
    4 * (|Real.log t| + Real.log (2 * (t ^ 2 + 1))) ^ 2 * (Λ.1 : ℝ) ^ 2 +
    (4 / (t ^ 2 + 1) ^ 2) * (Λ.1 : ℝ) ^ 4)

lemma paperEnergyMajorant_nonneg (t : ℝ) (Λ : AllYoungDiagrams) :
    0 ≤ t ^ 2 +
      2 * (Λ.1 : ℝ) * (|Real.log t| + Real.log (2 * (t ^ 2 + 1))) +
      (2 / (t ^ 2 + 1)) * (Λ.1 : ℝ) ^ 2 := by
  have hlog : 0 ≤ Real.log (2 * (t ^ 2 + 1)) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg t]
  positivity

/-- The actual energy is bounded by the rank polynomial, uniformly in rank. -/
theorem abs_rankedPaperMayaEnergy_le_majorant (t : ℝ) (Λ : AllYoungDiagrams) :
    |rankedPaperMayaEnergy t Λ| ≤ t ^ 2 +
      2 * (Λ.1 : ℝ) * (|Real.log t| + Real.log (2 * (t ^ 2 + 1))) +
      (2 / (t ^ 2 + 1)) * (Λ.1 : ℝ) ^ 2 := by
  have h := abs_paperMayaEnergy_le t Λ.2.1
  rw [Λ.2.2] at h
  have hlog := log_two_mul_rank_add_one_le t Λ.1
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ 2 * (Λ.1 : ℝ) by positivity)
  change |paperMayaEnergy t Λ.2.1| ≤ _
  calc
    |paperMayaEnergy t Λ.2.1| ≤ t ^ 2 + 2 * (Λ.1 : ℝ) * |Real.log t| +
        2 * (Λ.1 : ℝ) * Real.log ((2 * (Λ.1 + 1) : ℕ) : ℝ) := h
    _ = t ^ 2 + 2 * (Λ.1 : ℝ) * |Real.log t| +
        2 * (Λ.1 : ℝ) * Real.log (2 * ((Λ.1 : ℝ) + 1)) := by push_cast; rfl
    _ ≤ t ^ 2 + 2 * (Λ.1 : ℝ) * |Real.log t| +
        2 * (Λ.1 : ℝ) * (Real.log (2 * (t ^ 2 + 1)) +
          (Λ.1 : ℝ) / (t ^ 2 + 1)) := by linarith
    _ = t ^ 2 + 2 * (Λ.1 : ℝ) *
        (|Real.log t| + Real.log (2 * (t ^ 2 + 1))) +
        (2 / (t ^ 2 + 1)) * (Λ.1 : ℝ) ^ 2 := by ring

/-- Pointwise second-moment domination. -/
theorem rankedPaperMayaEnergy_sq_le_majorant (t : ℝ) (Λ : AllYoungDiagrams) :
    (rankedPaperMayaEnergy t Λ) ^ 2 ≤ paperEnergySecondMomentMajorant t Λ := by
  let A : ℝ := |Real.log t| + Real.log (2 * (t ^ 2 + 1))
  let N : ℝ := (Λ.1 : ℝ)
  let D : ℝ := t ^ 2 + 1
  have habs := abs_rankedPaperMayaEnergy_le_majorant t Λ
  have hnonneg := paperEnergyMajorant_nonneg t Λ
  have hsq : (rankedPaperMayaEnergy t Λ) ^ 2 ≤
      (t ^ 2 + 2 * N * A + (2 / D) * N ^ 2) ^ 2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg (rankedPaperMayaEnergy t Λ)) habs 2
    simpa only [sq_abs] using hp
  calc
    (rankedPaperMayaEnergy t Λ) ^ 2 ≤ (t ^ 2 + 2 * N * A + (2 / D) * N ^ 2) ^ 2 := hsq
    _ ≤ 3 * ((t ^ 2) ^ 2 + (2 * N * A) ^ 2 + ((2 / D) * N ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (t ^ 2 - 2 * N * A),
        sq_nonneg (t ^ 2 - (2 / D) * N ^ 2),
        sq_nonneg (2 * N * A - (2 / D) * N ^ 2)]
    _ = paperEnergySecondMomentMajorant t Λ := by
      dsimp [paperEnergySecondMomentMajorant, A, N, D]
      field_simp [show t ^ 2 + 1 ≠ 0 by positivity]
      ring

end LargestTypicalDegrees.PlancherelMaya
