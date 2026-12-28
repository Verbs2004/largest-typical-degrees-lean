import IncreasingSubsequence

/-!
# Uniform-permutation measure form of the LIS union bound
-/

open scoped BigOperators ENNReal
open Function MeasureTheory

namespace LargestTypicalDegrees.SideLength

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The uniform probability mass function on permutations of `Fin n`. -/
noncomputable def uniformPermutationPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.uniformOfFintype _

/-- The uniform LIS event has real probability exactly the bad-permutation
count divided by `n!`. -/
theorem uniformPermutation_bad_real (n k : ℕ) :
    (letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤;
      (uniformPermutationPMF n).toMeasure.real
        {σ | HasIncreasingSubsequence σ k}) =
      (Fintype.card (HasIncreasingSubsequence.Bad n k) : ℝ) / Nat.factorial n := by
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hs : MeasurableSet {σ : Equiv.Perm (Fin n) | HasIncreasingSubsequence σ k} := trivial
  rw [Measure.real_def]
  simp only [uniformPermutationPMF]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hs]
  have hcard : ({σ : Equiv.Perm (Fin n) | HasIncreasingSubsequence σ k} :
      Finset (Equiv.Perm (Fin n))).card =
        Fintype.card (HasIncreasingSubsequence.Bad n k) := by
    exact (Fintype.card_subtype (fun σ : Equiv.Perm (Fin n) =>
      HasIncreasingSubsequence σ k)).symm
  simp [Fintype.card_perm]
  rw [hcard]

/-- Sharp exponential LIS tail bound for the actual uniform permutation
measure. -/
theorem uniformPermutation_bad_real_le_exponential {n k : ℕ} (hk : k ≤ n) :
    (letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤;
      (uniformPermutationPMF n).toMeasure.real
        {σ | HasIncreasingSubsequence σ k}) ≤
      (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
  rw [uniformPermutation_bad_real]
  exact HasIncreasingSubsequence.uniform_bad_le_exponential hk

end

end LargestTypicalDegrees.SideLength
