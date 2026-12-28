/-
A global adjacent-Lipschitz extension of rank-conditional means and its
concentration under an explicit adjacent-rank covering hypothesis.
-/
import RankSupport

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite set of ranks having positive mass. -/
noncomputable def rankSupport (p : PMF (Finset ι)) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card ι + 1)).filter (HasRankMass p)

lemma mem_rankSupport_iff (p : PMF (Finset ι)) (k : ℕ) :
    k ∈ rankSupport p ↔ HasRankMass p k := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hk
    have hkbound : k < Fintype.card ι + 1 := by
      obtain ⟨S, rfl, hS⟩ := hk
      exact Nat.lt_succ_of_le (Finset.card_le_univ S)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkbound, hk⟩

lemma rankSupport_nonempty (p : PMF (Finset ι)) : (rankSupport p).Nonempty := by
  obtain ⟨S, hS⟩ := p.support_nonempty
  exact ⟨S.card, (mem_rankSupport_iff p S.card).mpr ⟨S, rfl, hS⟩⟩

/-- First positive rank. -/
noncomputable def minRank (p : PMF (Finset ι)) : ℕ :=
  (rankSupport p).min' (rankSupport_nonempty p)

/-- Last positive rank. -/
noncomputable def maxRank (p : PMF (Finset ι)) : ℕ :=
  (rankSupport p).max' (rankSupport_nonempty p)

lemma minRank_hasRankMass (p : PMF (Finset ι)) : HasRankMass p (minRank p) :=
  (mem_rankSupport_iff _ _).mp (Finset.min'_mem _ _)

lemma maxRank_hasRankMass (p : PMF (Finset ι)) : HasRankMass p (maxRank p) :=
  (mem_rankSupport_iff _ _).mp (Finset.max'_mem _ _)

lemma minRank_le_of_hasRankMass {p : PMF (Finset ι)} {k : ℕ}
    (hk : HasRankMass p k) : minRank p ≤ k :=
  Finset.min'_le _ k ((mem_rankSupport_iff _ _).mpr hk)

lemma le_maxRank_of_hasRankMass {p : PMF (Finset ι)} {k : ℕ}
    (hk : HasRankMass p k) : k ≤ maxRank p :=
  Finset.le_max' _ k ((mem_rankSupport_iff _ _).mpr hk)

lemma minRank_le_maxRank (p : PMF (Finset ι)) : minRank p ≤ maxRank p :=
  minRank_le_of_hasRankMass (maxRank_hasRankMass p)

/-- Clamp a natural rank to the positive-rank interval. -/
noncomputable def clampRank (p : PMF (Finset ι)) (k : ℕ) : ℕ :=
  min (maxRank p) (max (minRank p) k)

lemma clampRank_hasRankMass {p : PMF (Finset ι)}
    (hcontig : RankSupportContiguous p) (k : ℕ) : HasRankMass p (clampRank p k) := by
  by_cases hlow : k < minRank p
  · have hk : clampRank p k = minRank p := by
      unfold clampRank
      rw [max_eq_left hlow.le]
      exact min_eq_right (minRank_le_maxRank p)
    rw [hk]
    exact minRank_hasRankMass p
  · have hlow' : minRank p ≤ k := Nat.le_of_not_gt hlow
    by_cases hhigh : maxRank p ≤ k
    · have hk : clampRank p k = maxRank p := by
        unfold clampRank
        rw [max_eq_right hlow', min_eq_left hhigh]
      rw [hk]
      exact maxRank_hasRankMass p
    · have hhigh' : k ≤ maxRank p := Nat.le_of_not_ge hhigh
      have hk : clampRank p k = k := by
        simp [clampRank, max_eq_right hlow', min_eq_right hhigh']
      rw [hk]
      exact hcontig (minRank p) k (maxRank p) (minRank_hasRankMass p)
        (maxRank_hasRankMass p) hlow' hhigh'

lemma clampRank_eq_of_hasRankMass {p : PMF (Finset ι)} {k : ℕ}
    (hk : HasRankMass p k) : clampRank p k = k := by
  simp [clampRank, max_eq_right (minRank_le_of_hasRankMass hk),
    min_eq_right (le_maxRank_of_hasRankMass hk)]

/-- Extend a function on positive ranks by clamping to the support interval. -/
noncomputable def extendRankFunction (p : PMF (Finset ι)) (φ : ℕ → ℝ) (k : ℕ) : ℝ :=
  φ (clampRank p k)

lemma extendRankFunction_eq_of_hasRankMass {p : PMF (Finset ι)} {φ : ℕ → ℝ}
    {k : ℕ} (hk : HasRankMass p k) : extendRankFunction p φ k = φ k := by
  simp [extendRankFunction, clampRank_eq_of_hasRankMass hk]

/-- On contiguous support, adjacent Lipschitz inequalities on positive ranks
extend to every natural rank. -/
theorem abs_extendRankFunction_succ_sub_le {p : PMF (Finset ι)}
    (hcontig : RankSupportContiguous p) (φ : ℕ → ℝ)
    (hφ : ∀ k, HasRankMass p (k + 1) → HasRankMass p k → |φ (k + 1) - φ k| ≤ 1)
    (k : ℕ) :
    |extendRankFunction p φ (k + 1) - extendRankFunction p φ k| ≤ 1 := by
  by_cases hlow : k < minRank p
  · have hk1 : k + 1 ≤ minRank p := hlow
    have hmax : max (minRank p) k = minRank p := max_eq_left hlow.le
    have hmax1 : max (minRank p) (k + 1) = minRank p := max_eq_left hk1
    have hc0 : clampRank p k = minRank p := by
      unfold clampRank
      rw [hmax]
      exact min_eq_right (minRank_le_maxRank p)
    have hc1 : clampRank p (k + 1) = minRank p := by
      unfold clampRank
      rw [hmax1]
      exact min_eq_right (minRank_le_maxRank p)
    simp [extendRankFunction, hc0, hc1]
  · have hlow' : minRank p ≤ k := Nat.le_of_not_gt hlow
    by_cases hhigh : maxRank p ≤ k
    · have hmax : max (minRank p) k = k := max_eq_right hlow'
      have hmax1 : max (minRank p) (k + 1) = k + 1 :=
        max_eq_right (hlow'.trans (Nat.le_succ k))
      have hc0 : clampRank p k = maxRank p := by
        unfold clampRank
        rw [hmax, min_eq_left hhigh]
      have hc1 : clampRank p (k + 1) = maxRank p := by
        unfold clampRank
        rw [hmax1, min_eq_left (hhigh.trans (Nat.le_succ k))]
      simp [extendRankFunction, hc0, hc1]
    · have hhigh' : k < maxRank p := Nat.lt_of_not_ge hhigh
      have hk1max : k + 1 ≤ maxRank p := hhigh'
      have hk0 : HasRankMass p k := hcontig (minRank p) k (maxRank p)
        (minRank_hasRankMass p) (maxRank_hasRankMass p) hlow' hhigh'.le
      have hk1 : HasRankMass p (k + 1) := hcontig (minRank p) (k + 1) (maxRank p)
        (minRank_hasRankMass p) (maxRank_hasRankMass p)
        (hlow'.trans (Nat.le_succ k)) hk1max
      have hc0 := clampRank_eq_of_hasRankMass hk0
      have hc1 := clampRank_eq_of_hasRankMass hk1
      simp only [extendRankFunction, hc0, hc1]
      exact hφ k hk1 hk0

/-- Global extension of the actual rank-conditional configuration means. -/
noncomputable def extendedRankConditionalMean (p : PMF (Finset ι)) (f : Finset ι → ℝ)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)] (k : ℕ) : ℝ :=
  extendRankFunction p (rankConditionalMean p f) k

lemma extendedRankConditionalMean_eq_of_hasRankMass {p : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (f : Finset ι → ℝ) {k : ℕ} (hk : HasRankMass p k) :
    extendedRankConditionalMean p f k = rankConditionalMean p f k :=
  extendRankFunction_eq_of_hasRankMass hk

/-- Covering plus contiguous support gives a globally adjacent-Lipschitz
conditional-rank mean. -/
theorem abs_extendedRankConditionalMean_succ_sub_le {p : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (hcontig : RankSupportContiguous p) (hcover : AdjacentRankCover p)
    (f : Finset ι → ℝ) (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) (k : ℕ) :
    |extendedRankConditionalMean p f (k + 1) - extendedRankConditionalMean p f k| ≤ 1 := by
  apply abs_extendRankFunction_succ_sub_le hcontig
  intro j hj1 hj0
  exact abs_rankConditionalMean_succ_sub_le_of_cover hcover f hf j hj1 hj0

/-- **Conditional-rank mean MGF concentration.**  Strong Rayleigh supplies
both the Poisson-binomial count law and contiguous support; the adjacent-rank
cover is retained as an explicit, genuine hypothesis. -/
theorem mgf_extendedRankConditionalMean_le {p : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (extendedRankConditionalMean p f) (totalCountPMF p).toMeasure t ≤
      Real.exp (t * (∫ k, extendedRankConditionalMean p f k ∂
        (totalCountPMF p).toMeasure) + totalCountMean p * poissonExpKernel t) := by
  exact mgf_rank_totalCountPMF_le hSR _
    (abs_extendedRankConditionalMean_succ_sub_le
      (rankSupportContiguous_of_strongRayleigh hSR) hcover f hf) ht

/-- Explicit Bernstein tail for the extended conditional-rank mean. -/
theorem measureReal_extendedRankConditionalMean_ge_le_bernstein
    {p : PMF (Finset ι)} [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {k | ε ≤ extendedRankConditionalMean p f k -
      (∫ j, extendedRankConditionalMean p f j ∂(totalCountPMF p).toMeasure)} ≤
    Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  exact measureReal_rank_totalCountPMF_ge_le_bernstein hSR _
    (abs_extendedRankConditionalMean_succ_sub_le
      (rankSupportContiguous_of_strongRayleigh hSR) hcover f hf) hμ hε

end LargestTypicalDegrees.Concentration.Phase7
