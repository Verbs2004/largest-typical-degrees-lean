/-
Rank polynomials and the literal normalized adjacent-rank mixture.
-/
import StableScaling
import RankCovering

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The homogeneous rank-`k` part of a configuration polynomial. -/
noncomputable def rankConfigurationPolynomial (p : PMF (Finset ι)) (k : ℕ) :
    MvPolynomial ι ℝ :=
  ∑ S : Finset ι, if S.card = k then
    MvPolynomial.C (configurationWeight p S) * ∏ i ∈ S, MvPolynomial.X i else 0

/-- Total mass of the rank-`k` stratum. -/
noncomputable def rankMass (p : PMF (Finset ι)) (k : ℕ) : ℝ :=
  ∑ S : Finset ι, if S.card = k then configurationWeight p S else 0

@[simp] lemma eval_rankConfigurationPolynomial (p : PMF (Finset ι)) (k : ℕ)
    (z : ι → ℝ) :
    MvPolynomial.eval z (rankConfigurationPolynomial p k) =
      ∑ S : Finset ι, if S.card = k then
        configurationWeight p S * ∏ i ∈ S, z i else 0 := by
  unfold rankConfigurationPolynomial
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hcard : S.card = k <;> simp [hcard]

@[simp] lemma eval₂_rankConfigurationPolynomial (p : PMF (Finset ι)) (k : ℕ)
    (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (rankConfigurationPolynomial p k) =
      ∑ S : Finset ι, if S.card = k then
        (configurationWeight p S : ℂ) * ∏ i ∈ S, z i else 0 := by
  unfold rankConfigurationPolynomial
  rw [MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hcard : S.card = k <;> simp [hcard]

@[simp] lemma eval_one_rankConfigurationPolynomial (p : PMF (Finset ι)) (k : ℕ) :
    MvPolynomial.eval (fun _ => 1) (rankConfigurationPolynomial p k) = rankMass p k := by
  simp [rankMass]

lemma rankMass_nonneg (p : PMF (Finset ι)) (k : ℕ) : 0 ≤ rankMass p k := by
  unfold rankMass
  apply Finset.sum_nonneg
  intro S hS
  by_cases hcard : S.card = k
  · simp [hcard, configurationWeight_nonneg]
  · simp [hcard]

lemma rankMass_pos {p : PMF (Finset ι)} {k : ℕ} (hk : HasRankMass p k) :
    0 < rankMass p k := by
  obtain ⟨S, hcard, hS⟩ := hk
  unfold rankMass
  apply Finset.sum_pos'
  · intro T hT
    by_cases hcardT : T.card = k
    · simp [hcardT, configurationWeight_nonneg]
    · simp [hcardT]
  · refine ⟨S, Finset.mem_univ S, ?_⟩
    simp only [hcard, if_true]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff p S).mp hS) (p.apply_ne_top S)

/-- A rank polynomial with the auxiliary mixture variable adjoined. -/
noncomputable def rankPolynomialOn (p : PMF (Finset ι)) (k : ℕ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename Option.some (rankConfigurationPolynomial p k)

/-- The actual rank-conditional generating polynomial, normalized by its
positive rank mass. -/
noncomputable def normalizedRankPolynomialOn (p : PMF (Finset ι)) (k : ℕ)
    (hk : HasRankMass p k) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.C (rankMass p k)⁻¹ * rankPolynomialOn p k

/-- `y * E_k / mass_k + E_(k+1) / mass_(k+1)`.  This is the successor-indexed
form of the normalized adjacent-rank mixture in BBL Theorem 4.19. -/
noncomputable def normalizedAdjacentRankMixture (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.X none * normalizedRankPolynomialOn p k hk0 +
    normalizedRankPolynomialOn p (k + 1) hk1

/-- The positively weighted two-rank polynomial appearing in BBL Lemma 4.16. -/
noncomputable def weightedAdjacentRankMixture (p : PMF (Finset ι)) (k : ℕ)
    (c0 c1 : ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.X none * (MvPolynomial.C c0 * rankPolynomialOn p k) +
    MvPolynomial.C c1 * rankPolynomialOn p (k + 1)

@[simp] lemma scaleNone_X_some {α : Type*} (c : ℝ) (i : α) :
    scaleNone c (MvPolynomial.X (some i) : MvPolynomial (Option α) ℝ) =
      MvPolynomial.X (some i) := by
  simp [scaleNone, scaleVariables]

@[simp] lemma scaleNone_rename_some {α : Type*} (c : ℝ) (f : MvPolynomial α ℝ) :
    scaleNone c (MvPolynomial.rename Option.some f) = MvPolynomial.rename Option.some f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scaleNone, scaleVariables]
  | add p q hp hq =>
      calc
        scaleNone c (MvPolynomial.rename Option.some (p + q)) =
            scaleNone c (MvPolynomial.rename Option.some p) +
              scaleNone c (MvPolynomial.rename Option.some q) := by
                simp [scaleNone, scaleVariables]
        _ = _ := by simp [hp, hq]
  | mul_X p i hp =>
      calc
        scaleNone c (MvPolynomial.rename Option.some (p * MvPolynomial.X i)) =
            scaleNone c (MvPolynomial.rename Option.some p) *
              scaleNone c (MvPolynomial.X (Option.some i)) := by
                simp [scaleNone, scaleVariables]
        _ = _ := by simp [hp, scaleNone_X_some]

@[simp] lemma scaleNone_rankPolynomialOn (p : PMF (Finset ι)) (k : ℕ) (c : ℝ) :
    scaleNone c (rankPolynomialOn p k) = rankPolynomialOn p k := by
  exact scaleNone_rename_some c (rankConfigurationPolynomial p k)

@[simp] lemma scaleNone_add {α : Type*} (c : ℝ) (f g : MvPolynomial (Option α) ℝ) :
    scaleNone c (f + g) = scaleNone c f + scaleNone c g := by
  simp [scaleNone, scaleVariables]

@[simp] lemma scaleNone_mul {α : Type*} (c : ℝ) (f g : MvPolynomial (Option α) ℝ) :
    scaleNone c (f * g) = scaleNone c f * scaleNone c g := by
  simp [scaleNone, scaleVariables]

@[simp] lemma scaleNone_X_none {α : Type*} (c : ℝ) :
    scaleNone c (MvPolynomial.X none : MvPolynomial (Option α) ℝ) =
      MvPolynomial.C c * MvPolynomial.X none := by
  simp [scaleNone, scaleVariables]

@[simp] lemma scaleNone_C {α : Type*} (c a : ℝ) :
    scaleNone c (MvPolynomial.C a : MvPolynomial (Option α) ℝ) = MvPolynomial.C a := by
  simp [scaleNone, scaleVariables]

/-- Positive normalization passes from the BBL weighted mixture to the actual
rank-conditional mixture. -/
theorem strongRayleighRealPolynomial_normalizedAdjacentRankMixture_of_weighted
    {p : PMF (Finset ι)} {k : ℕ} {c0 c1 : ℝ}
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k)
    (hc0 : 0 < c0) (hc1 : 0 < c1)
    (h : StrongRayleighRealPolynomial (weightedAdjacentRankMixture p k c0 c1)) :
    StrongRayleighRealPolynomial (normalizedAdjacentRankMixture p k hk1 hk0) := by
  let a0 := (rankMass p k)⁻¹
  let a1 := (rankMass p (k + 1))⁻¹
  let s := a1 / c1
  let t := (a0 * c1) / (a1 * c0)
  have ha0 : 0 < a0 := inv_pos.mpr (rankMass_pos hk0)
  have ha1 : 0 < a1 := inv_pos.mpr (rankMass_pos hk1)
  have hs : 0 < s := div_pos ha1 hc1
  have ht : 0 < t := div_pos (mul_pos ha0 hc1) (mul_pos ha1 hc0)
  have hscaled := strongRayleighRealPolynomial_scaleNone h ht
  have hmain := strongRayleighRealPolynomial_C_mul hscaled (ne_of_gt hs)
  have hc0' : c0 ≠ 0 := ne_of_gt hc0
  have hc1' : c1 ≠ 0 := ne_of_gt hc1
  have ha0' : a0 ≠ 0 := ne_of_gt ha0
  have ha1' : a1 ≠ 0 := ne_of_gt ha1
  have hsc0 : s * t * c0 = a0 := by
    dsimp [s, t]
    field_simp
  have hsc1 : s * c1 = a1 := by
    dsimp [s]
    field_simp
  have hsc0p : MvPolynomial.C s * (MvPolynomial.C t *
      (MvPolynomial.C c0 * rankPolynomialOn p k)) =
      MvPolynomial.C a0 * rankPolynomialOn p k := by
    calc
      MvPolynomial.C s * (MvPolynomial.C t * (MvPolynomial.C c0 * rankPolynomialOn p k)) =
          MvPolynomial.C (s * t * c0) * rankPolynomialOn p k := by
            simp only [MvPolynomial.C_mul]
            ring
      _ = _ := by rw [hsc0]
  have hsc1p : MvPolynomial.C s * (MvPolynomial.C c1 * rankPolynomialOn p (k + 1)) =
      MvPolynomial.C a1 * rankPolynomialOn p (k + 1) := by
    calc
      MvPolynomial.C s * (MvPolynomial.C c1 * rankPolynomialOn p (k + 1)) =
          MvPolynomial.C (s * c1) * rankPolynomialOn p (k + 1) := by
            simp only [MvPolynomial.C_mul]
            ring
      _ = _ := by rw [hsc1]
  have heq : normalizedAdjacentRankMixture p k hk1 hk0 =
      MvPolynomial.C s * scaleNone t (weightedAdjacentRankMixture p k c0 c1) := by
    calc
      normalizedAdjacentRankMixture p k hk1 hk0 =
          MvPolynomial.X none * (MvPolynomial.C a0 * rankPolynomialOn p k) +
            MvPolynomial.C a1 * rankPolynomialOn p (k + 1) := rfl
      _ = MvPolynomial.X none * (MvPolynomial.C s * (MvPolynomial.C t *
            (MvPolynomial.C c0 * rankPolynomialOn p k))) +
          MvPolynomial.C s * (MvPolynomial.C c1 * rankPolynomialOn p (k + 1)) := by
            rw [hsc0p, hsc1p]
      _ = _ := by
        simp only [weightedAdjacentRankMixture, scaleNone_add, scaleNone_mul,
          scaleNone_rankPolynomialOn, scaleNone_X_none, scaleNone_C]
        ring
  rw [heq]
  exact hmain

end LargestTypicalDegrees.Concentration.Phase7
