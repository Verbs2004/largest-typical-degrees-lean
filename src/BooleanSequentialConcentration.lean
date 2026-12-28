/-
Direct n-step Gaussian concentration from Boolean sequential covering.
-/
import BooleanSequentialCover

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase10

local instance booleanConcentrationMeasurableSpaceConfig (n : ℕ) :
    MeasurableSpace (BoolConfig n) := ⊤

local instance booleanConcentrationDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (BoolConfig n) := ⟨fun _ => by trivial⟩

local instance booleanConcentrationStandardBorelSpace (n : ℕ) :
    StandardBorelSpace (BoolConfig n) := standardBorelSpace_of_discreteMeasurableSpace

lemma boolPrefixFiltration_zero (n : ℕ) : boolPrefixFiltration n 0 = ⊥ := by
  let z : BoolPrefix n 0 := fun j => (Nat.not_lt_zero _ j.property).elim
  have hp : boolPrefix n 0 = fun _ => z := by
    funext a j
    exact (Nat.not_lt_zero _ j.property).elim
  change MeasurableSpace.comap (boolPrefix n 0) ⊤ = ⊥
  rw [hp]
  exact MeasurableSpace.comap_const z

lemma boolPrefixFiltration_card (n : ℕ) : boolPrefixFiltration n n = ⊤ :=
  boolPrefix_comap_eq_top_of_le (le_refl n)

/-- **Sequential-cover concentration.**  This is the full n-coordinate step
version, not the sharper rank-k sampling theorem. -/
theorem measureReal_abs_sub_mean_le_exp_of_booleanSequentialCover {n : ℕ}
    (p : PMF (BoolConfig n)) (hSCP : BooleanSequentialCover p)
    {f : BoolConfig n → ℝ}
    (hfLip : ∀ a b, BoolOneStep a b → |f a - f b| ≤ 1)
    {B : ℝ} (hB : ∀ a, |f a| ≤ B) {ε : ℝ} (hε : 0 ≤ ε) :
    p.toMeasure.real {a | ε ≤ |f a - ∫ b, f b ∂p.toMeasure|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * n)) := by
  let ℱ := boolPrefixFiltration n
  let μ := p.toMeasure
  let m := ∫ b, f b ∂μ
  have hcover : OneStepConditionalCover μ ℱ f 2 :=
    oneStepConditionalCover_of_booleanSequentialCover p hSCP hfLip
  have hinitial : μ[f | ℱ 0] =ᵐ[μ] fun _ => m := by
    dsimp [ℱ]
    rw [boolPrefixFiltration_zero, condExp_bot]
  have hfmeas : Measurable f := measurable_of_finite f
  have hterminal : μ[f | ℱ n] =ᵐ[μ] f := by
    dsimp [ℱ]
    rw [boolPrefixFiltration_card]
    exact Filter.Eventually.of_forall (congrFun
      (condExp_of_stronglyMeasurable (μ := μ) le_top
        hfmeas.stronglyMeasurable Integrable.of_finite))
  exact LargestTypicalDegrees.Concentration.measureReal_abs_condExp_terminal_sub_initial_le_exp_of_cover_two
    hfmeas hB hcover n m hinitial hterminal hε

end LargestTypicalDegrees.Concentration.Phase10
