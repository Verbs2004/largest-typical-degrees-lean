/-
From clipped-functional concentration to the actual Plancherel energy tail.

This is the probability/mean assembly only.  It uses the proved actual-energy
second moment and good-event mean-transfer theorem.  The good-event expansion,
clipped concentration, and leading-mean estimate remain separate explicit
inputs; no BOO, covering, or stationary-phase statement is supplied here.
-/
import PlancherelEntropyDePoissonization
import PlancherelEnergySecondMomentFinal

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instClippedTailAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instClippedTailAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The actual energy exceptional event at an arbitrary paper scale `t`. -/
noncomputable def paperEnergyBadAt (H t : ℝ) : Set AllYoungDiagrams :=
  {Λ | 2 * Real.sqrt t * Real.log (t + 2) ^ 3 <
    |rankedPaperMayaEnergy t Λ - H * t|}

/-- The clipped-functional concentration event at the paper's half window
`sqrt t * log(t+2)^3`, centred at the actual mean of the clipped functional. -/
noncomputable def clippedConcentrationBad (t : ℝ≥0) (F : AllYoungDiagrams → ℝ) :
    Set AllYoungDiagrams :=
  {Λ | Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 <
    |F Λ - ∫ x, F x ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure|}

/-- The square-root second-moment factor in the accepted actual-energy mean
transfer theorem, separated from its good-event expansion error `delta`. -/
noncomputable def energyMeanTransferError (t : ℝ≥0) (R c badMass : ℝ) : ℝ :=
  (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 +
    (R + |c|) ^ 2)) ^ (1 / 2 : ℝ) * badMass ^ (1 / 2 : ℝ)

@[simp] theorem rankedEnergyBad_eq_paperEnergyBadAt (H : ℝ) (n : ℕ) :
    rankedEnergyBad H n = paperEnergyBadAt H (Real.sqrt (n : ℝ)) := rfl

/-- **Actual mean-transfer and union-bound assembly.**  If the leading-mean
error, twice the good-event expansion error, and the actual second-moment
transfer error fit in the half-window, then clipped concentration and the
good-event probability bound imply the paper's full energy tail. -/
theorem measureReal_paperEnergyBadAt_le_of_clipped_concentration
    (t : ℝ≥0) (ht : 3 ≤ (t : ℝ)) (H c M p b R : ℝ)
    (F : AllYoungDiagrams → ℝ) (hF : ∀ Λ, |F Λ| ≤ R)
    (good : Set AllYoungDiagrams) (hgood : MeasurableSet good)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood_bound : ∀ Λ ∈ good,
      |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c)| ≤ δ)
    (hmean : |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - H * (t : ℝ)| ≤ M)
    (hconcentration :
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (clippedConcentrationBad t F) ≤ p)
    (hbad : (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real goodᶜ ≤ b)
    (hscale : M + 2 * δ + energyMeanTransferError t R c
        ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real goodᶜ) ≤
      Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (paperEnergyBadAt H (t : ℝ)) ≤
      p + b := by
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  let E : ℝ := ∫ Λ, F Λ ∂μ
  let W : ℝ := Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3
  let T : ℝ := energyMeanTransferError t R c (μ.real goodᶜ)
  have htransfer := abs_integral_rankedPaperMayaEnergy_sub_const_sub_le_of_good_event
    t ht F R hF c good hgood hδ hgood_bound
  change |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - H * (t : ℝ)| ≤ M at hmean
  change |( (∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - c) - E| ≤ δ + T at htransfer
  change μ.real goodᶜ ≤ b at hbad
  change μ.real (clippedConcentrationBad t F) ≤ p at hconcentration
  change M + 2 * δ + T ≤ W at hscale
  change μ.real (paperEnergyBadAt H (t : ℝ)) ≤ p + b
  have hmeanCenter : |E - (H * (t : ℝ) - c)| ≤ M + δ + T := by
    calc
      |E - (H * (t : ℝ) - c)| =
          |(E - ((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - c)) +
            ((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - H * (t : ℝ))| := by
        congr 1
        ring
      _ ≤ |E - ((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - c)| +
            |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - H * (t : ℝ)| :=
        abs_add_le _ _
      _ = |((∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - c) - E| +
            |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ ∂μ) - H * (t : ℝ)| := by
        rw [abs_sub_comm]
      _ ≤ (δ + T) + M := add_le_add htransfer hmean
      _ = M + δ + T := by ring
  have hsubset : paperEnergyBadAt H (t : ℝ) ⊆ goodᶜ ∪ clippedConcentrationBad t F := by
    intro Λ hΛ
    by_cases hg : Λ ∈ good
    · right
      have hgδ := hgood_bound Λ hg
      have htriangle :
          |rankedPaperMayaEnergy (t : ℝ) Λ - H * (t : ℝ)| ≤
            |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c)| + |F Λ - E| +
              |E - (H * (t : ℝ) - c)| := by
        calc
          |rankedPaperMayaEnergy (t : ℝ) Λ - H * (t : ℝ)| =
              |(-(F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c))) +
                (F Λ - E) + (E - (H * (t : ℝ) - c))| := by
            congr 1
            ring
          _ ≤ |(-(F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c))) + (F Λ - E)| +
                |E - (H * (t : ℝ) - c)| := abs_add_le _ _
          _ ≤ (|-(F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c))| + |F Λ - E|) +
                |E - (H * (t : ℝ) - c)| := add_le_add (abs_add_le _ _) le_rfl
          _ = |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - c)| + |F Λ - E| +
                |E - (H * (t : ℝ) - c)| := by rw [abs_neg]
      simp only [paperEnergyBadAt] at hΛ
      change 2 * Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 <
        |rankedPaperMayaEnergy (t : ℝ) Λ - H * (t : ℝ)| at hΛ
      simp only [clippedConcentrationBad]
      change Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 <
        |F Λ - ∫ x, F x ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure|
      dsimp only [W, E, T] at hmeanCenter hscale htriangle ⊢
      linarith
    · exact Or.inl hg
  calc
    μ.real (paperEnergyBadAt H (t : ℝ)) ≤ μ.real (goodᶜ ∪ clippedConcentrationBad t F) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real goodᶜ + μ.real (clippedConcentrationBad t F) :=
      measureReal_union_le _ _
    _ ≤ b + p := add_le_add hbad hconcentration
    _ = p + b := add_comm _ _

/-- The nonnegative diagonal scale `t = sqrt(n+1)`. -/
noncomputable def diagonalScale (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (((n + 1 : ℕ) : ℝ)))

@[simp] theorem coe_diagonalScale (n : ℕ) :
    (diagonalScale n : ℝ) = Real.sqrt (((n + 1 : ℕ) : ℝ)) := by
  exact Real.coe_toNNReal _ (Real.sqrt_nonneg _)

@[simp] theorem diagonalScale_sq (n : ℕ) :
    diagonalScale n ^ 2 = (n + 1 : ℝ≥0) := by
  apply NNReal.eq
  simp only [diagonalScale, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  push_cast
  ring

/-- The arbitrary-scale energy event at `diagonalScale n` is exactly the
ranked event used by the de-Poissonization interface. -/
@[simp] theorem paperEnergyBadAt_diagonalScale (H : ℝ) (n : ℕ) :
    paperEnergyBadAt H (diagonalScale n : ℝ) = rankedEnergyBad H (n + 1) := by
  rw [coe_diagonalScale, rankedEnergyBad_eq_paperEnergyBadAt]

/-- Convert the conclusion of the clipped-tail assembler at the diagonal scale
to the exact rate and event expected by the entropy de-Poissonizer. -/
theorem paperEnergyBadAt_tail_diagonalScale (n : ℕ) {H p b : ℝ}
    (h : (poissonizedPlancherelPMF (diagonalScale n ^ 2)).toMeasure.real
      (paperEnergyBadAt H (diagonalScale n : ℝ)) ≤ p + b) :
    (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
      (rankedEnergyBad H (n + 1)) ≤ p + b := by
  simpa only [diagonalScale_sq, paperEnergyBadAt_diagonalScale] using h

end LargestTypicalDegrees.PlancherelMaya
