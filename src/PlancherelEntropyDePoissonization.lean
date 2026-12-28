/-
De-Poissonization of the actual Plancherel Maya-energy tail.

The sole analytic premise of the main results is a bound for the actual
`rankedPaperMayaEnergy` at the diagonal scale `t = sqrt (n+1)`.  The proof
transports the rank-conditional standard-tableau law, applies the deterministic
rank-matched comparison, and then uses the established cubic de-Poissonizer.
No BOO identification, good-event estimate, covering theorem, or stationary
phase asymptotic is asserted here.
-/
import PlancherelEntropyComparison

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instDePoissonAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instDePoissonAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩
local instance instDePoissonPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (Nat.Partition n) := ⊤
local instance instDePoissonPartitionDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Nat.Partition n) := ⟨fun _s => trivial⟩

/-- A Poissonized energy tail with exponential logarithmic and polynomial
terms yields the exact summable standard-tableau entropy tail. -/
theorem standardTableauEntropyTail_of_poissonized_energy_bound
    {H c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {q : ℕ} (hq : 3 ≤ q)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
          D / (((n + 2 : ℕ) : ℝ) ^ q)) :
    StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H := by
  have hbound' : ∀ n : ℕ,
      (poissonMixture (n + 1 : ℝ≥0) rankConditionalMeasure).real
        (rankedEntropyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
          D / (((n + 2 : ℕ) : ℝ) ^ q) := by
    intro n
    rw [poissonMixture_rankConditionalMeasure]
    exact (measureReal_mono
      (rankedEntropyBad_subset_energyBad (by omega) H) (measure_ne_top _ _)).trans
        (hbound n)
  have hsumShift : Summable fun n =>
      (rankConditionalMeasure (n + 1)).real (rankedEntropyBad H (n + 1)) :=
    summable_conditional_of_exp_neg_log_sq_add_inv_pow_bound
      rankConditionalMeasure Sigma.fst ae_fst_rankConditionalMeasure
      (rankedEntropyBad H) (measurableSet_rankedEntropyBad H)
      hc hA hD q hq hbound'
  have hsum : Summable fun n =>
      (rankConditionalMeasure n).real (rankedEntropyBad H n) :=
    (summable_nat_add_iff 1).mp hsumShift
  unfold StandardTableauEntropyTail
  apply hsum.congr
  intro n
  exact measureReal_rankConditional_entropyBad H n

/-- Almost-sure Plancherel entropy under every coupling, conditional only on
the explicit actual Poissonized energy-tail estimate above. -/
theorem almostSurePlancherelEntropy_of_poissonized_energy_bound
    {H c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {q : ℕ} (hq : 3 ≤ q)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
          D / (((n + 2 : ℕ) : ℝ) ^ q)) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table) H := by
  apply almostSurePlancherelEntropy_partitionIndexed_of_tableau_tail
    canonicalSymmetricSaxlPartitionTable
    (fun _ P => canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau P)
  exact standardTableauEntropyTail_of_poissonized_energy_bound hc hA hD hq hbound

/-- A direct cubic bound is a convenient alternative interface to the same
actual-model de-Poissonization theorem. -/
theorem standardTableauEntropyTail_of_cubic_poissonized_energy_bound
    {H C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤ C / (((n + 2 : ℕ) : ℝ) ^ 3)) :
    StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H := by
  have hbound' : ∀ n : ℕ,
      (poissonMixture (n + 1 : ℝ≥0) rankConditionalMeasure).real
        (rankedEntropyBad H (n + 1)) ≤ C / (((n + 2 : ℕ) : ℝ) ^ 3) := by
    intro n
    rw [poissonMixture_rankConditionalMeasure]
    exact (measureReal_mono
      (rankedEntropyBad_subset_energyBad (by omega) H) (measure_ne_top _ _)).trans
        (hbound n)
  have hsumShift : Summable fun n =>
      (rankConditionalMeasure (n + 1)).real (rankedEntropyBad H (n + 1)) :=
    summable_conditional_of_cubic_poissonMixture_bound
      rankConditionalMeasure Sigma.fst ae_fst_rankConditionalMeasure
      (rankedEntropyBad H) (measurableSet_rankedEntropyBad H) hC hbound'
  have hsum : Summable fun n =>
      (rankConditionalMeasure n).real (rankedEntropyBad H n) :=
    (summable_nat_add_iff 1).mp hsumShift
  unfold StandardTableauEntropyTail
  apply hsum.congr
  intro n
  exact measureReal_rankConditional_entropyBad H n

/-- On the diagonal, the natural-rank logarithm is at most twice the paper's
`ell_t = log (t+2)`. -/
lemma diagonal_log_sq_le_four (n : ℕ) :
    (Real.log ((n : ℝ) + 2)) ^ 2 ≤
      4 * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2 := by
  have hm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have ht0 : (0 : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have htsq : (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hm
  have hle : (n : ℝ) + 2 ≤ (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2) ^ 2 := by
    rw [show (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2) ^ 2 =
      (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 2 +
        4 * Real.sqrt (((n + 1 : ℕ) : ℝ)) + 4 by ring, htsq]
    norm_num only [Nat.cast_add, Nat.cast_one] at ht0 ⊢
    nlinarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 2) hle
  rw [Real.log_pow] at hlog
  have hlog0 : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  calc
    (Real.log ((n : ℝ) + 2)) ^ 2 ≤
        (2 * Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2 := by
      apply pow_le_pow_left₀ hlog0
      simpa using hlog
    _ = 4 * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2 := by ring

/-- The paper's inverse-tenth-power error implies a cubic error after the
explicit diagonal substitutions, with no loss needed beyond the constant `8`. -/
lemma diagonal_inv_ten_le {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 ≤
      (8 * D) / (((n + 2 : ℕ) : ℝ) ^ 3) := by
  have hm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have ht1 : (1 : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hm1
  have htsq : (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hm
  have hten : (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 = (((n + 1 : ℕ) : ℝ)) ^ 5 := by
    calc
      _ = ((Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 2) ^ 5 := by ring
      _ = _ := by rw [htsq]
  have hmcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hmle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
  have hcube := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)
    hmle 3
  have hm35 : (((n + 1 : ℕ) : ℝ)) ^ 3 ≤ (((n + 1 : ℕ) : ℝ)) ^ 5 :=
    pow_le_pow_right₀ hm1 (by omega)
  have hden : (((n + 2 : ℕ) : ℝ) ^ 3) ≤
      8 * (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 := by
    rw [hmcast, hten]
    calc
      (((n + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 3 := hcube
      _ = 8 * (((n + 1 : ℕ) : ℝ)) ^ 3 := by ring
      _ ≤ 8 * (((n + 1 : ℕ) : ℝ)) ^ 5 :=
        mul_le_mul_of_nonneg_left hm35 (by norm_num)
  have htpos : (0 : ℝ) < (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 :=
    pow_pos (by linarith) _
  apply (div_le_div_iff₀ htpos (by positivity : (0 : ℝ) < (((n + 2 : ℕ) : ℝ) ^ 3))).2
  have hmul := mul_le_mul_of_nonneg_left hden hD
  nlinarith

/-- **Paper-shaped actual energy tail to standard-tableau entropy tail.**  The
analytic premise is literally the bound at `t = sqrt (n+1)`, with the paper's
`ell_t = log(t+2)` and inverse-tenth-power error.  All subsequent steps are
proved: deterministic information comparison, diagonal de-Poissonization, and
summability. -/
theorem standardTableauEntropyTail_of_paper_poissonized_energy_bound
    {H c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2) +
          D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10) :
    StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H := by
  apply standardTableauEntropyTail_of_poissonized_energy_bound
    (c := c / 4) (A := A) (D := 8 * D) (q := 3)
    (by positivity) hA (by positivity) (by norm_num)
  intro n
  have hsquare := diagonal_log_sq_le_four n
  have hmul := mul_le_mul_of_nonneg_left hsquare hc.le
  have hexp : Real.exp (-c * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2) ≤
      Real.exp (-(c / 4) * (Real.log ((n : ℝ) + 2)) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp' := mul_le_mul_of_nonneg_left hexp hA
  have hpoly := diagonal_inv_ten_le hD n
  exact (hbound n).trans (add_le_add hexp' hpoly)

/-- Almost-sure entropy from the literal paper-shaped energy-tail premise. -/
theorem almostSurePlancherelEntropy_of_paper_poissonized_energy_bound
    {H c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2) +
          D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table) H := by
  apply almostSurePlancherelEntropy_partitionIndexed_of_tableau_tail
    canonicalSymmetricSaxlPartitionTable
    (fun _ P => canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau P)
  exact standardTableauEntropyTail_of_paper_poissonized_energy_bound hc hA hD hbound

end LargestTypicalDegrees.PlancherelMaya
