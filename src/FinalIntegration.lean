import PartitionYoungDiagram
import KroneckerFinalAssembly

set_option maxHeartbeats 800000

/-!
# Root-ready final integration interfaces

This module puts the maximal-degree and Plancherel-entropy inputs in the
paper's ordinary-partition/standard-tableau model.  It also supplies the
single-partition Plancherel probability mass function (the earlier Kronecker
development only needed the triple law).

No asymptotic analytic input is asserted here.  The final theorems below take
the remaining maximal-degree or entropy-tail estimates as explicit hypotheses.
-/

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory Asymptotics

namespace LargestTypicalDegrees

/-- The standard-tableau degree attached to an ordinary partition. -/
noncomputable def standardTableauDegree {n : ℕ} (P : Nat.Partition n) : ℕ :=
  StandardYoungTableau.count (partitionYoungDiagramEquiv n P).1

/-- The maximum standard-tableau degree over all partitions of `n`. -/
noncomputable def maxStandardTableauDegree (n : ℕ) : ℕ :=
  Finset.univ.sup (fun P : Nat.Partition n => standardTableauDegree P)

lemma standardTableauDegree_pos {n : ℕ} (P : Nat.Partition n) :
    0 < standardTableauDegree P := by
  exact standardTableauCount_pos _

lemma standardTableauDegree_le_max {n : ℕ} (P : Nat.Partition n) :
    standardTableauDegree P ≤ maxStandardTableauDegree n := by
  exact Finset.le_sup (Finset.mem_univ P)

lemma maxStandardTableauDegree_pos (n : ℕ) : 0 < maxStandardTableauDegree n := by
  exact (standardTableauDegree_pos (Nat.Partition.indiscrete n)).trans_le
    (standardTableauDegree_le_max (Nat.Partition.indiscrete n))

lemma exists_standardTableauDegree_eq_max (n : ℕ) :
    ∃ P : Nat.Partition n, standardTableauDegree P = maxStandardTableauDegree n := by
  obtain ⟨P, -, hP⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Nat.Partition n)).Nonempty)
    (fun P : Nat.Partition n => standardTableauDegree P)
  exact ⟨P, hP.symm⟩

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance instFintypeIndexFinalIntegration : Fintype T.Index := T.fintypeIndex

/-- Plancherel information in the same `log |G| - 2 log degree` form used by
`tableauInformation`. -/
theorem information_eq_log_card_sub_two_log_degree (a : T.Index) :
    T.information a = Real.log (Nat.card G : ℝ) -
      2 * Real.log (T.degree a : ℝ) := by
  have hN := groupCard_pos (G := G)
  have hlog : Real.log (Real.sqrt (Nat.card G) / (T.degree a : ℝ)) =
      Real.log (Nat.card G) / 2 - Real.log (T.degree a : ℝ) := by
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr hN) (T.degree_ne_zero a),
      Real.log_sqrt hN.le]
  unfold information
  rw [hlog]
  ring

end RealCharacterTable

namespace PartitionRealCharacterTable

variable {n : ℕ} (D : PartitionRealCharacterTable n)

local instance instFintypeIndexPartitionFinalIntegration : Fintype D.table.Index :=
  D.table.fintypeIndex

/-- Plancherel weight transported to the ordinary-partition indexing. -/
noncomputable def plancherelWeight (P : Nat.Partition n) : ℝ :=
  D.table.plancherelWeight (D.indexEquiv.symm P)

lemma plancherelWeight_nonneg (P : Nat.Partition n) : 0 ≤ D.plancherelWeight P :=
  D.table.plancherelWeight_nonneg _

lemma sum_plancherelWeight : ∑ P, D.plancherelWeight P = 1 := by
  unfold plancherelWeight
  exact (D.indexEquiv.symm.sum_comp D.table.plancherelWeight).trans
    D.table.sum_plancherelWeight

/-- Plancherel probability mass function on ordinary partitions of `n`. -/
noncomputable def plancherelPMF : PMF (Nat.Partition n) :=
  PMF.ofFintype (fun P => ENNReal.ofReal (D.plancherelWeight P)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => D.plancherelWeight_nonneg P),
      D.sum_plancherelWeight]
    norm_num)

@[simp] theorem plancherelPMF_apply (P : Nat.Partition n) :
    D.plancherelPMF P = ENNReal.ofReal (D.plancherelWeight P) := by
  simp [plancherelPMF]

/-- Explicit Plancherel mass in terms of the character degree. -/
theorem plancherelPMF_apply_degree (P : Nat.Partition n) :
    D.plancherelPMF P = ENNReal.ofReal
      ((D.table.degree (D.indexEquiv.symm P) : ℝ) ^ 2 / (n.factorial : ℝ)) := by
  rw [D.plancherelPMF_apply]
  unfold plancherelWeight RealCharacterTable.plancherelWeight
  rw [PartitionRealCharacterTable.natCard_sym]

/-- Under the Specht/standard-tableau degree identification, the transported
law is literally `(f^P)^2/n!` on ordinary partitions. -/
theorem plancherelPMF_apply_standardTableauDegree
    (hdeg : ∀ P : Nat.Partition n,
      D.table.degree (D.indexEquiv.symm P) = standardTableauDegree P)
    (P : Nat.Partition n) :
    D.plancherelPMF P = ENNReal.ofReal
      ((standardTableauDegree P : ℝ) ^ 2 / (n.factorial : ℝ)) := by
  rw [D.plancherelPMF_apply_degree, hdeg]

/-- Under the same identification, character information is exactly the
standard-tableau information used in the Maya/hook-energy development. -/
theorem information_eq_tableauInformation
    (hdeg : ∀ P : Nat.Partition n,
      D.table.degree (D.indexEquiv.symm P) = standardTableauDegree P)
    (P : Nat.Partition n) :
    D.table.information (D.indexEquiv.symm P) =
      tableauInformation (partitionYoungDiagramEquiv n P).1 := by
  rw [D.table.information_eq_log_card_sub_two_log_degree, hdeg]
  unfold tableauInformation standardTableauDegree
  rw [PartitionRealCharacterTable.natCard_sym, (partitionYoungDiagramEquiv n P).2]

/-- The direct Plancherel law on partitions agrees with the single-index law
of the definitionally partition-indexed reindexed table. -/
@[simp] theorem plancherelPMF_eq_partitionIndexed_index :
    D.plancherelPMF = D.partitionIndexed.table.indexPlancherelPMF := by
  ext P
  change ENNReal.ofReal (D.plancherelWeight P) =
    ENNReal.ofReal (D.partitionIndexed.table.plancherelWeight P)
  rfl

/-- Information on the definitionally partition-indexed table, in the
standard-tableau model. -/
theorem information_partitionIndexed_eq_tableauInformation
    (hdeg : ∀ P : Nat.Partition n,
      D.table.degree (D.indexEquiv.symm P) = standardTableauDegree P)
    (P : Nat.Partition n) :
    D.partitionIndexed.table.information P =
      tableauInformation (partitionYoungDiagramEquiv n P).1 := by
  change D.table.information (D.indexEquiv.symm P) = _
  exact D.information_eq_tableauInformation hdeg P

/-- The representation-theoretic and standard-tableau maxima agree as soon as
the degrees agree under the partition indexing. -/
theorem maxDegree_eq_maxStandardTableauDegree
    (hdeg : ∀ P : Nat.Partition n,
      D.table.degree (D.indexEquiv.symm P) = standardTableauDegree P) :
    D.table.maxDegree = maxStandardTableauDegree n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    let P : Nat.Partition n := D.indexEquiv a
    have ha : D.indexEquiv.symm P = a := by simp [P]
    have hbound := standardTableauDegree_le_max P
    rw [← hdeg P, ha] at hbound
    exact hbound
  · apply Finset.sup_le
    intro P _
    rw [← hdeg P]
    exact D.table.degree_le_maxDegree _

/-- Maximum on the definitionally partition-indexed table. -/
theorem partitionIndexed_maxDegree_eq_maxStandardTableauDegree
    (hdeg : ∀ P : Nat.Partition n,
      D.table.degree (D.indexEquiv.symm P) = standardTableauDegree P) :
    D.partitionIndexed.table.maxDegree = maxStandardTableauDegree n := by
  rw [D.partitionIndexed_maxDegree, D.maxDegree_eq_maxStandardTableauDegree hdeg]

end PartitionRealCharacterTable

/-- Transfer the global maximal-degree asymptotic input from the
standard-tableau model to any partition-indexed real character table. -/
theorem maximal_degree_asymptotic_of_standardTableau
    (D : ∀ n, PartitionRealCharacterTable n)
    (hdeg : ∀ n (P : Nat.Partition n),
      (D n).table.degree ((D n).indexEquiv.symm P) = standardTableauDegree P)
    {d : ℝ}
    (hM : (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError) :
    (fun n : ℕ => Real.log ((D n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError := by
  have heq (n : ℕ) : (D n).table.maxDegree = maxStandardTableauDegree n :=
    (D n).maxDegree_eq_maxStandardTableauDegree (hdeg n)
  simpa only [heq] using hM

/-- **Root-ready maximal-Kronecker capstone.**  The three remaining inputs are
exactly the Specht/tableau degree identification, the global standard-tableau
maximum asymptotic, and Hardy--Ramanujan. -/
theorem maximal_kronecker_asymptotic_symmetric_of_standardTableau_inputs {d : ℝ}
    (hdeg : ∀ n (P : Nat.Partition n),
      (symmetricPartitionRealCharacterTable n).table.degree
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
          standardTableauDegree P)
    (hM : (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ)) := by
  apply maximal_kronecker_asymptotic_symmetric_of_inputs
  · exact maximal_degree_asymptotic_of_standardTableau
      symmetricPartitionRealCharacterTable hdeg hM
  · exact hP

section CoupledTableauEntropy

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (D : ∀ n, PartitionRealCharacterTable n)
variable (X : ∀ n, Ω → Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

omit [IsProbabilityMeasure μ] in
/-- Measure preservation converts rank-wise Plancherel bad-set probabilities to
bad-set probabilities on any coupling across ranks. -/
theorem summable_coupled_tableau_entropy_tail_of_marginal
    (hX : ∀ n, MeasurePreserving (X n) μ (D n).plancherelPMF.toMeasure)
    {H : ℝ}
    (hbad : Summable fun n => (D n).plancherelPMF.toMeasure.real {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|}) :
    Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 -
          H * Real.sqrt (n : ℝ)|} := by
  have heq : (fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 -
          H * Real.sqrt (n : ℝ)|}) =
      (fun n => (D n).plancherelPMF.toMeasure.real {P |
        Poissonized.plancherelEntropyWindow n <
          |tableauInformation (partitionYoungDiagramEquiv n P).1 -
            H * Real.sqrt (n : ℝ)|}) := by
    funext n
    let s : Set (Nat.Partition n) := {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|}
    have hs : MeasurableSet s := (Set.toFinite _).measurableSet
    have h := map_measureReal_apply (μ := μ) (hX n).measurable hs
    rw [(hX n).map_eq] at h
    exact h.symm
  rw [heq]
  exact hbad

/-- **Paper-shaped typical-degree reduction.**  Rank-wise summable Plancherel
entropy tails imply the almost-sure error bound and normalized limit on every
coupling.  The remaining analytic input concerns only the explicit marginal
Plancherel laws, not the inter-rank coupling. -/
theorem typical_degree_asymptotic_of_summable_tableau_entropy_tail
    (hX : ∀ n, MeasurePreserving (X n) μ (D n).plancherelPMF.toMeasure)
    {H : ℝ}
    (hbad : Summable fun n => (D n).plancherelPMF.toMeasure.real {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|}) :
    (∀ᵐ ω ∂μ, (fun n =>
      tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 -
        H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n =>
      tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 /
        Real.sqrt (n : ℝ)) atTop (𝓝 H)) := by
  have hbad' : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 -
          H * Real.sqrt (n : ℝ)|} :=
    summable_coupled_tableau_entropy_tail_of_marginal D X hX hbad
  constructor
  · exact ae_isBigO_coupled_entropyError_of_summable (μ := μ)
      (fun n ω => tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1) H hbad'
  · exact ae_tendsto_div_sqrt_of_summable_coupled_entropy_tail (μ := μ)
      (fun n ω => tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1) H hbad'

end CoupledTableauEntropy

/-- The remaining rank-wise entropy-tail input, using the canonical discrete
measurable structure on each finite partition type. -/
noncomputable def StandardTableauEntropyTail
    (D : ∀ n, PartitionRealCharacterTable n) (H : ℝ) : Prop :=
  letI : ∀ n, MeasurableSpace (Nat.Partition n) := fun _ => ⊤
  Summable fun n => (D n).plancherelPMF.toMeasure.real {P |
    Poissonized.plancherelEntropyWindow n <
      |tableauInformation (partitionYoungDiagramEquiv n P).1 -
        H * Real.sqrt (n : ℝ)|}

/-- On finite partition types, real values of a Plancherel PMF measure do not
depend on which measurable-singleton structure is chosen. -/
lemma plancherelPMF_measureReal_eq_top {n : ℕ}
    {m : MeasurableSpace (Nat.Partition n)} [MeasurableSingletonClass (Nat.Partition n)]
    (D : PartitionRealCharacterTable n) (s : Set (Nat.Partition n)) :
    @Measure.real _ m (@PMF.toMeasure _ m D.plancherelPMF) s =
      @Measure.real _ (⊤ : MeasurableSpace (Nat.Partition n))
        (@PMF.toMeasure _ (⊤ : MeasurableSpace (Nat.Partition n)) D.plancherelPMF) s := by
  simp only [measureReal_def, PMF.toMeasure_apply_fintype]

section CanonicalTailTransport

variable (D : ∀ n, PartitionRealCharacterTable n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

/-- Interpret the canonical discrete tail in any measurable-singleton
structure on the finite partition types. -/
theorem summable_tableau_entropy_tail_of_canonical {H : ℝ}
    (hbad : StandardTableauEntropyTail D H) :
    Summable fun n => (D n).plancherelPMF.toMeasure.real {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|} := by
  have heq : (fun n => (D n).plancherelPMF.toMeasure.real {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|}) =
      (fun n => @Measure.real _ (⊤ : MeasurableSpace (Nat.Partition n))
        (@PMF.toMeasure _ (⊤ : MeasurableSpace (Nat.Partition n))
          (D n).plancherelPMF) {P |
            Poissonized.plancherelEntropyWindow n <
              |tableauInformation (partitionYoungDiagramEquiv n P).1 -
                H * Real.sqrt (n : ℝ)|}) := by
    funext n
    exact plancherelPMF_measureReal_eq_top (D n) _
  rw [heq]
  exact hbad

end CanonicalTailTransport

section CanonicalTypicalDegree

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (D : ∀ n, PartitionRealCharacterTable n)
variable (X : ∀ n, Ω → Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

/-- Typical-degree asymptotics from the canonical discrete marginal tail. -/
theorem typical_degree_asymptotic_of_canonical_tableau_tail
    (hX : ∀ n, MeasurePreserving (X n) μ (D n).plancherelPMF.toMeasure)
    {H : ℝ} (hbad : StandardTableauEntropyTail D H) :
    (∀ᵐ ω ∂μ, (fun n =>
      tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 -
        H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n =>
      tableauInformation (partitionYoungDiagramEquiv n (X n ω)).1 /
        Real.sqrt (n : ℝ)) atTop (𝓝 H)) := by
  exact typical_degree_asymptotic_of_summable_tableau_entropy_tail D X hX
    (summable_tableau_entropy_tail_of_canonical D hbad)

end CanonicalTypicalDegree

universe u

/-- One rank-wise standard-tableau tail estimate yields the strong Plancherel
entropy law on every coupling, for the definitionally partition-indexed
character tables. -/
theorem almostSurePlancherelEntropy_partitionIndexed_of_tableau_tail
    (D : ∀ n, PartitionRealCharacterTable n)
    (hdeg : ∀ n (P : Nat.Partition n),
      (D n).table.degree ((D n).indexEquiv.symm P) = standardTableauDegree P)
    {H : ℝ} (hbad : StandardTableauEntropyTail D H) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (D n).partitionIndexed.table) H := by
  intro Ω _ μ _ _ _ Y hY
  let _ : ∀ n, MeasurableSpace (Nat.Partition n) := fun n =>
    inferInstanceAs (MeasurableSpace (D n).partitionIndexed.table.Index)
  let _ : ∀ n, MeasurableSingletonClass (Nat.Partition n) := fun n =>
    inferInstanceAs (MeasurableSingletonClass (D n).partitionIndexed.table.Index)
  have hX : ∀ n, MeasurePreserving (Y n) μ (D n).plancherelPMF.toMeasure := by
    intro n
    rw [(D n).plancherelPMF_eq_partitionIndexed_index]
    exact hY n
  have hbad_m : Summable fun n => (D n).plancherelPMF.toMeasure.real {P |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n P).1 -
          H * Real.sqrt (n : ℝ)|} :=
    summable_tableau_entropy_tail_of_canonical D hbad
  have hbad' : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n (Y n ω)).1 -
          H * Real.sqrt (n : ℝ)|} :=
    summable_coupled_tableau_entropy_tail_of_marginal D Y hX hbad_m
  have he := ae_isBigO_coupled_entropyError_of_summable (μ := μ)
    (fun n ω => tableauInformation (partitionYoungDiagramEquiv n (Y n ω)).1) H hbad'
  filter_upwards [he] with ω hω
  have heq (n : ℕ) : (D n).partitionIndexed.table.information (Y n ω) =
      tableauInformation (partitionYoungDiagramEquiv n (Y n ω)).1 :=
    (D n).information_partitionIndexed_eq_tableauInformation (hdeg n) (Y n ω)
  simpa only [heq] using hω

section TypicalTableauKronecker

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (D : ∀ n, PartitionRealCharacterTable n)
variable (X : ∀ n, Ω → (D n).table.Triple)
variable [∀ n, MeasurableSpace (D n).table.Triple]
variable [∀ n, MeasurableSingletonClass (D n).table.Triple]

local instance instFintypeIndexTypicalTableau (n : ℕ) : Fintype (D n).table.Index :=
  (D n).table.fintypeIndex

/-- **Typical Kronecker coefficients from standard-tableau entropy tails.**
This is the final model-conversion layer over the accepted character-table
moment/Borel--Cantelli assembly. -/
theorem typical_kronecker_asymptotic_of_tableau_entropy_tails
    (hdeg : ∀ n (P : Nat.Partition n),
      (D n).table.degree ((D n).indexEquiv.symm P) = standardTableauDegree P)
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (D n).table).toMeasure)
    {H : ℝ}
    (hbad₁ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n
            ((D n).indexEquiv (X n ω).1)).1 - H * Real.sqrt (n : ℝ)|})
    (hbad₂ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n
            ((D n).indexEquiv (X n ω).2.1)).1 - H * Real.sqrt (n : ℝ)|})
    (hbad₃ : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |tableauInformation (partitionYoungDiagramEquiv n
            ((D n).indexEquiv (X n ω).2.2)).1 - H * Real.sqrt (n : ℝ)|}) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (D n).table.coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((D n).table.coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (D n).table.kroneckerTV) =O[atTop] (fun n => (n : ℝ)⁻¹)) := by
  have hinfo (n : ℕ) (a : (D n).table.Index) :
      (D n).table.information a = tableauInformation
        (partitionYoungDiagramEquiv n ((D n).indexEquiv a)).1 := by
    have h := (D n).information_eq_tableauInformation (hdeg n) ((D n).indexEquiv a)
    simpa using h
  have hbad₁' : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(D n).table.information (X n ω).1 - H * Real.sqrt (n : ℝ)|} := by
    simpa only [hinfo] using hbad₁
  have hbad₂' : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(D n).table.information (X n ω).2.1 - H * Real.sqrt (n : ℝ)|} := by
    simpa only [hinfo] using hbad₂
  have hbad₃' : Summable fun n => μ.real {ω |
      Poissonized.plancherelEntropyWindow n <
        |(D n).table.information (X n ω).2.2 - H * Real.sqrt (n : ℝ)|} := by
    simpa only [hinfo] using hbad₃
  exact typical_kronecker_asymptotic_of_summable_coupled_entropy_tails
    (fun n => (D n).table) X hX hbad₁' hbad₂' hbad₃'

end TypicalTableauKronecker

/-- The four inputs still needed to turn the standard-tableau/global-analysis
formalization into the paper's Section 6 conclusions.  This proposition records
the remaining proof obligations explicitly; it is not an asserted theorem. -/
structure StandardTableauMainInputs (d H : ℝ) : Prop where
  degree_eq_standardTableau : ∀ n (P : Nat.Partition n),
    (symmetricPartitionRealCharacterTable n).table.degree
      ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
        standardTableauDegree P
  maximal_degree_asymptotic :
    (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError
  hardy_ramanujan :
    (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))
  entropy_tail : StandardTableauEntropyTail symmetricPartitionRealCharacterTable H

/-- The single strong Plancherel entropy law obtained from the standard-tableau
inputs. -/
theorem almostSurePlancherelEntropy_of_standardTableauMainInputs {d H : ℝ}
    (inputs : StandardTableauMainInputs d H) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (symmetricPartitionIndexedTable n).table) H := by
  unfold symmetricPartitionIndexedTable
  exact almostSurePlancherelEntropy_partitionIndexed_of_tableau_tail
    symmetricPartitionRealCharacterTable inputs.degree_eq_standardTableau
      inputs.entropy_tail

/-- The Wedderburn-table maximal-degree asymptotic obtained from the
standard-tableau inputs. -/
theorem maximal_degree_asymptotic_of_standardTableauMainInputs {d H : ℝ}
    (inputs : StandardTableauMainInputs d H) :
    (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError := by
  exact maximal_degree_asymptotic_of_standardTableau
    symmetricPartitionRealCharacterTable inputs.degree_eq_standardTableau
      inputs.maximal_degree_asymptotic

section FinalCombinedAssembly

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instFinalPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))

local instance instFinalPartitionMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- **Final combined Section 6 assembly from standard-tableau inputs.**  The
maximal and typical Kronecker conclusions share one degree identification, one
maximal-degree estimate, Hardy--Ramanujan, and one marginal entropy tail. -/
theorem kronecker_asymptotic_of_standardTableauMainInputs {d H : ℝ}
    (inputs : StandardTableauMainInputs d H)
    (hX : ∀ n, MeasurePreserving (X n) μ
      (symmetricPartitionIndexedTable n).table.plancherelPMF.toMeasure) :
    ((∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ))) ∧
    ((∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (symmetricPartitionIndexedTable n).table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹))) := by
  exact kronecker_asymptotic_partitionIndexed_of_main_inputs X hX
    (maximal_degree_asymptotic_of_standardTableauMainInputs inputs)
    inputs.hardy_ramanujan
    (almostSurePlancherelEntropy_of_standardTableauMainInputs inputs)

end FinalCombinedAssembly

end LargestTypicalDegrees
