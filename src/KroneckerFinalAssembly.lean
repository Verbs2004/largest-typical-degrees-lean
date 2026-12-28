import LargestTypicalDegreesPhase3

/-!
# Final Kronecker assembly from the Plancherel entropy law

This module adds the single-index Plancherel law and identifies all three
marginals of product Plancherel measure.  It then derives the three entropy
inputs of the typical Kronecker theorem from one entropy law applicable to an
arbitrary coupling of Plancherel marginals.
-/

noncomputable section

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical ENNReal Topology
open Finset Filter MeasureTheory Asymptotics

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance : Fintype T.Index := T.fintypeIndex

/-- Plancherel probability mass function on one irreducible-character index. -/
noncomputable def indexPlancherelPMF : PMF T.Index :=
  PMF.ofFintype (fun a => ENNReal.ofReal (T.plancherelWeight a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => T.plancherelWeight_nonneg a),
      T.sum_plancherelWeight]
    norm_num)

@[simp] theorem indexPlancherelPMF_apply (a : T.Index) :
    T.indexPlancherelPMF a = ENNReal.ofReal (T.plancherelWeight a) := by
  rfl

@[simp] theorem indexPlancherelMeasureReal_singleton
    [MeasurableSpace T.Index] [MeasurableSingletonClass T.Index] (a : T.Index) :
    T.indexPlancherelPMF.toMeasure.real {a} = T.plancherelWeight a := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton]
  · simp [T.plancherelWeight_nonneg a]
  · exact measurableSet_singleton a

theorem sum_plancherelWeight_pair :
    (∑ a, ∑ b, T.plancherelWeight a * T.plancherelWeight b) = 1 := by
  calc
    (∑ a, ∑ b, T.plancherelWeight a * T.plancherelWeight b) =
        (∑ a, T.plancherelWeight a) * (∑ b, T.plancherelWeight b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = 1 := by rw [T.sum_plancherelWeight]; ring

/-- Fixing the first coordinate and summing product Plancherel weights gives
the one-coordinate Plancherel weight. -/
theorem sum_tripleWeight_left (a : T.Index) :
    (∑ b, ∑ c, T.tripleWeight (a, b, c)) = T.plancherelWeight a := by
  simp only [tripleWeight]
  calc
    (∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b * T.plancherelWeight c) =
        ∑ b, ∑ c, T.plancherelWeight a *
          (T.plancherelWeight b * T.plancherelWeight c) := by simp_rw [mul_assoc]
    _ = T.plancherelWeight a *
        (∑ b, ∑ c, T.plancherelWeight b * T.plancherelWeight c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
    _ = T.plancherelWeight a := by rw [T.sum_plancherelWeight_pair, mul_one]

/-- Fixing the middle coordinate and summing product Plancherel weights gives
the one-coordinate Plancherel weight. -/
theorem sum_tripleWeight_middle (b : T.Index) :
    (∑ a, ∑ c, T.tripleWeight (a, b, c)) = T.plancherelWeight b := by
  simp only [tripleWeight]
  calc
    (∑ a, ∑ c, T.plancherelWeight a * T.plancherelWeight b * T.plancherelWeight c) =
        ∑ a, ∑ c, T.plancherelWeight b *
          (T.plancherelWeight a * T.plancherelWeight c) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = T.plancherelWeight b *
        (∑ a, ∑ c, T.plancherelWeight a * T.plancherelWeight c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = T.plancherelWeight b := by rw [T.sum_plancherelWeight_pair, mul_one]

/-- Fixing the last coordinate and summing product Plancherel weights gives
the one-coordinate Plancherel weight. -/
theorem sum_tripleWeight_right (c : T.Index) :
    (∑ a, ∑ b, T.tripleWeight (a, b, c)) = T.plancherelWeight c := by
  simp only [tripleWeight]
  calc
    (∑ a, ∑ b, T.plancherelWeight a * T.plancherelWeight b * T.plancherelWeight c) =
        ∑ a, ∑ b, T.plancherelWeight c *
          (T.plancherelWeight a * T.plancherelWeight b) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = T.plancherelWeight c *
        (∑ a, ∑ b, T.plancherelWeight a * T.plancherelWeight b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = T.plancherelWeight c := by rw [T.sum_plancherelWeight_pair, mul_one]

section Marginals

variable [MeasurableSpace T.Index] [MeasurableSingletonClass T.Index]

/-- The first marginal of product Plancherel measure is Plancherel measure. -/
theorem measurePreserving_plancherel_fst :
    MeasurePreserving (fun x : T.Triple => x.1)
      T.plancherelPMF.toMeasure T.indexPlancherelPMF.toMeasure := by
  refine ⟨measurable_fst, ?_⟩
  apply MeasureTheory.Measure.ext_of_measureReal_singleton
  intro a
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton a),
    T.plancherelMeasureReal, T.indexPlancherelMeasureReal_singleton]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ b, ∑ c, if x = a then T.tripleWeight (x, b, c) else 0) =
        ∑ x, if x = a then (∑ b, ∑ c, T.tripleWeight (x, b, c)) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = a <;> simp [hx]
    _ = ∑ x, if x = a then T.plancherelWeight x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = a <;> simp [hx, T.sum_tripleWeight_left]
    _ = T.plancherelWeight a := by simp

/-- The second marginal of product Plancherel measure is Plancherel measure. -/
theorem measurePreserving_plancherel_middle :
    MeasurePreserving (fun x : T.Triple => x.2.1)
      T.plancherelPMF.toMeasure T.indexPlancherelPMF.toMeasure := by
  refine ⟨measurable_fst.comp measurable_snd, ?_⟩
  apply MeasureTheory.Measure.ext_of_measureReal_singleton
  intro b
  rw [map_measureReal_apply (by measurability : Measurable (fun x : T.Triple => x.2.1))
      (measurableSet_singleton b),
    T.plancherelMeasureReal, T.indexPlancherelMeasureReal_singleton]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ y, ∑ c, if y = b then T.tripleWeight (a, y, c) else 0) =
        ∑ a, ∑ c, ∑ y, if y = b then T.tripleWeight (a, y, c) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ a, ∑ c, T.tripleWeight (a, b, c) := by simp
    _ = T.plancherelWeight b := T.sum_tripleWeight_middle b

/-- The third marginal of product Plancherel measure is Plancherel measure. -/
theorem measurePreserving_plancherel_right :
    MeasurePreserving (fun x : T.Triple => x.2.2)
      T.plancherelPMF.toMeasure T.indexPlancherelPMF.toMeasure := by
  refine ⟨measurable_snd.comp measurable_snd, ?_⟩
  apply MeasureTheory.Measure.ext_of_measureReal_singleton
  intro c
  rw [map_measureReal_apply (by measurability : Measurable (fun x : T.Triple => x.2.2))
      (measurableSet_singleton c),
    T.plancherelMeasureReal, T.indexPlancherelMeasureReal_singleton]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, ∑ z, if z = c then T.tripleWeight (a, b, z) else 0) =
        ∑ a, ∑ b, T.tripleWeight (a, b, c) := by simp
    _ = T.plancherelWeight c := T.sum_tripleWeight_right c

end Marginals

/-- The regular-character identity forces the index type of a real character
table to be nonempty. -/
theorem nonempty_index : Nonempty T.Index := by
  by_contra h
  let _ : IsEmpty T.Index := not_nonempty_iff.mp h
  have hr := T.regular 1
  simp at hr
  have hpos := groupCard_pos (G := G)
  rw [Nat.card_eq_fintype_card] at hpos
  linarith

/-- Transport a real character table along an equivalence of its index types.
All character identities, including product expansion and orthogonality, are
preserved by finite reindexing. -/
noncomputable def reindex {ι : Type*} [Fintype ι] (e : T.Index ≃ ι) :
    RealCharacterTable G where
  Index := ι
  degree a := T.degree (e.symm a)
  char a x := T.char (e.symm a) x
  coeff a b c := T.coeff (e.symm a) (e.symm b) (e.symm c)
  degree_pos a := T.degree_pos (e.symm a)
  char_one a := T.char_one (e.symm a)
  coeff_eq a b c := T.coeff_eq (e.symm a) (e.symm b) (e.symm c)
  product_expansion a b x := by
    rw [e.symm.sum_comp (fun c : T.Index =>
      (T.coeff (e.symm a) (e.symm b) c : ℝ) * T.char c x)]
    exact T.product_expansion (e.symm a) (e.symm b) x
  regular x := by
    rw [e.symm.sum_comp (fun a : T.Index => (T.degree a : ℝ) * T.char a x)]
    exact T.regular x
  column x y := by
    rw [e.symm.sum_comp (fun a : T.Index => T.char a x * T.char a y)]
    exact T.column x y

@[simp] theorem reindex_degree {ι : Type*} [Fintype ι] (e : T.Index ≃ ι)
    (a : ι) : (T.reindex e).degree a = T.degree (e.symm a) := rfl

@[simp] theorem reindex_coeff {ι : Type*} [Fintype ι] (e : T.Index ≃ ι)
    (a b c : ι) : (T.reindex e).coeff a b c =
      T.coeff (e.symm a) (e.symm b) (e.symm c) := rfl

/-- Reindexing preserves the largest character degree. -/
theorem maxDegree_reindex {ι : Type*} [Fintype ι] (e : T.Index ≃ ι) :
    (T.reindex e).maxDegree = T.maxDegree := by
  let _ : Nonempty T.Index := T.nonempty_index
  let _ : Nonempty (T.reindex e).Index := (T.reindex e).nonempty_index
  apply le_antisymm
  · obtain ⟨a, ha⟩ := (T.reindex e).exists_degree_eq_maxDegree
    rw [← ha]
    exact T.degree_le_maxDegree (e.symm a)
  · obtain ⟨a, ha⟩ := T.exists_degree_eq_maxDegree
    rw [← ha]
    simpa using (T.reindex e).degree_le_maxDegree (e a)

/-- Reindexing preserves the largest Kronecker coefficient. -/
theorem maxCoeff_reindex {ι : Type*} [Fintype ι] (e : T.Index ≃ ι) :
    (T.reindex e).maxCoeff = T.maxCoeff := by
  let _ : Nonempty T.Index := T.nonempty_index
  let _ : Nonempty (T.reindex e).Index := (T.reindex e).nonempty_index
  apply le_antisymm
  · obtain ⟨x, hx⟩ := (T.reindex e).exists_triple_eq_maxCoeff
    calc
      (T.reindex e).maxCoeff = (T.reindex e).coeff x.1 x.2.1 x.2.2 := hx.symm
      _ = T.coeff (e.symm x.1) (e.symm x.2.1) (e.symm x.2.2) := rfl
      _ ≤ T.maxCoeff := T.coeff_le_maxCoeff _ _ _
  · obtain ⟨x, hx⟩ := T.exists_triple_eq_maxCoeff
    calc
      T.maxCoeff = T.coeff x.1 x.2.1 x.2.2 := hx.symm
      _ = (T.reindex e).coeff (e x.1) (e x.2.1) (e x.2.2) := by simp
      _ ≤ (T.reindex e).maxCoeff := (T.reindex e).coeff_le_maxCoeff _ _ _

end RealCharacterTable

universe u v

/-- The strong Plancherel entropy law, formulated for an arbitrary coupling
of ranks.  Only the rank-wise marginal laws are prescribed. -/
def AlmostSurePlancherelEntropy
    (T : ∀ n, RealCharacterTable (Sym n)) (H : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ n, MeasurableSpace (T n).Index]
    [∀ n, MeasurableSingletonClass (T n).Index]
    (Y : ∀ n, Ω → (T n).Index),
    (∀ n, MeasurePreserving (Y n) μ (T n).indexPlancherelPMF.toMeasure) →
    ∀ᵐ ω ∂μ, (fun n => (T n).information (Y n ω) -
      H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError

section EntropyAssembly

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable.{0, v} (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Index]
variable [∀ n, MeasurableSingletonClass (T n).Index]

local instance instFintypeIndexFinalAssembly (n : ℕ) : Fintype (T n).Index :=
  (T n).fintypeIndex

omit [IsProbabilityMeasure μ] in
/-- Projection of a product-Plancherel-distributed triple onto its first
coordinate has the single-index Plancherel law. -/
theorem measurePreserving_triple_left
    (hX : ∀ n, MeasurePreserving (X n) μ (T n).plancherelPMF.toMeasure) (n : ℕ) :
    MeasurePreserving (fun ω => (X n ω).1) μ (T n).indexPlancherelPMF.toMeasure :=
  (T n).measurePreserving_plancherel_fst.comp (hX n)

omit [IsProbabilityMeasure μ] in
/-- Projection onto the second coordinate has the single-index Plancherel law. -/
theorem measurePreserving_triple_middle
    (hX : ∀ n, MeasurePreserving (X n) μ (T n).plancherelPMF.toMeasure) (n : ℕ) :
    MeasurePreserving (fun ω => (X n ω).2.1) μ (T n).indexPlancherelPMF.toMeasure :=
  (T n).measurePreserving_plancherel_middle.comp (hX n)

omit [IsProbabilityMeasure μ] in
/-- Projection onto the third coordinate has the single-index Plancherel law. -/
theorem measurePreserving_triple_right
    (hX : ∀ n, MeasurePreserving (X n) μ (T n).plancherelPMF.toMeasure) (n : ℕ) :
    MeasurePreserving (fun ω => (X n ω).2.2) μ (T n).indexPlancherelPMF.toMeasure :=
  (T n).measurePreserving_plancherel_right.comp (hX n)

/-- The typical Kronecker package follows directly from the single strong
entropy law, without separately assuming its conclusion for three sequences. -/
theorem typical_kronecker_asymptotic_of_entropy_law
    (hX : ∀ n, MeasurePreserving (X n) μ (T n).plancherelPMF.toMeasure)
    {H : ℝ} (hEntropy : AlmostSurePlancherelEntropy.{u, v} T H) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (T n).kroneckerTV) =O[atTop] (fun n => (n : ℝ)⁻¹)) := by
  apply typical_kronecker_asymptotic_of_inputs T X hX
  · exact hEntropy (Ω := Ω) (μ := μ) (fun n ω => (X n ω).1)
      (measurePreserving_triple_left T X hX)
  · exact hEntropy (Ω := Ω) (μ := μ) (fun n ω => (X n ω).2.1)
      (measurePreserving_triple_middle T X hX)
  · exact hEntropy (Ω := Ω) (μ := μ) (fun n ω => (X n ω).2.2)
      (measurePreserving_triple_right T X hX)

end EntropyAssembly

namespace PartitionRealCharacterTable

variable {n : ℕ} (D : PartitionRealCharacterTable n)

/-- The same character table with its index type definitionally equal to
`Nat.Partition n`.  The remaining index equivalence is therefore trivial. -/
noncomputable def partitionIndexed : PartitionRealCharacterTable n where
  table := D.table.reindex D.indexEquiv
  indexEquiv := Equiv.refl _

@[simp] theorem partitionIndexed_degree (a : Nat.Partition n) :
    D.partitionIndexed.table.degree a = D.table.degree (D.indexEquiv.symm a) := rfl

@[simp] theorem partitionIndexed_coeff (a b c : Nat.Partition n) :
    D.partitionIndexed.table.coeff a b c =
      D.table.coeff (D.indexEquiv.symm a) (D.indexEquiv.symm b) (D.indexEquiv.symm c) := rfl

@[simp] theorem partitionIndexed_maxDegree :
    D.partitionIndexed.table.maxDegree = D.table.maxDegree :=
  D.table.maxDegree_reindex D.indexEquiv

@[simp] theorem partitionIndexed_maxCoeff :
    D.partitionIndexed.table.maxCoeff = D.table.maxCoeff :=
  D.table.maxCoeff_reindex D.indexEquiv

end PartitionRealCharacterTable

/-- The arbitrary-rank symmetric character table, indexed definitionally by
ordinary partitions. -/
noncomputable def symmetricPartitionIndexedTable (n : ℕ) : PartitionRealCharacterTable n :=
  (symmetricPartitionRealCharacterTable n).partitionIndexed

/-- Maximal Kronecker asymptotics stated directly for partition-indexed degrees
and coefficients. -/
theorem maximal_kronecker_asymptotic_partitionIndexed_of_inputs {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((symmetricPartitionIndexedTable n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ)) := by
  exact PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_inputs
    symmetricPartitionIndexedTable hM hP

/-- The same maximal reduction accepts the previously used Wedderburn-indexed
maximal-degree estimate; reindexing identifies the two maxima. -/
theorem maximal_kronecker_asymptotic_partitionIndexed_of_symmetric_inputs {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ)) := by
  apply maximal_kronecker_asymptotic_partitionIndexed_of_inputs (d := d) _ hP
  simpa only [symmetricPartitionIndexedTable,
    PartitionRealCharacterTable.partitionIndexed_maxDegree,
    symmetricPartitionRealCharacterTable] using hM

section PartitionTypical

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instPartitionIndexedMeasurableSpace (n : ℕ) :
    MeasurableSpace (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))

local instance instPartitionIndexedMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- Typical Kronecker asymptotics for random triples of ordinary partitions.
The three marginal entropy estimates are derived, not assumed separately. -/
theorem typical_kronecker_asymptotic_partitionIndexed_of_entropy_law
    (hX : ∀ n, MeasurePreserving (X n) μ
      (symmetricPartitionIndexedTable n).table.plancherelPMF.toMeasure)
    {H : ℝ}
    (hEntropy : AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (symmetricPartitionIndexedTable n).table) H) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (symmetricPartitionIndexedTable n).table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹)) := by
  exact typical_kronecker_asymptotic_of_entropy_law
    (fun n => (symmetricPartitionIndexedTable n).table) X hX hEntropy

/-- **Final Section 6 assembly.**  The maximal-degree estimate,
Hardy--Ramanujan, and the single Plancherel entropy law imply the complete
maximal/typical Kronecker package for the actual partition-indexed character
table.  The random triples may be coupled arbitrarily across ranks. -/
theorem kronecker_asymptotic_partitionIndexed_of_main_inputs
    (hX : ∀ n, MeasurePreserving (X n) μ
      (symmetricPartitionIndexedTable n).table.plancherelPMF.toMeasure)
    {d H : ℝ}
    (hM : (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ)))
    (hEntropy : AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (symmetricPartitionIndexedTable n).table) H) :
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
  exact ⟨maximal_kronecker_asymptotic_partitionIndexed_of_symmetric_inputs hM hP,
    typical_kronecker_asymptotic_partitionIndexed_of_entropy_law X hX hEntropy⟩

end PartitionTypical

end LargestTypicalDegrees
