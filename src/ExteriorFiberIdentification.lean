import LocalUniform
import ConditionalFibers

/-!
# Exterior vacuum conditional fibers
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat

namespace LargestTypicalDegrees

/-- Failure of the right all-zero vacuum at one coordinate. -/
def binaryRightVacuumBadSet (C : ℝ) (r : ℤ) (κ : ℝ) :
    Set (LocalPosition C × BinaryConfiguration) :=
  {z | 2 + κ < (z.1 : ℝ) ∧ z.2 r = 1}

/-- Failure of the left all-one vacuum at one coordinate. -/
def binaryLeftVacuumBadSet (C : ℝ) (r : ℤ) (κ : ℝ) :
    Set (LocalPosition C × BinaryConfiguration) :=
  {z | (z.1 : ℝ) < -2 - κ ∧ z.2 r = 0}

lemma isOpen_binaryRightVacuumBadSet (C : ℝ) (r : ℤ) (κ : ℝ) :
    IsOpen (binaryRightVacuumBadSet C r κ) := by
  have hx : Continuous (fun z : LocalPosition C × BinaryConfiguration => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt continuous_const hx).inter
    ((isOpen_discrete {1}).preimage ((continuous_apply r).comp continuous_snd))

lemma isOpen_binaryLeftVacuumBadSet (C : ℝ) (r : ℤ) (κ : ℝ) :
    IsOpen (binaryLeftVacuumBadSet C r κ) := by
  have hx : Continuous (fun z : LocalPosition C × BinaryConfiguration => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt hx continuous_const).inter
    ((isOpen_discrete {0}).preimage ((continuous_apply r).comp continuous_snd))

lemma sturmBinaryLaw_zero :
    sturmBinaryLaw 0 = Measure.dirac (fun _ => (0 : Fin 2)) := by
  unfold sturmBinaryLaw
  rw [sturmLaw_zero, Measure.map_dirac]
  exact congrArg (fun ω : BinaryConfiguration => Measure.dirac ω) (by
    funext j
    simp [etaToBinary])

lemma sturmBinaryLaw_one :
    sturmBinaryLaw 1 = Measure.dirac (fun _ => (1 : Fin 2)) := by
  unfold sturmBinaryLaw
  rw [sturmLaw_one, Measure.map_dirac]
  exact congrArg (fun ω : BinaryConfiguration => Measure.dirac ω) (by
    funext j
    simp [etaToBinary])

lemma eq_dirac_of_ae_eq_const {μ : Measure BinaryConfiguration} [IsProbabilityMeasure μ]
    {ω₀ : BinaryConfiguration} (h : ∀ᵐ ω ∂μ, ω = ω₀) : μ = Measure.dirac ω₀ := by
  calc
    μ = Measure.map id μ := by simp
    _ = Measure.map (fun _ => ω₀) μ := Measure.map_congr (by filter_upwards [h] with ω hω; exact hω)
    _ = Measure.dirac ω₀ := by rw [Measure.map_const]; simp

/-- Right exterior fibers are the all-zero vacuum, hence `sturmBinaryLaw 0`. -/
theorem ae_condKernel_eq_zero_sturmBinaryLaw_of_rightVacuum_null
    {C : ℝ} [Fact (0 < C)]
    {ρ : Measure (LocalPosition C × BinaryConfiguration)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = localUniformMeasure C)
    (hbad : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      ρ (binaryRightVacuumBadSet C r (κ : ℝ)) = 0) :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      2 < (x : ℝ) → ρ.condKernel x = sturmBinaryLaw 0 := by
  have hmargin (r : ℤ) (κ : ℚ) (hκ : 0 < κ) :
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        2 + (κ : ℝ) < (x : ℝ) → ρ.condKernel x {ω | ω r = 1} = 0 := by
    have hS : MeasurableSet (binaryRightVacuumBadSet C r (κ : ℝ)) :=
      (isOpen_binaryRightVacuumBadSet C r (κ : ℝ)).measurableSet
    have hz := ae_condKernel_section_eq_zero_of_measure_zero hS (hbad r κ hκ)
    rw [hfst] at hz
    filter_upwards [hz] with x hx hreg
    have hsec : Prod.mk x ⁻¹' binaryRightVacuumBadSet C r (κ : ℝ) = {ω | ω r = 1} := by
      ext ω
      simp [binaryRightVacuumBadSet, hreg]
    rwa [hsec] at hx
  have hrational (r : ℤ) : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ∀ κ : ℚ, 0 < κ → 2 + (κ : ℝ) < (x : ℝ) → ρ.condKernel x {ω | ω r = 1} = 0 := by
    rw [ae_all_iff]
    intro κ
    by_cases hκ : 0 < κ
    · filter_upwards [hmargin r κ hκ] with x hx
      exact fun _ => hx
    · filter_upwards [] with x
      exact fun hκ' => (hκ hκ').elim
  have hone (r : ℤ) : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      2 < (x : ℝ) → ρ.condKernel x {ω | ω r = 1} = 0 := by
    filter_upwards [hrational r] with x hq hx
    obtain ⟨κ : ℚ, hκ0, hκlt⟩ := exists_rat_btwn (K := ℝ) (show 0 < (x : ℝ) - 2 by linarith)
    have hκ0' : 0 < κ := by exact_mod_cast hκ0
    exact hq κ hκ0' (by linarith)
  have hall : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ∀ r : ℤ, 2 < (x : ℝ) → ρ.condKernel x {ω | ω r = 1} = 0 := by
    rw [ae_all_iff]
    exact hone
  filter_upwards [hall] with x hx hx2
  rw [sturmBinaryLaw_zero]
  apply eq_dirac_of_ae_eq_const
  have hae : ∀ᵐ ω ∂ρ.condKernel x, ∀ r, ω r = 0 := by
    rw [ae_all_iff]
    intro r
    rw [ae_iff]
    have hset : {ω : BinaryConfiguration | ¬ω r = 0} = {ω | ω r = 1} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      have hv : (ω r).val < 2 := (ω r).isLt
      omega
    rw [hset]
    exact hx r hx2
  filter_upwards [hae] with ω hω
  funext r
  exact hω r

/-- Left exterior fibers are the all-one vacuum, hence `sturmBinaryLaw 1`. -/
theorem ae_condKernel_eq_one_sturmBinaryLaw_of_leftVacuum_null
    {C : ℝ} [Fact (0 < C)]
    {ρ : Measure (LocalPosition C × BinaryConfiguration)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = localUniformMeasure C)
    (hbad : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      ρ (binaryLeftVacuumBadSet C r (κ : ℝ)) = 0) :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      (x : ℝ) < -2 → ρ.condKernel x = sturmBinaryLaw 1 := by
  have hmargin (r : ℤ) (κ : ℚ) (hκ : 0 < κ) :
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (x : ℝ) < -2 - (κ : ℝ) → ρ.condKernel x {ω | ω r = 0} = 0 := by
    have hS : MeasurableSet (binaryLeftVacuumBadSet C r (κ : ℝ)) :=
      (isOpen_binaryLeftVacuumBadSet C r (κ : ℝ)).measurableSet
    have hz := ae_condKernel_section_eq_zero_of_measure_zero hS (hbad r κ hκ)
    rw [hfst] at hz
    filter_upwards [hz] with x hx hreg
    have hsec : Prod.mk x ⁻¹' binaryLeftVacuumBadSet C r (κ : ℝ) = {ω | ω r = 0} := by
      ext ω
      simp [binaryLeftVacuumBadSet, hreg]
    rwa [hsec] at hx
  have hrational (r : ℤ) : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ∀ κ : ℚ, 0 < κ → (x : ℝ) < -2 - (κ : ℝ) → ρ.condKernel x {ω | ω r = 0} = 0 := by
    rw [ae_all_iff]
    intro κ
    by_cases hκ : 0 < κ
    · filter_upwards [hmargin r κ hκ] with x hx
      exact fun _ => hx
    · filter_upwards [] with x
      exact fun hκ' => (hκ hκ').elim
  have hone (r : ℤ) : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      (x : ℝ) < -2 → ρ.condKernel x {ω | ω r = 0} = 0 := by
    filter_upwards [hrational r] with x hq hx
    obtain ⟨κ : ℚ, hκ0, hκlt⟩ := exists_rat_btwn (K := ℝ) (show 0 < -2 - (x : ℝ) by linarith)
    have hκ0' : 0 < κ := by exact_mod_cast hκ0
    exact hq κ hκ0' (by linarith)
  have hall : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ∀ r : ℤ, (x : ℝ) < -2 → ρ.condKernel x {ω | ω r = 0} = 0 := by
    rw [ae_all_iff]
    exact hone
  filter_upwards [hall] with x hx hx2
  rw [sturmBinaryLaw_one]
  apply eq_dirac_of_ae_eq_const
  have hae : ∀ᵐ ω ∂ρ.condKernel x, ∀ r, ω r = 1 := by
    rw [ae_all_iff]
    intro r
    rw [ae_iff]
    have hset : {ω : BinaryConfiguration | ¬ω r = 1} = {ω | ω r = 0} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      have hv : (ω r).val < 2 := (ω r).isLt
      omega
    rw [hset]
    exact hx r hx2
  filter_upwards [hae] with ω hω
  funext r
  exact hω r

end LargestTypicalDegrees
