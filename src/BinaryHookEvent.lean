import GlobalFiberIdentification
import GeneralArcsineHookDensity

/-!
# Fixed-lag events and their conditional-integral evaluation
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat

namespace LargestTypicalDegrees

/-- A hole at zero and a particle at lag `k`, on binary configurations. -/
def binaryHookEvent (k : ℕ) : Set BinaryConfiguration := binaryToEta ⁻¹' hookEvent k

lemma isClopen_hookEvent (k : ℕ) : IsClopen (hookEvent k) := by
  have h₀ : IsClopen {η : ℤ → ℤ | η 0 = 0} :=
    (isClopen_discrete {0}).preimage (continuous_apply 0)
  have h₁ : IsClopen {η : ℤ → ℤ | η (k : ℤ) = 1} :=
    (isClopen_discrete {1}).preimage (continuous_apply (k : ℤ))
  exact h₀.inter h₁

lemma isClopen_binaryHookEvent (k : ℕ) : IsClopen (binaryHookEvent k) :=
  (isClopen_hookEvent k).preimage continuous_binaryToEta

lemma measurableSet_binaryHookEvent (k : ℕ) : MeasurableSet (binaryHookEvent k) :=
  (isClopen_binaryHookEvent k).2.measurableSet

lemma mem_binaryHookEvent (k : ℕ) (ω : BinaryConfiguration) :
    ω ∈ binaryHookEvent k ↔ ω 0 = 0 ∧ ω (k : ℤ) = 1 := by
  change (((ω 0 : ℕ) : ℤ) = 0 ∧ ((ω (k : ℤ) : ℕ) : ℤ) = 1) ↔ _
  have hzero : (((ω 0 : ℕ) : ℤ) = 0) ↔ ω 0 = 0 := by
    constructor
    · intro h
      have h' : (ω 0).val = 0 := by exact_mod_cast h
      apply Fin.ext
      simpa using h'
    · intro h
      rw [h]
      simp
  have hone : (((ω (k : ℤ) : ℕ) : ℤ) = 1) ↔ ω (k : ℤ) = 1 := by
    constructor
    · intro h
      have h' : (ω (k : ℤ)).val = 1 := by exact_mod_cast h
      apply Fin.ext
      simpa using h'
    · intro h
      rw [h]
      simp
  rw [hzero, hone]

lemma sturmBinaryLaw_hookEvent {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sturmBinaryLaw p (binaryHookEvent k) = ENNReal.ofReal (sturmHookDensity p k) := by
  rw [← sturmLaw_hookEvent k hp0, ← binaryToEta_sturmBinaryLaw hp0 hp1,
    Measure.map_apply measurable_binaryToEta (measurableSet_hookEvent k)]
  rfl

lemma sturmBinaryLaw_real_hookEvent {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sturmBinaryLaw p).real (binaryHookEvent k) = sturmHookDensity p k := by
  rw [measureReal_def, sturmBinaryLaw_hookEvent k hp0 hp1,
    ENNReal.toReal_ofReal (sturmHookDensity_nonneg k hp0 hp1)]

lemma sturmBinaryLaw_real_hookEvent_arcsine (k : ℕ) (x : ℝ) :
    (sturmBinaryLaw (arcsineDensity x)).real (binaryHookEvent k) =
      sturmHookDensity (arcsineDensity x) k :=
  sturmBinaryLaw_real_hookEvent k (arcsineDensity_nonneg x) (arcsineDensity_le_one x)

/-- The normalized local fixed-lag limit, written as a Bochner integral on the
compact position subtype. -/
noncomputable def centralHookLimit (C : ℝ) (k : ℕ) : ℝ :=
  ∫ x : LocalPosition C, sturmHookDensity (arcsineDensity x) k ∂localUniformMeasure C

/-- The fixed-lag probability of a joint law whose first marginal and
conditional fibers have been identified. -/
theorem measureReal_univ_prod_binaryHookEvent_of_fibers
    {C : ℝ} [Fact (0 < C)]
    {ρ : Measure (LocalPosition C × BinaryConfiguration)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = localUniformMeasure C)
    (hae : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ρ.condKernel x = sturmBinaryLaw (arcsineDensity x)) (k : ℕ) :
    ρ.real (Set.univ ×ˢ binaryHookEvent k) = centralHookLimit C k := by
  have hInt : IntegrableOn (fun _ : LocalPosition C × BinaryConfiguration => (1 : ℝ))
      (Set.univ ×ˢ binaryHookEvent k) ρ := integrableOn_const
  have h := Measure.setIntegral_condKernel_univ_left (ρ := ρ)
    (measurableSet_binaryHookEvent k) hInt
  rw [hfst] at h
  calc
    ρ.real (Set.univ ×ˢ binaryHookEvent k) =
        ∫ _ in Set.univ ×ˢ binaryHookEvent k, (1 : ℝ) ∂ρ := by simp
    _ = ∫ x, ∫ _ in binaryHookEvent k, (1 : ℝ) ∂ρ.condKernel x
        ∂localUniformMeasure C := h.symm
    _ = ∫ x, (ρ.condKernel x).real (binaryHookEvent k) ∂localUniformMeasure C := by simp
    _ = ∫ x, (sturmBinaryLaw (arcsineDensity x)).real (binaryHookEvent k)
        ∂localUniformMeasure C := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx]
    _ = centralHookLimit C k := by
      simp only [sturmBinaryLaw_real_hookEvent_arcsine, centralHookLimit]

/-- The same limit as normalized Lebesgue measure on the real interval. -/
theorem centralHookLimit_eq_normalized_setIntegral {C : ℝ} [Fact (0 < C)] (k : ℕ) :
    centralHookLimit C k =
      ((2 * C : ℝ)⁻¹) * ∫ x in Set.Icc (-C) C,
        sturmHookDensity (arcsineDensity x) k := by
  have huniv : (volume (Set.univ : Set (LocalPosition C))) = volume (Set.Icc (-C) C) :=
    Measure.Subtype.volume_univ nullMeasurableSet_Icc
  have hsub : (∫ x : LocalPosition C, sturmHookDensity (arcsineDensity x) k
      ∂(Measure.comap Subtype.val (volume : Measure ℝ))) =
      ∫ x in Set.Icc (-C) C, sturmHookDensity (arcsineDensity x) k :=
    integral_subtype_comap (α := ℝ) (μ := (volume : Measure ℝ))
      (s := Set.Icc (-C) C) measurableSet_Icc
      (fun x => sturmHookDensity (arcsineDensity x) k)
  rw [centralHookLimit, localUniformMeasure, integral_smul_measure, huniv, Real.volume_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith [Fact.out (p := (0 : ℝ) < C)]),
    volume_set_coe_def, hsub]
  simp only [smul_eq_mul]
  congr 2
  ring

end LargestTypicalDegrees
