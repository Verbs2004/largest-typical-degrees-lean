import CentralEmpirical
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-site shift averages for concrete empirical laws
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

/-- The empirical shift-average difference tends to zero.  The proof uses
only the finite shifted-sum identity, `1/t → 0`, and `R → ∞`. -/
theorem tendsto_centralEmpiricalLaw_integral_shift_sub
    {C : ℝ} [Fact (0 < C)] (η : ℕ → ℤ → ℤ) (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hpos : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ) :
    Tendsto (fun n =>
      (∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) -
      ∫ z, g z ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 3) hε3
  have htδ : ∀ᶠ n in atTop, |(1 : ℝ) / t n| < δ := by
    have h := (Metric.tendsto_atTop.mp ht0.abs) δ hδ
    simpa using h
  have hnorm : Tendsto (fun n => ‖g‖ / (R n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ‖g‖).comp hRtop
  have hnorm' : ∀ᶠ n in atTop, ‖g‖ / (R n : ℝ) < ε / 3 := by
    have h := (Metric.tendsto_atTop.mp hnorm) (ε / 3) hε3
    simpa [Real.dist_eq] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htδ.and hnorm')
  refine ⟨N, fun n hn => ?_⟩
  have htn := (hN n hn).1
  have hRn := (hN n hn).2
  let A := centralSample (R n)
  let c : ℝ := (2 * (R n : ℝ))⁻¹
  have hUV (a : ℤ) (ha : a ∈ A) :
      |g (localBinaryShift (centralObservation C (t n) (η n) a)) -
        g (centralObservation C (t n) (η n) (a + 1))| < ε / 3 := by
    have ha' : a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) := by
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    have ha₁' : a + 1 ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) := by
      rw [Finset.mem_Icc]
      have ha₀ := Finset.mem_Ico.mp ha
      omega
    have hd := dist_localBinaryShift_centralObservation (η := η n) (hpos n a ha')
      (hpos n (a + 1) ha₁') (ne_of_gt (ht n))
    have hg := hgδ (show dist (localBinaryShift (centralObservation C (t n) (η n) a))
      (centralObservation C (t n) (η n) (a + 1)) < δ by rw [hd]; exact htn)
    simpa [Real.dist_eq] using hg
  have hshiftInt :
      (∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) =
      ∫ z, g (localBinaryShift z)
        ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _) := by
    exact integral_map_of_stronglyMeasurable measurable_localBinaryShift g.continuous.stronglyMeasurable
  have hsum := sum_centralSample_shift (R n) (fun a => g (centralObservation C (t n) (η n) a))
  have hD :
      (∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) -
        ∫ z, g z ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _) =
      c * ((∑ a ∈ A,
        (g (localBinaryShift (centralObservation C (t n) (η n) a)) -
          g (centralObservation C (t n) (η n) (a + 1)))) +
        (g (centralObservation C (t n) (η n) (R n)) -
          g (centralObservation C (t n) (η n) (-(R n : ℤ))))) := by
    rw [hshiftInt,
      integral_centralEmpiricalLaw (g := fun z => g (localBinaryShift z))
        (hg := (g.continuous.comp continuous_localBinaryShift).stronglyMeasurable),
      integral_centralEmpiricalLaw (g := g) (hg := g.continuous.stronglyMeasurable)]
    change c * (∑ a ∈ A, g (localBinaryShift (centralObservation C (t n) (η n) a))) -
      c * (∑ a ∈ A, g (centralObservation C (t n) (η n) a)) = _
    calc
      _ = c * (((∑ a ∈ A, g (localBinaryShift (centralObservation C (t n) (η n) a))) -
          (∑ a ∈ A, g (centralObservation C (t n) (η n) (a + 1)))) +
          ((∑ a ∈ A, g (centralObservation C (t n) (η n) (a + 1))) -
          (∑ a ∈ A, g (centralObservation C (t n) (η n) a)))) := by ring
      _ = c * ((∑ a ∈ A,
          (g (localBinaryShift (centralObservation C (t n) (η n) a)) -
            g (centralObservation C (t n) (η n) (a + 1)))) +
          (g (centralObservation C (t n) (η n) (R n)) -
            g (centralObservation C (t n) (η n) (-(R n : ℤ))))) := by
        rw [Finset.sum_sub_distrib, hsum]
        dsimp [A]
        ring
  have herr : |∑ a ∈ A,
      (g (localBinaryShift (centralObservation C (t n) (η n) a)) -
        g (centralObservation C (t n) (η n) (a + 1)))| ≤ (A.card : ℝ) * (ε / 3) := by
    calc
      _ ≤ ∑ a ∈ A, |g (localBinaryShift (centralObservation C (t n) (η n) a)) -
          g (centralObservation C (t n) (η n) (a + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A, ε / 3 := Finset.sum_le_sum (fun a ha => (hUV a ha).le)
      _ = (A.card : ℝ) * (ε / 3) := by simp
  have hend : |g (centralObservation C (t n) (η n) (R n)) -
      g (centralObservation C (t n) (η n) (-(R n : ℤ)))| ≤ 2 * ‖g‖ := by
    calc
      _ ≤ |g (centralObservation C (t n) (η n) (R n))| +
          |g (centralObservation C (t n) (η n) (-(R n : ℤ)))| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
      _ = 2 * ‖g‖ := by ring
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hDabs :
      |(∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) -
        ∫ z, g z ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _)| ≤
        c * ((A.card : ℝ) * (ε / 3) + 2 * ‖g‖) := by
    rw [hD, abs_mul, abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    exact (abs_add_le _ _).trans (add_le_add herr hend)
  have hid : c * ((A.card : ℝ) * (ε / 3) + 2 * ‖g‖) = ε / 3 + ‖g‖ / (R n : ℝ) := by
    dsimp [c, A]
    rw [centralSample_card]
    push_cast
    have hRne : (R n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hR n))
    field_simp [hRne]
    <;> ring
  have hfinal := hDabs.trans_eq hid
  have hlt : |(∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) -
      ∫ z, g z ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _)| < ε := by
    linarith
  simpa [Real.dist_eq] using hlt

end LargestTypicalDegrees
