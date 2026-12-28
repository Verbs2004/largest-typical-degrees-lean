import PlancherelBesselInterface

/-!
# Finite-vacuum-perturbation support of the infinite Bessel law

Singleton Bessel windows give the exact particle and hole probabilities.  A
triangular Tonelli argument and the accepted weighted Bessel-square identity
show that the nonnegative defect probabilities are summable.  The identity
`1-K_{-n-1,-n-1}=K_{nn}` disposes of the negative sites.  The first
Borel--Cantelli lemma then proves almost-sure finite perturbation of vacuum at
every real Bessel argument.  Zero net charge is not asserted here.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

lemma besselLocal_particle (x : ℝ) (i : ℤ) :
    let J : Finset ℤ := {i}
    let j : J := ⟨i, Finset.mem_singleton_self i⟩
    (besselFiniteDimensionalLaws x J).real {f | f j = true} =
      besselProjectionX i i x := by
  intro J j
  unfold besselFiniteDimensionalLaws besselLocalBooleanWindowMeasure
  change (((besselWindowPMF J x).map (configurationToLocalBool J)).toMeasure.real
    {f | f j = true}) = _
  rw [measureReal_def, PMF.toMeasure_map_apply _ _ _
    (measurable_configurationToLocalBool J) (Set.toFinite _).measurableSet]
  have hE : configurationToLocalBool J ⁻¹' {f | f j = true} =
      {S : Finset J | {j} ⊆ S} := by
    ext S
    simp [configurationToLocalBool]
  rw [hE]
  change (besselWindowPMF J x).toMeasure.real {S : Finset J | {j} ⊆ S} = _
  rw [pmfMeasureReal_required_besselWindow]
  simp [principalMinor_singleton, besselWindowKernel, j, J]

/-- Exact one-site particle probability under the infinite Bessel law. -/
theorem besselInfinite_particle (x : ℝ) (i : ℤ) :
    (besselInfiniteVolumeMeasure x).toMeasure.real {η | η i = true} =
      besselProjectionX i i x := by
  let J : Finset ℤ := {i}
  let j : J := ⟨i, Finset.mem_singleton_self i⟩
  have hmap := isProjectiveLimit_besselInfiniteVolumeMeasure x J
  change Measure.map (restrictBool J) (besselInfiniteVolumeMeasure x).toMeasure =
    besselFiniteDimensionalLaws x J at hmap
  calc
    (besselInfiniteVolumeMeasure x).toMeasure.real {η | η i = true} =
        ((besselInfiniteVolumeMeasure x).toMeasure.map (restrictBool J)).real
          {f | f j = true} := by
      simp only [measureReal_def]
      rw [Measure.map_apply (measurable_restrictBool J)
        (Set.toFinite _).measurableSet]
      rfl
    _ = (besselFiniteDimensionalLaws x J).real {f | f j = true} := by rw [hmap]
    _ = besselProjectionX i i x := besselLocal_particle x i

/-- Exact one-site hole probability under the infinite Bessel law. -/
theorem besselInfinite_hole (x : ℝ) (i : ℤ) :
    (besselInfiniteVolumeMeasure x).toMeasure.real {η | η i = false} =
      1 - besselProjectionX i i x := by
  have hset : {η : ℤ → Bool | η i = false} = {η | η i = true}ᶜ := by
    ext η
    cases h : η i <;> simp
  rw [hset, measureReal_compl (by measurability), besselInfinite_particle]
  simp

/-- The real probability of differing from vacuum at a site. -/
noncomputable def besselDefectProbability (x : ℝ) (i : ℤ) : ℝ :=
  if i < 0 then 1 - besselProjectionX i i x else besselProjectionX i i x

/-- The defect event has exactly the kernel-diagonal probability. -/
theorem besselInfinite_defect (x : ℝ) (i : ℤ) :
    (besselInfiniteVolumeMeasure x).toMeasure.real {η | η i ≠ vacuumBool i} =
      besselDefectProbability x i := by
  by_cases hi : i < 0
  · have hset : {η : ℤ → Bool | η i ≠ vacuumBool i} = {η | η i = false} := by
      ext η
      simp [vacuumBool, hi]
    rw [hset, besselInfinite_hole, besselDefectProbability, if_pos hi]
  · have hset : {η : ℤ → Bool | η i ≠ vacuumBool i} = {η | η i = true} := by
      ext η
      simp [vacuumBool, hi]
    rw [hset, besselInfinite_particle, besselDefectProbability, if_neg hi]

/-- Triangular reindexing of `ℕ × ℕ` by the sum of the coordinates. -/
def besselTriangleEquiv : (ℕ × ℕ) ≃ (Σ k : ℕ, Fin (k + 1)) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv q := by
    obtain ⟨k, ⟨i, hi⟩⟩ := q
    have hk : i + (k - i) = k := by omega
    apply Sigma.ext hk
    exact (Fin.heq_ext_iff (congrArg Nat.succ hk)).2 rfl

/-- The triangular Bessel-square array is summable: its diagonal fibers are
exactly the accepted weighted Bessel-square series. -/
lemma summable_besselTriangle (x : ℝ) :
    Summable (fun p : ℕ × ℕ => besselJ (p.1 + p.2 + 1) x ^ 2) := by
  let G : (Σ k : ℕ, Fin (k + 1)) → ℝ := fun q => besselJ (q.1 + 1) x ^ 2
  have hG : Summable G := by
    apply (summable_sigma_of_nonneg
      (fun q => sq_nonneg (besselJ (q.1 + 1) x))).2
    refine ⟨fun k => hasSum_fintype _ |>.summable, ?_⟩
    apply (summable_besselJ_weighted_sq x).congr
    intro k
    rw [tsum_fintype]
    simp
  have he : Summable (G ∘ besselTriangleEquiv) :=
    (besselTriangleEquiv.summable_iff).2 hG
  apply he.congr
  intro p
  rfl

/-- Summability of the nonnegative-site diagonal Bessel kernels. -/
lemma summable_besselProjectionX_natDiag (x : ℝ) :
    Summable (fun n : ℕ => besselProjectionX (n : ℤ) (n : ℤ) x) := by
  have hF := summable_besselTriangle x
  have h := (summable_prod_of_nonneg
    (f := fun p : ℕ × ℕ => besselJ (p.1 + p.2 + 1) x ^ 2)
    (fun p => sq_nonneg _)).1 hF
  apply h.2.congr
  intro n
  rw [besselProjectionX]
  apply tsum_congr
  intro a
  simp only [besselTail]
  have hi : ((n : ℤ) + ((a + 1 : ℕ) : ℤ)) = ((n + a + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hi]
  change besselJ (n + a + 1) x ^ 2 = besselJ (n + a + 1) x * besselJ (n + a + 1) x
  ring

lemma besselJZ_negSucc_sq (n : ℕ) (x : ℝ) :
    (besselJZ (Int.negSucc n) x) ^ 2 = besselJ (n + 1) x ^ 2 := by
  simp only [besselJZ_negSucc, mul_pow]
  rw [← pow_mul]
  simp [mul_comm]

/-- Negative vacuum defects are exactly the shifted positive Bessel tails. -/
theorem one_sub_besselProjectionX_negSucc (n : ℕ) (x : ℝ) :
    1 - besselProjectionX (Int.negSucc n) (Int.negSucc n) x =
      besselProjectionX (n : ℤ) (n : ℤ) x := by
  have h := bessel_gram_decomposition (Int.negSucc n) (Int.negSucc n) x
  simp at h
  have hc : 1 - besselProjectionX (Int.negSucc n) (Int.negSucc n) x =
      besselFullTerm (Int.negSucc n) (Int.negSucc n) x 0 +
        besselNegativePart (Int.negSucc n) (Int.negSucc n) x := by
    linarith
  rw [hc, besselProjectionX]
  rw [(summable_besselTail_mul (n : ℤ) (n : ℤ) x).tsum_eq_zero_add]
  congr 1
  · simp only [besselFullTerm, zero_add]
    rw [← pow_two, ← pow_two, besselJZ_negSucc_sq]
    rfl
  · apply tsum_congr
    intro a
    have hi : Int.negSucc a + Int.negSucc n = Int.negSucc (a + n + 1) := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    simp only [besselNegativePart, besselFullTerm, besselTail]
    rw [hi]
    have hn : (n : ℤ) + (((a + 1 + 1 : ℕ) : ℤ)) =
        ((a + n + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hn]
    change besselJZ (Int.negSucc (a + n + 1)) x *
        besselJZ (Int.negSucc (a + n + 1)) x =
      besselJ (a + n + 2) x * besselJ (a + n + 2) x
    rw [← pow_two, ← pow_two, besselJZ_negSucc_sq]

/-- The bilateral defect probabilities are summable. -/
theorem summable_besselDefectProbability (x : ℝ) :
    Summable (besselDefectProbability x) := by
  apply summable_int_iff_summable_nat_and_neg.2
  constructor
  · apply (summable_besselProjectionX_natDiag x).congr
    intro n
    simp [besselDefectProbability]
  · apply (summable_nat_add_iff
      (f := fun n : ℕ => besselDefectProbability x (-(n : ℤ))) 1).1
    apply (summable_besselProjectionX_natDiag x).congr
    intro n
    have hi : (-((n + 1 : ℕ) : ℤ)) = Int.negSucc n := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    rw [hi]
    simp only [besselDefectProbability, Int.negSucc_lt_zero, if_pos,
      one_sub_besselProjectionX_negSucc]

/-- **Almost-sure finite perturbation of vacuum for every Bessel argument.**
This does not yet assert zero net charge or the Plancherel identification. -/
theorem ae_finite_mayaPerturbation_bessel (x : ℝ) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure x).toMeasure,
      {i | η i ≠ vacuumBool i}.Finite := by
  let s : ℤ → Set (ℤ → Bool) := fun i => {η | η i ≠ vacuumBool i}
  have hreal : Summable fun i =>
      (besselInfiniteVolumeMeasure x).toMeasure.real (s i) := by
    apply (summable_besselDefectProbability x).congr
    intro i
    exact (besselInfinite_defect x i).symm
  have heq : (fun i => (besselInfiniteVolumeMeasure x).toMeasure (s i)) =
      (fun i => ENNReal.ofReal ((besselInfiniteVolumeMeasure x).toMeasure.real (s i))) := by
    funext i
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have htop : ∑' i, (besselInfiniteVolumeMeasure x).toMeasure (s i) ≠ ∞ := by
    rw [heq]
    exact hreal.tsum_ofReal_ne_top
  exact ae_finite_setOfPred_mem htop

end LargestTypicalDegrees.PlancherelMaya
