import BooCountableLEnsemble
import BooFiniteLEnsemble

/-!
# Truncation limits for BOO generating functions

Finite-window `L`-ensemble generating sums are compared with the normalized
countable BOO series.  The partition function is a cofinal subsequence of the
proved unconditional sum.  Every fixed tilt has a uniform summable majorant.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Variables on a fixed coordinate window, extended by one elsewhere. -/
def globalExtendWindowVariables (I : Finset ℤ) (z : I → ℝ) (j : ℤ) : ℝ :=
  if h : j ∈ I then z ⟨j, h⟩ else 1

lemma globalExtendWindowVariables_mem (I : Finset ℤ) (z : I → ℝ) (j : I) :
    globalExtendWindowVariables I z j.1 = z j := by
  simp [globalExtendWindowVariables, j.2]

lemma globalExtendWindowVariables_not_mem (I : Finset ℤ) (z : I → ℝ) {j : ℤ}
    (hj : j ∉ I) : globalExtendWindowVariables I z j = 1 := by
  simp [globalExtendWindowVariables, hj]

/-- Restriction of a global finite configuration to a coordinate window,
without a finite-ambient-type assumption. -/
def globalWindowRestriction (I S : Finset ℤ) : Finset I := S.subtype (fun j => j ∈ I)

/-- Configurations on a finite site subtype are equivalent to global subsets
of its powerset. -/
noncomputable def finsetWindowEquiv (F : Finset ℤ) :
    Finset F ≃ {T : Finset ℤ // T ∈ F.powerset} where
  toFun S := ⟨S.map (Function.Embedding.subtype _), Finset.mem_powerset.mpr (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.2)⟩
  invFun T := T.1.subtype (fun i => i ∈ F)
  left_inv S := by
    ext i
    simp
  right_inv T := by
    apply Subtype.ext
    change (T.1.subtype (fun i => i ∈ F)).map (Function.Embedding.subtype _) = T.1
    rw [Finset.subtype_map]
    exact Finset.filter_eq_self.mpr (Finset.mem_powerset.mp T.2)

/-- The embedded and global descriptions of an inclusion-window restriction
are identical. -/
lemma restrictToEmbedding_booWindow_eq (I F : Finset ℤ) (hIF : I ⊆ F) (S : Finset F) :
    restrictToEmbedding (booWindowEmbedding hIF) S =
      globalWindowRestriction I (S.map (Function.Embedding.subtype _)) := by
  ext i
  simp only [restrictToEmbedding, globalWindowRestriction, Finset.mem_preimage,
    Finset.mem_subtype, booWindowEmbedding]
  constructor
  · intro hi
    exact Finset.mem_map.mpr ⟨booWindowEmbedding hIF i, hi, rfl⟩
  · intro hi
    obtain ⟨x, hxS, hx⟩ := Finset.mem_map.mp hi
    have hxi : x = booWindowEmbedding hIF i := by
      apply Subtype.ext
      exact hx
    rwa [hxi] at hxS

/-- Reindexing finite BOO minor sums as powerset sums. -/
lemma sum_booFiniteMinor_eq_powerset (t : ℝ≥0) (F : Finset ℤ) :
    (∑ S : Finset F, booGlobalMinorWeight t (S.map (Function.Embedding.subtype _))) =
      ∑ T ∈ F.powerset, booGlobalMinorWeight t T := by
  let E := finsetWindowEquiv F
  calc
    (∑ S : Finset F, booGlobalMinorWeight t (S.map (Function.Embedding.subtype _))) =
        ∑ U : {T : Finset ℤ // T ∈ F.powerset}, booGlobalMinorWeight t U.1 := by
      exact Fintype.sum_equiv E
        (fun S => booGlobalMinorWeight t (S.map (Function.Embedding.subtype _)))
        (fun U => booGlobalMinorWeight t U.1) (fun _ => rfl)
    _ = ∑ T ∈ F.powerset, booGlobalMinorWeight t T := by
      exact (Finset.sum_subtype F.powerset (fun _ => Iff.rfl)
        (fun T => booGlobalMinorWeight t T)).symm

/-- The finite BOO partition function as a global powerset sum. -/
theorem det_one_add_booLWindow_eq_sum_powerset (t : ℝ≥0) (F : Finset ℤ) :
    (1 + booLWindow (t : ℝ) F).det = ∑ T ∈ F.powerset, booGlobalMinorWeight t T := by
  rw [← sum_lEnsembleWeight (booLWindow (t : ℝ) F)]
  change (∑ S : Finset F, principalMinor (booLWindow (t : ℝ) F) S) = _
  simp_rw [principalMinor_booLWindow_eq_global]
  exact sum_booFiniteMinor_eq_powerset t F

/-- Finite powersets are cofinal among finite collections of configurations. -/
lemma tendsto_finset_powerset_atTop :
    Tendsto (fun F : Finset ℤ => F.powerset) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro A
  let G := A.biUnion id
  refine ⟨G, ?_⟩
  intro F hGF T hTA
  apply Finset.mem_powerset.mpr
  exact (Finset.subset_biUnion_of_mem id hTA).trans hGF

/-- **Partition-function convergence for finite BOO windows.** -/
theorem tendsto_det_one_add_booLWindow (t : ℝ≥0) :
    Tendsto (fun F : Finset ℤ => (1 + booLWindow (t : ℝ) F).det) atTop
      (𝓝 (Real.exp ((t : ℝ) ^ 2))) := by
  have h := hasSum_booGlobalMinorWeight t
  change Tendsto (fun A : Finset (Finset ℤ) => ∑ S ∈ A, booGlobalMinorWeight t S)
    atTop (𝓝 (Real.exp ((t : ℝ) ^ 2))) at h
  have hc := h.comp tendsto_finset_powerset_atTop
  apply hc.congr'
  apply Filter.Eventually.of_forall
  intro F
  exact (det_one_add_booLWindow_eq_sum_powerset t F).symm

/-- Every finite BOO partition function is at least one. -/
lemma one_le_det_one_add_booLWindow (t : ℝ≥0) (F : Finset ℤ) :
    1 ≤ (1 + booLWindow (t : ℝ) F).det := by
  rw [← sum_lEnsembleWeight (booLWindow (t : ℝ) F)]
  change 1 ≤ ∑ S : Finset F, principalMinor (booLWindow (t : ℝ) F) S
  have hempty : principalMinor (booLWindow (t : ℝ) F) ∅ = 1 := by
    simp [principalMinor]
  rw [← hempty]
  exact Finset.single_le_sum
    (fun S _ => principalMinor_booLWindow_nonneg (t : ℝ) F S) (Finset.mem_univ ∅)

/-- The tilt product depends only on the coordinates in the window. -/
lemma prod_globalWindowRestriction (I S : Finset ℤ) (z : I → ℝ) :
    (∏ j ∈ globalWindowRestriction I S, z j) = ∏ j ∈ S, globalExtendWindowVariables I z j := by
  classical
  have hleft : (∏ j ∈ globalWindowRestriction I S, z j) =
      ∏ j ∈ globalWindowRestriction I S, globalExtendWindowVariables I z j.1 := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [globalExtendWindowVariables_mem]
  rw [hleft, globalWindowRestriction, Finset.prod_subtype_eq_prod_filter,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hjI : j ∈ I
  · simp [hjI, globalExtendWindowVariables]
  · simp [hjI, globalExtendWindowVariables]

/-- A fixed tilt is uniformly bounded over all configurations. -/
lemma abs_prod_globalExtendWindowVariables_le (I S : Finset ℤ) (z : I → ℝ) :
    |∏ j ∈ S, globalExtendWindowVariables I z j| ≤ ∏ i : I, max 1 |z i| := by
  rw [← prod_globalWindowRestriction, Finset.abs_prod]
  calc
    (∏ j ∈ globalWindowRestriction I S, |z j|) ≤
        ∏ j ∈ globalWindowRestriction I S, max 1 |z j| := by
      apply Finset.prod_le_prod
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        exact le_max_right _ _
    _ ≤ ∏ i : I, max 1 |z i| := by
      apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      · intro j hj
        exact le_trans zero_le_one (le_max_left _ _)
      · intro j hjI hjT
        exact le_max_left _ _

lemma booTiltConstant_nonneg (I : Finset ℤ) (z : I → ℝ) :
    0 ≤ ∏ i : I, max 1 |z i| := by
  exact Finset.prod_nonneg (fun i _ => le_trans zero_le_one (le_max_left _ _))

/-- Normalized BOO weight truncated to a finite site window. -/
noncomputable def booTruncatedRealWeight (t : ℝ≥0) (F : Finset ℤ) (S : Finset ℤ) : ℝ :=
  if S ∈ F.powerset then
    booGlobalMinorWeight t S / (1 + booLWindow (t : ℝ) F).det else 0

/-- Pointwise convergence of truncated normalized BOO weights. -/
theorem tendsto_booTruncatedRealWeight (t : ℝ≥0) (I S : Finset ℤ) :
    Tendsto (fun F : Finset ℤ => booTruncatedRealWeight t (F ∪ I) S) atTop
      (𝓝 (booGlobalRealWeight t S)) := by
  have hev : ∀ᶠ F : Finset ℤ in atTop, S ∈ (F ∪ I).powerset := by
    apply eventually_atTop.2
    refine ⟨S, ?_⟩
    intro F hSF
    apply Finset.mem_powerset.mpr
    exact hSF.trans Finset.subset_union_left
  have hevEq : (fun F : Finset ℤ => booTruncatedRealWeight t (F ∪ I) S) =ᶠ[atTop]
      (fun F => booGlobalMinorWeight t S / (1 + booLWindow (t : ℝ) (F ∪ I)).det) := by
    filter_upwards [hev] with F hF
    exact if_pos hF
  have hZ := (tendsto_det_one_add_booLWindow t).comp (tendsto_union_window_atTop I)
  have hdiv := (tendsto_const_nhds (x := booGlobalMinorWeight t S)).div hZ
    (Real.exp_ne_zero _)
  have heq : booGlobalMinorWeight t S / Real.exp ((t : ℝ) ^ 2) =
      booGlobalRealWeight t S := by
    unfold booGlobalRealWeight
    apply (div_eq_iff (Real.exp_ne_zero _)).2
    calc
      booGlobalMinorWeight t S = booGlobalMinorWeight t S *
          (Real.exp (-(t : ℝ) ^ 2) * Real.exp ((t : ℝ) ^ 2)) := by
        rw [← Real.exp_add]
        simp
      _ = Real.exp (-(t : ℝ) ^ 2) * booGlobalMinorWeight t S *
          Real.exp ((t : ℝ) ^ 2) := by ring
  rw [heq] at hdiv
  exact hdiv.congr' hevEq.symm

/-- Uniform summable bound for every truncated tilted summand. -/
lemma norm_booTruncatedRealWeight_mul_tilt_le (t : ℝ≥0) (F I : Finset ℤ)
    (z : I → ℝ) (S : Finset ℤ) :
    ‖booTruncatedRealWeight t F S * ∏ j ∈ S, globalExtendWindowVariables I z j‖ ≤
      (∏ i : I, max 1 |z i|) * booGlobalMinorWeight t S := by
  by_cases hS : S ∈ F.powerset
  · rw [booTruncatedRealWeight, if_pos hS, Real.norm_eq_abs, abs_mul]
    have hw : |booGlobalMinorWeight t S / (1 + booLWindow (t : ℝ) F).det| ≤
        booGlobalMinorWeight t S := by
      rw [abs_of_nonneg (div_nonneg (booGlobalMinorWeight_nonneg t S)
        (det_one_add_booLWindow_pos (t : ℝ) F).le)]
      exact div_le_self (booGlobalMinorWeight_nonneg t S) (one_le_det_one_add_booLWindow t F)
    have ht := abs_prod_globalExtendWindowVariables_le I S z
    calc
      |booGlobalMinorWeight t S / (1 + booLWindow (t : ℝ) F).det| *
          |∏ j ∈ S, globalExtendWindowVariables I z j| ≤
          booGlobalMinorWeight t S * ∏ i : I, max 1 |z i| :=
        mul_le_mul hw ht (abs_nonneg _) (booGlobalMinorWeight_nonneg t S)
      _ = (∏ i : I, max 1 |z i|) * booGlobalMinorWeight t S := by ring
  · rw [booTruncatedRealWeight, if_neg hS, zero_mul, norm_zero]
    exact mul_nonneg (booTiltConstant_nonneg I z) (booGlobalMinorWeight_nonneg t S)

/-- Exact finite-support form of a restricted finite BOO generating function. -/
theorem configurationGenerating_booFiniteLEnsemble_window_eq_tsum
    (t : ℝ≥0) (I F : Finset ℤ) (z : I → ℝ) :
    configurationGenerating
      ((booFiniteLEnsemble (t : ℝ) (F ∪ I)).map
        (restrictToEmbedding (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I)))) z =
      ∑' S : Finset ℤ, booTruncatedRealWeight t (F ∪ I) S *
        ∏ j ∈ S, globalExtendWindowVariables I z j := by
  rw [configurationGenerating_map]
  have hreal (S : Finset ((F ∪ I : Finset ℤ))) :
      ((booFiniteLEnsemble (t : ℝ) (F ∪ I)) S).toReal =
        booGlobalMinorWeight t (S.map (Function.Embedding.subtype _)) /
          (1 + booLWindow (t : ℝ) (F ∪ I)).det := by
    rw [booFiniteLEnsemble_apply, ENNReal.toReal_ofReal
      (lEnsembleRealWeight_nonneg (booLWindow (t : ℝ) (F ∪ I))
        (principalMinor_booLWindow_nonneg (t : ℝ) (F ∪ I))
        (det_one_add_booLWindow_pos (t : ℝ) (F ∪ I)) S)]
    exact congrArg (fun x => x / (1 + booLWindow (t : ℝ) (F ∪ I)).det)
      (principalMinor_booLWindow_eq_global (t : ℝ) (F ∪ I) S)
  calc
    (∑ S : Finset ((F ∪ I : Finset ℤ)), ((booFiniteLEnsemble (t : ℝ) (F ∪ I)) S).toReal *
        ∏ i ∈ restrictToEmbedding (booWindowEmbedding
          (Finset.subset_union_right : I ⊆ F ∪ I)) S, z i) =
      ∑ S : Finset ((F ∪ I : Finset ℤ)),
        (booGlobalMinorWeight t (S.map (Function.Embedding.subtype _)) /
          (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
        ∏ j ∈ S.map (Function.Embedding.subtype _), globalExtendWindowVariables I z j := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hreal, restrictToEmbedding_booWindow_eq, prod_globalWindowRestriction]
    _ = ∑ U : {T : Finset ℤ // T ∈ (F ∪ I).powerset},
        (booGlobalMinorWeight t U.1 / (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
          ∏ j ∈ U.1, globalExtendWindowVariables I z j := by
      exact Fintype.sum_equiv (finsetWindowEquiv (F ∪ I))
        (fun S => (booGlobalMinorWeight t (S.map (Function.Embedding.subtype _)) /
          (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
          ∏ j ∈ S.map (Function.Embedding.subtype _), globalExtendWindowVariables I z j)
        (fun U => (booGlobalMinorWeight t U.1 / (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
          ∏ j ∈ U.1, globalExtendWindowVariables I z j) (fun _ => rfl)
    _ = ∑ T ∈ (F ∪ I).powerset,
        (booGlobalMinorWeight t T / (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
          ∏ j ∈ T, globalExtendWindowVariables I z j := by
      exact (Finset.sum_subtype (F ∪ I).powerset (fun _ => Iff.rfl)
        (fun T => (booGlobalMinorWeight t T / (1 + booLWindow (t : ℝ) (F ∪ I)).det) *
          ∏ j ∈ T, globalExtendWindowVariables I z j)).symm
    _ = ∑ T ∈ (F ∪ I).powerset, booTruncatedRealWeight t (F ∪ I) T *
          ∏ j ∈ T, globalExtendWindowVariables I z j := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [booTruncatedRealWeight, if_pos hT]
    _ = ∑' S : Finset ℤ, booTruncatedRealWeight t (F ∪ I) S *
          ∏ j ∈ S, globalExtendWindowVariables I z j := by
      symm
      apply tsum_eq_sum
      intro T hT
      rw [booTruncatedRealWeight, if_neg hT, zero_mul]

/-- **Dominated-convergence limit of finite BOO generating functions.** -/
theorem tendsto_booTruncatedGenerating (t : ℝ≥0) (I : Finset ℤ) (z : I → ℝ) :
    Tendsto (fun F : Finset ℤ => ∑' S : Finset ℤ,
      booTruncatedRealWeight t (F ∪ I) S *
        ∏ j ∈ S, globalExtendWindowVariables I z j) atTop
      (𝓝 (∑' S : Finset ℤ, booGlobalRealWeight t S *
        ∏ j ∈ S, globalExtendWindowVariables I z j)) := by
  apply tendsto_tsum_of_dominated_convergence
    ((hasSum_booGlobalMinorWeight t).summable.mul_left (∏ i : I, max 1 |z i|))
  · intro S
    exact (tendsto_booTruncatedRealWeight t I S).mul_const _
  · apply Filter.Eventually.of_forall
    intro F S
    exact norm_booTruncatedRealWeight_mul_tilt_le t (F ∪ I) I z S

/-- **Global BOO generating function equals the resolvent determinant.** -/
theorem booGlobalGenerating_eq_det (t : ℝ≥0) (I : Finset ℤ) (z : I → ℝ) :
    (∑' S : Finset ℤ, booGlobalRealWeight t S *
      ∏ j ∈ S, globalExtendWindowVariables I z j) =
      (realProjectionTilt (booCorrelationWindowKernelApprox (t : ℝ) I) z).det := by
  have htrunc := tendsto_booTruncatedGenerating t I z
  have hdet := tendsto_det_realProjectionTilt_booFiniteWindowKernel (t : ℝ) I z
  have hfin : Tendsto (fun F : Finset ℤ => configurationGenerating
      ((booFiniteLEnsemble (t : ℝ) (F ∪ I)).map
        (restrictToEmbedding (booWindowEmbedding
          (Finset.subset_union_right : I ⊆ F ∪ I)))) z) atTop
      (𝓝 (∑' S : Finset ℤ, booGlobalRealWeight t S *
        ∏ j ∈ S, globalExtendWindowVariables I z j)) := by
    apply htrunc.congr'
    apply Filter.Eventually.of_forall
    intro F
    exact (configurationGenerating_booFiniteLEnsemble_window_eq_tsum t I F z).symm
  have hdet' : Tendsto (fun F : Finset ℤ => configurationGenerating
      ((booFiniteLEnsemble (t : ℝ) (F ∪ I)).map
        (restrictToEmbedding (booWindowEmbedding
          (Finset.subset_union_right : I ⊆ F ∪ I)))) z) atTop
      (𝓝 ((realProjectionTilt (booCorrelationWindowKernelApprox (t : ℝ) I) z).det)) := by
    apply hdet.congr'
    apply Filter.Eventually.of_forall
    intro F
    exact (hasProjectionGenerating_booFiniteLEnsemble_window (t : ℝ) I F z).symm
  exact tendsto_nhds_unique hfin hdet'

end LargestTypicalDegrees
