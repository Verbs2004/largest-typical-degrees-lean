/-
The logarithmic cosine weight has at most quadratic-logarithmic `L¹` norm.
This completes the scalar error-control part of Step 2 of the Poissonized
mean argument, independently of the Bessel asymptotics.
-/
import DirichletL1

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

open Real intervalIntegral

/-- The explicit Dirichlet `L¹` majorant from `DirichletL1`. -/
noncomputable def dirichletL1Bound (h : ℕ) : ℝ :=
  2 + 2 * Real.pi * (Real.log Real.pi + Real.log (max (h : ℝ) 1))

/-- Integrated absolute value of the finite Dirichlet kernel. -/
noncomputable def integratedAbsCosinePartialSum (h : ℕ) : ℝ :=
  ∫ u in (-Real.pi)..Real.pi, |cosinePartialSum h u|

/-- Logarithm at the integer ceiling `K+1`, nonnegative for every natural `K`. -/
noncomputable def logCeil (K : ℕ) : ℝ := Real.log ((K : ℝ) + 1)

/-- A common constant for all Dirichlet-kernel bounds through a fixed cutoff. -/
noncomputable def dirichletLogConst : ℝ :=
  2 + 2 * Real.pi * (Real.log Real.pi + 1)

lemma logCeil_nonneg (K : ℕ) : 0 ≤ logCeil K := by
  apply Real.log_nonneg
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  change (1 : ℝ) ≤ (K : ℝ) + 1
  linarith

lemma dirichletLogConst_pos : 0 < dirichletLogConst := by
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  dsimp [dirichletLogConst]
  positivity

lemma integratedAbsCosinePartialSum_nonneg (h : ℕ) :
    0 ≤ integratedAbsCosinePartialSum h := by
  apply integral_nonneg_of_forall (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
  intro u
  exact abs_nonneg _

lemma integratedAbsCosinePartialSum_le_dirichletL1Bound (h : ℕ) :
    integratedAbsCosinePartialSum h ≤ dirichletL1Bound h := by
  exact integral_abs_cosinePartialSum_le_log h

/-- Uniform bound for every Dirichlet kernel of index at most `K`. -/
lemma integratedAbsCosinePartialSum_le_uniform (h K : ℕ) (hhK : h ≤ K) :
    integratedAbsCosinePartialSum h ≤ dirichletLogConst * (1 + logCeil K) := by
  have hbase := integratedAbsCosinePartialSum_le_dirichletL1Bound h
  have hmaxpos : (0 : ℝ) < max (h : ℝ) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmax : max (h : ℝ) 1 ≤ (K : ℝ) + 1 := by
    apply max_le
    · have hc : (h : ℝ) ≤ (K : ℝ) := by exact_mod_cast hhK
      linarith
    · have hc : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith
  have hlog : Real.log (max (h : ℝ) 1) ≤ logCeil K :=
    Real.log_le_log hmaxpos hmax
  have hpi : 0 ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hQ := logCeil_nonneg K
  have hprod1 : 0 ≤ (2 + 2 * Real.pi * Real.log Real.pi) * logCeil K :=
    mul_nonneg (by positivity) hQ
  have hprod2 : 0 ≤ 2 * Real.pi *
      (1 + logCeil K - Real.log (max (h : ℝ) 1)) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [dirichletL1Bound] at hbase
  dsimp [dirichletLogConst]
  nlinarith

lemma abs_log_natCast_le_one_add_logCeil (K : ℕ) :
    |Real.log (K : ℝ)| ≤ 1 + logCeil K := by
  cases K with
  | zero => simp [logCeil]
  | succ K =>
      have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hlog0 : 0 ≤ Real.log (((K + 1 : ℕ) : ℝ)) := Real.log_nonneg hK1
      rw [abs_of_nonneg hlog0]
      have hle : Real.log (((K + 1 : ℕ) : ℝ)) ≤ logCeil (K + 1) := by
        apply Real.log_le_log (by positivity)
        push_cast
        linarith
      linarith

/-- Real harmonic numbers as the reciprocal sum on `range N`. -/
lemma harmonic_cast_eq_sum_range (N : ℕ) :
    (harmonic N : ℝ) = ∑ i ∈ Finset.range N, 1 / (((i + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      congr 2
      norm_num

/-- The reciprocal sum in the Abel tail is at most `1 + log(K+1)`. -/
lemma sum_range_inv_le_one_add_logCeil (K : ℕ) :
    (∑ i ∈ Finset.range (K - 1), 1 / (((i + 1 : ℕ) : ℝ))) ≤
      1 + logCeil K := by
  calc
    (∑ i ∈ Finset.range (K - 1), 1 / (((i + 1 : ℕ) : ℝ))) ≤
        ∑ i ∈ Finset.range (K + 1), 1 / (((i + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_subset_range.mpr (by omega)
      · intro i hi hi'
        positivity
    _ = (harmonic (K + 1) : ℝ) := (harmonic_cast_eq_sum_range (K + 1)).symm
    _ ≤ 1 + logCeil K := by
      have h := harmonic_le_one_add_log (K + 1)
      dsimp [logCeil]
      convert h using 2 <;> push_cast <;> ring

lemma log_one_add_inv_nonneg (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) := by
  apply Real.log_nonneg
  have hi : (0 : ℝ) < 1 / (((i + 1 : ℕ) : ℝ)) := by positivity
  linarith

lemma log_one_add_inv_le (i : ℕ) :
    Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) ≤ 1 / (((i + 1 : ℕ) : ℝ)) := by
  have h := Real.log_le_sub_one_of_pos
    (x := 1 + 1 / (((i + 1 : ℕ) : ℝ))) (by positivity)
  linarith

/-- Pointwise absolute-value majorant obtained from Abel summation. -/
noncomputable def abelMajorant (K : ℕ) (u : ℝ) : ℝ :=
  |Real.log (K : ℝ)| * |cosinePartialSum K u| +
    ∑ i ∈ Finset.range (K - 1),
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
        |cosinePartialSum (i + 1) u|

/-- The integral of `abelMajorant`, with integration pushed through all finite
sums and constant factors. -/
noncomputable def integratedAbelMajorant (K : ℕ) : ℝ :=
  |Real.log (K : ℝ)| * integratedAbsCosinePartialSum K +
    ∑ i ∈ Finset.range (K - 1),
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
        integratedAbsCosinePartialSum (i + 1)

lemma abs_logCosineWeight_le_abelMajorant (K : ℕ) (u : ℝ) :
    |logCosineWeight K u| ≤ abelMajorant K u := by
  rw [logCosineWeight_eq_logRatio_abel]
  unfold abelMajorant
  calc
    |Real.log (K : ℝ) * cosinePartialSum K u -
        ∑ i ∈ Finset.range (K - 1),
          Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u| ≤
      |Real.log (K : ℝ) * cosinePartialSum K u| +
        |∑ i ∈ Finset.range (K - 1),
          Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
        (Real.log (K : ℝ) * cosinePartialSum K u)
        (-∑ i ∈ Finset.range (K - 1),
          Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u)
    _ ≤ |Real.log (K : ℝ) * cosinePartialSum K u| +
        ∑ i ∈ Finset.range (K - 1),
          |Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u| := by
      have hs : |∑ i ∈ Finset.range (K - 1),
          Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u| ≤
          ∑ i ∈ Finset.range (K - 1),
            |Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
              cosinePartialSum (i + 1) u| :=
        Finset.abs_sum_le_sum_abs _ _
      exact add_le_add le_rfl hs
    _ = _ := by
      simp only [abs_mul, abs_of_nonneg (log_one_add_inv_nonneg _)]

lemma continuous_logCosineWeight (K : ℕ) : Continuous (logCosineWeight K) := by
  unfold logCosineWeight
  fun_prop

lemma continuous_abelMajorant (K : ℕ) : Continuous (abelMajorant K) := by
  unfold abelMajorant
  apply Continuous.add
  · exact continuous_const.mul (continuous_cosinePartialSum K).abs
  · apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (continuous_cosinePartialSum (i + 1)).abs

lemma integral_abelMajorant (K : ℕ) :
    (∫ u in (-Real.pi)..Real.pi, abelMajorant K u) = integratedAbelMajorant K := by
  have hD (j : ℕ) : IntervalIntegrable (fun u : ℝ => |cosinePartialSum j u|)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_cosinePartialSum j).abs.intervalIntegrable _ _
  have hfirst : IntervalIntegrable
      (fun u : ℝ => |Real.log (K : ℝ)| * |cosinePartialSum K u|)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_cosinePartialSum K).abs).intervalIntegrable _ _
  have htail : IntervalIntegrable (fun u : ℝ =>
      ∑ i ∈ Finset.range (K - 1),
        Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
          |cosinePartialSum (i + 1) u|)
      MeasureTheory.volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (continuous_cosinePartialSum (i + 1)).abs
  unfold abelMajorant integratedAbelMajorant
  rw [integral_add hfirst htail]
  rw [integral_finsetSum (s := Finset.range (K - 1))
    (f := fun i u => Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
      |cosinePartialSum (i + 1) u|)
    (fun i hi =>
      (continuous_const.mul (continuous_cosinePartialSum (i + 1)).abs).intervalIntegrable _ _)]
  simp only [integral_const_mul, integratedAbsCosinePartialSum]

lemma integral_abs_logCosineWeight_le_integratedAbelMajorant (K : ℕ) :
    (∫ u in (-Real.pi)..Real.pi, |logCosineWeight K u|) ≤
      integratedAbelMajorant K := by
  rw [← integral_abelMajorant]
  apply integral_mono_on (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    ((continuous_logCosineWeight K).abs.intervalIntegrable _ _)
    ((continuous_abelMajorant K).intervalIntegrable _ _)
  intro u hu
  exact abs_logCosineWeight_le_abelMajorant K u

/-- **Quadratic-logarithmic `L¹` bound for the full logarithmic cosine weight.**
The explicit constant is `dirichletLogConst`; no unproved big-O notation is
needed in subsequent integrations. -/
theorem integral_abs_logCosineWeight_le (K : ℕ) :
    (∫ u in (-Real.pi)..Real.pi, |logCosineWeight K u|) ≤
      2 * dirichletLogConst * (1 + logCeil K) ^ 2 := by
  apply (integral_abs_logCosineWeight_le_integratedAbelMajorant K).trans
  have hQ := logCeil_nonneg K
  have hC := dirichletLogConst_pos.le
  have hboundary : |Real.log (K : ℝ)| * integratedAbsCosinePartialSum K ≤
      dirichletLogConst * (1 + logCeil K) ^ 2 := by
    calc
      |Real.log (K : ℝ)| * integratedAbsCosinePartialSum K ≤
          (1 + logCeil K) * (dirichletLogConst * (1 + logCeil K)) := by
        exact mul_le_mul (abs_log_natCast_le_one_add_logCeil K)
          (integratedAbsCosinePartialSum_le_uniform K K le_rfl)
          (integratedAbsCosinePartialSum_nonneg K) (by linarith)
      _ = dirichletLogConst * (1 + logCeil K) ^ 2 := by ring
  have htail0 : (∑ i ∈ Finset.range (K - 1),
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
        integratedAbsCosinePartialSum (i + 1)) ≤
      dirichletLogConst * (1 + logCeil K) *
        ∑ i ∈ Finset.range (K - 1), 1 / (((i + 1 : ℕ) : ℝ)) := by
    calc
      (∑ i ∈ Finset.range (K - 1),
        Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
          integratedAbsCosinePartialSum (i + 1)) ≤
        ∑ i ∈ Finset.range (K - 1),
          (1 / (((i + 1 : ℕ) : ℝ))) *
            (dirichletLogConst * (1 + logCeil K)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul (log_one_add_inv_le i)
          (integratedAbsCosinePartialSum_le_uniform (i + 1) K (by
            have hi' := Finset.mem_range.mp hi
            omega))
          (integratedAbsCosinePartialSum_nonneg (i + 1))
          (by positivity)
      _ = dirichletLogConst * (1 + logCeil K) *
          ∑ i ∈ Finset.range (K - 1), 1 / (((i + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have htail : (∑ i ∈ Finset.range (K - 1),
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
        integratedAbsCosinePartialSum (i + 1)) ≤
      dirichletLogConst * (1 + logCeil K) ^ 2 := by
    calc
      _ ≤ dirichletLogConst * (1 + logCeil K) *
          ∑ i ∈ Finset.range (K - 1), 1 / (((i + 1 : ℕ) : ℝ)) := htail0
      _ ≤ dirichletLogConst * (1 + logCeil K) * (1 + logCeil K) := by
        apply mul_le_mul_of_nonneg_left (sum_range_inv_le_one_add_logCeil K)
        exact mul_nonneg hC (by linarith)
      _ = dirichletLogConst * (1 + logCeil K) ^ 2 := by ring
  change |Real.log (K : ℝ)| * integratedAbsCosinePartialSum K +
    (∑ i ∈ Finset.range (K - 1),
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
        integratedAbsCosinePartialSum (i + 1)) ≤ _
  calc
    _ ≤ dirichletLogConst * (1 + logCeil K) ^ 2 +
        dirichletLogConst * (1 + logCeil K) ^ 2 := add_le_add hboundary htail
    _ = 2 * dirichletLogConst * (1 + logCeil K) ^ 2 := by ring

end LargestTypicalDegrees.PoissonMean
