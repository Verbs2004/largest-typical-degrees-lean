import SymmetricKronecker
import Concentration

/-!
# Almost-sure convergence of normalized Kronecker coefficients
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical ENNReal Topology
open Finset Filter MeasureTheory

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance : Fintype T.Index := T.fintypeIndex

/-- Product Plancherel measure as a finite probability mass function. -/
noncomputable def plancherelPMF : PMF T.Triple :=
  PMF.ofFintype (fun x => ENNReal.ofReal (T.tripleWeight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => T.tripleWeight_nonneg x),
      T.sum_tripleWeight]
    norm_num)

@[simp] theorem plancherelPMF_apply (x : T.Triple) :
    T.plancherelPMF x = ENNReal.ofReal (T.tripleWeight x) := by
  simp [plancherelPMF]

/-- Real measure of a set under product Plancherel measure, as a finite sum. -/
theorem plancherelMeasureReal [MeasurableSpace T.Triple] [MeasurableSingletonClass T.Triple]
    (s : Set T.Triple) :
    T.plancherelPMF.toMeasure.real s =
      ∑ x, if x ∈ s then T.tripleWeight x else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ s <;>
      simp [Set.indicator, hx, plancherelPMF, T.tripleWeight_nonneg x]
  · intro x _
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, plancherelPMF]

/-- Finite Chebyshev inequality for the normalized Kronecker ratio. -/
theorem plancherel_tail_le [MeasurableSpace T.Triple] [MeasurableSingletonClass T.Triple]
    {ε : ℝ} (hε : 0 < ε) :
    T.plancherelPMF.toMeasure.real {x | ε < |T.tripleRatio x - 1|} ≤
      T.ratioCenteredSqExpectation / ε ^ 2 := by
  rw [T.plancherelMeasureReal]
  have hpoint (x : T.Triple) (hx : ε < |T.tripleRatio x - 1|) :
      T.tripleWeight x ≤ T.tripleWeight x * (T.tripleRatio x - 1) ^ 2 / ε ^ 2 := by
    have hs : ε ^ 2 < (T.tripleRatio x - 1) ^ 2 := by
      rw [← sq_abs (T.tripleRatio x - 1)]
      exact (sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hx
    apply (le_div_iff₀ (sq_pos_of_pos hε)).2
    exact mul_le_mul_of_nonneg_left hs.le (T.tripleWeight_nonneg x)
  calc
    _ ≤ ∑ x, if x ∈ {x | ε < |T.tripleRatio x - 1|} then
        T.tripleWeight x * (T.tripleRatio x - 1) ^ 2 / ε ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : ε < |T.tripleRatio x - 1|
      · simpa [hx] using hpoint x hx
      · simp [hx]
    _ ≤ ∑ x, T.tripleWeight x * (T.tripleRatio x - 1) ^ 2 / ε ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hx
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (T.tripleWeight_nonneg x) (sq_nonneg _)) (sq_nonneg _)
    _ = T.ratioCenteredSqExpectation / ε ^ 2 := by
      rw [← T.centeredSqMoment_triple]
      unfold LargestTypicalDegrees.centeredSqMoment
      rw [← Finset.sum_div]

/-- Positivity of the normalized ratio is positivity of the integer coefficient. -/
theorem tripleRatio_pos_iff (x : T.Triple) :
    0 < T.tripleRatio x ↔ 0 < T.coeff x.1 x.2.1 x.2.2 := by
  unfold tripleRatio ratio
  have hd : 0 < (T.degree x.1 : ℝ) * (T.degree x.2.1 : ℝ) * (T.degree x.2.2 : ℝ) := by
    exact mul_pos (mul_pos (by exact_mod_cast T.degree_pos x.1)
      (by exact_mod_cast T.degree_pos x.2.1)) (by exact_mod_cast T.degree_pos x.2.2)
  rw [div_pos_iff_of_pos_right hd]
  constructor
  · intro h
    have hc : 0 < (T.coeff x.1 x.2.1 x.2.2 : ℝ) := by
      have hN := groupCard_pos (G := G)
      nlinarith
    exact_mod_cast hc
  · intro hg
    exact mul_pos (groupCard_pos (G := G)) (by exact_mod_cast hg)

end RealCharacterTable

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Triple]
variable [∀ n, MeasurableSingletonClass (T n).Triple]

local instance (n : ℕ) : Fintype (T n).Index := (T n).fintypeIndex

omit [IsProbabilityMeasure μ] in
/-- A fixed deviation event has summable probability across ranks. -/
theorem summable_kronecker_tail
    (hX : ∀ n, MeasurePreserving (X n) μ (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => μ.real {ω | ε < |(T n).tripleRatio (X n ω) - 1|}) := by
  let N := ⌈64 * Real.exp 1 ^ 2⌉₊ + 4
  let K := classTailConstant / ε ^ 2
  have hmap (n : ℕ) :
      μ.real {ω | ε < |(T n).tripleRatio (X n ω) - 1|} =
        (RealCharacterTable.plancherelPMF (T n)).toMeasure.real
          {x | ε < |(T n).tripleRatio x - 1|} := by
    have hs : MeasurableSet {x | ε < |(T n).tripleRatio x - 1|} :=
      (Set.toFinite _).measurableSet
    have h := map_measureReal_apply (μ := μ) (hX n).measurable hs
    rw [(hX n).map_eq] at h
    exact h.symm
  have hn4 (n : ℕ) (hn : N ≤ n) : 4 ≤ n := by
    dsimp [N] at hn
    omega
  have hnreal (n : ℕ) (hn : N ≤ n) : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ) := by
    have hc : 64 * Real.exp 1 ^ 2 ≤ (⌈64 * Real.exp 1 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hnc : (⌈64 * Real.exp 1 ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈64 * Real.exp 1 ^ 2⌉₊ ≤ n by
        dsimp [N] at hn
        omega)
    exact hc.trans hnc
  have hbound (n : ℕ) (hn : N ≤ n) :
      μ.real {ω | ε < |(T n).tripleRatio (X n ω) - 1|} ≤
        K * (1 / (n : ℝ) ^ 2) := by
    rw [hmap]
    calc
      _ ≤ (T n).ratioCenteredSqExpectation / ε ^ 2 :=
        RealCharacterTable.plancherel_tail_le (T n) hε
      _ ≤ (classTailConstant / (n : ℝ) ^ 2) / ε ^ 2 :=
        div_le_div_of_nonneg_right ((T n).ratioCenteredSqExpectation_le_quadratic
          (hn4 n hn) (hnreal n hn)) (sq_nonneg ε)
      _ = K * (1 / (n : ℝ) ^ 2) := by
        dsimp [K]
        ring
  apply summable_of_isBigO_nat ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ μ.real {ω | ε < |(T n).tripleRatio (X n ω) - 1|}),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)]
  exact hbound n hn

/-- Under any coupling of the rank-wise product Plancherel measures, the
normalized Kronecker coefficient tends to one almost surely. -/
theorem ae_tendsto_tripleRatio_one
    (hX : ∀ n, MeasurePreserving (X n) μ (RealCharacterTable.plancherelPMF (T n)).toMeasure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (T n).tripleRatio (X n ω)) atTop (𝓝 1) := by
  have heach (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |(T n).tripleRatio (X n ω) - 1| ≤ 1 / (k + 1 : ℝ) := by
    have hsum := summable_kronecker_tail T X hX (ε := 1 / (k + 1 : ℝ)) (by positivity)
    have htop := Concentration.tsum_measure_ne_top_of_summable_real hsum
    filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
    simpa only [Set.mem_ofPred_eq, not_lt] using hω
  filter_upwards [ae_all_iff.2 heach] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq]
    exact (hN n hn).trans_lt hk⟩

/-- Almost surely, the integer Kronecker coefficients are eventually positive. -/
theorem ae_eventually_coeff_pos
    (hX : ∀ n, MeasurePreserving (X n) μ (RealCharacterTable.plancherelPMF (T n)).toMeasure) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 := by
  filter_upwards [ae_tendsto_tripleRatio_one T X hX] with ω hω
  have hp := hω.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hp] with n hn
  exact (RealCharacterTable.tripleRatio_pos_iff (T n) (X n ω)).mp hn

/-- Almost surely, the logarithm of the normalized ratio tends to zero. -/
theorem ae_tendsto_log_tripleRatio_zero
    (hX : ∀ n, MeasurePreserving (X n) μ (RealCharacterTable.plancherelPMF (T n)).toMeasure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Real.log ((T n).tripleRatio (X n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_tripleRatio_one T X hX] with ω hω
  have hlog := (Real.continuousAt_log (x := (1 : ℝ)) (by norm_num)).tendsto.comp hω
  change Tendsto (Real.log ∘ fun n => (T n).tripleRatio (X n ω)) atTop (𝓝 0)
  simpa only [Real.log_one] using hlog

end Coupling

end LargestTypicalDegrees
