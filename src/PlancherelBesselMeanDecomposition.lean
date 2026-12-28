/-
Actual Plancherel/Maya energy decomposition into mean-profile and lag
correlation parts.
-/
import BesselTentMean
import BesselLagDiagonalSummable
import BesselInfinitePair
import PlancherelEnergySecondMomentFinal

open scoped BigOperators Topology Nat Real NNReal ENNReal Classical
open Finset Filter MeasureTheory Set ProbabilityTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration RandomizedRounding

noncomputable section

/-- A Boolean Maya coordinate as a real number. -/
def boolCoord (η : ℤ → Bool) (i : ℤ) : ℝ := ((η i).toNat : ℝ)

/-- Particle at `i` and hole at `j`, as a real zero/one value. -/
def boolParticleHole (η : ℤ → Bool) (i j : ℤ) : ℝ :=
  boolCoord η i * (1 - boolCoord η j)

/-- One positive-lag interaction term. -/
def boolLagTerm (η : ℤ → Bool) (h : ℕ) (j : ℤ) : ℝ :=
  Real.log ((h + 1 : ℕ) : ℝ) * boolParticleHole η (j + ((h + 1 : ℕ) : ℤ)) j

/-- The full interaction in positive-lag form. -/
noncomputable def boolLagInteraction (η : ℤ → Bool) : ℝ :=
  2 * ∑' h : ℕ, ∑' j : ℤ, boolLagTerm η h j

lemma boolParticleHole_nonneg (η : ℤ → Bool) (i j : ℤ) :
    0 ≤ boolParticleHole η i j := by
  unfold boolParticleHole boolCoord
  cases η i <;> cases η j <;> norm_num

lemma boolLagTerm_nonneg (η : ℤ → Bool) (h : ℕ) (j : ℤ) :
    0 ≤ boolLagTerm η h j :=
  mul_nonneg (Real.log_natCast_nonneg _) (boolParticleHole_nonneg _ _ _)

lemma boolParticleHole_eq_zero_of_notMem_box {η : ℤ → Bool} {N : ℕ}
    (hout : ∀ i, i ∉ siteBox N → η i = vacuumBool i)
    {i j : ℤ} (hij : j < i) (hmem : i ∉ siteBox N ∨ j ∉ siteBox N) :
    boolParticleHole η i j = 0 := by
  rcases hmem with hi | hj
  · have hvacI := hout i hi
    have hc : i < -(N : ℤ) ∨ (N : ℤ) < i := by
      simp only [siteBox, Finset.mem_Icc, not_and, not_le] at hi
      omega
    rcases hc with hiN | hNi
    · have hjN : j < -(N : ℤ) := by omega
      have hjbox : j ∉ siteBox N := by
        simp only [siteBox, Finset.mem_Icc, not_and, not_le]
        omega
      have hvacJ := hout j hjbox
      simp [boolParticleHole, boolCoord, hvacJ, vacuumBool, show j < 0 by omega]
    · simp [boolParticleHole, boolCoord, hvacI, vacuumBool, show ¬i < 0 by omega]
  · have hvacJ := hout j hj
    have hc : j < -(N : ℤ) ∨ (N : ℤ) < j := by
      simp only [siteBox, Finset.mem_Icc, not_and, not_le] at hj
      omega
    rcases hc with hjN | hNj
    · simp [boolParticleHole, boolCoord, hvacJ, vacuumBool, show j < 0 by omega]
    · have hNi : (N : ℤ) < i := by omega
      have hibox : i ∉ siteBox N := by
        simp only [siteBox, Finset.mem_Icc, not_and, not_le]
        omega
      have hvacI := hout i hibox
      simp [boolParticleHole, boolCoord, hvacI, vacuumBool, show ¬i < 0 by omega]

/-- Finite pair-to-lag reindexing for an arbitrary real configuration which
vanishes at positive sites outside the box. -/
lemma two_sum_particleHole_logPair_eq_finiteLag (N : ℕ) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, (N : ℤ) < i → v i = 0) :
    2 * ∑ i ∈ siteBox N, ∑ j ∈ siteBox N,
      (if j < i then logPair i j * v i * (1 - v j) else 0) =
    2 * ∑ h ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)), ∑ j ∈ siteBox N,
      Real.log (h : ℝ) * v (j + h) * (1 - v j) := by
  let B := siteBox N
  let K : Finset ℤ := Finset.Icc 1 (2 * (N : ℤ))
  let S : Finset (ℤ × ℤ) := (B ×ˢ B).filter (fun p : ℤ × ℤ => p.2 < p.1)
  let T : Finset (ℤ × ℤ) := (K ×ˢ B).filter (fun p : ℤ × ℤ => p.2 + p.1 ∈ B)
  have hsource : (∑ i ∈ B, ∑ j ∈ B,
      if j < i then logPair i j * v i * (1 - v j) else 0) =
      ∑ p ∈ S, logPair p.1 p.2 * v p.1 * (1 - v p.2) := by
    simp [S, Finset.sum_filter, Finset.sum_product]
  rw [hsource]
  apply congrArg (fun x : ℝ => 2 * x)
  calc
    (∑ p ∈ S, logPair p.1 p.2 * v p.1 * (1 - v p.2)) =
        ∑ q ∈ T, Real.log (q.1 : ℝ) * v (q.2 + q.1) * (1 - v q.2) := by
      apply Finset.sum_bij (fun p _ => (p.1 - p.2, p.2))
      · intro p hp
        have hp' := mem_filter.mp hp
        have hpb := mem_product.mp hp'.1
        have hi := by simpa only [B, siteBox, Finset.mem_Icc] using hpb.1
        have hj := by simpa only [B, siteBox, Finset.mem_Icc] using hpb.2
        apply mem_filter.mpr
        constructor
        · apply mem_product.mpr
          exact ⟨by simpa only [K, Finset.mem_Icc] using ⟨by omega, by omega⟩, hpb.2⟩
        · dsimp
          convert hpb.1 using 1 <;> ring
      · intro p hp q hq hpq
        have hsecond0 := congrArg (fun r : ℤ × ℤ => r.2) hpq
        have hfirst0 := congrArg (fun r : ℤ × ℤ => r.1) hpq
        have hsecond : p.2 = q.2 := hsecond0
        have hfirst : p.1 - p.2 = q.1 - q.2 := hfirst0
        apply Prod.ext
        · omega
        · exact hsecond
      · intro q hq
        have hq' := mem_filter.mp hq
        have hqb := mem_product.mp hq'.1
        have hk := by simpa only [K, Finset.mem_Icc] using hqb.1
        refine ⟨(q.2 + q.1, q.2), ?_, ?_⟩
        · apply mem_filter.mpr
          constructor
          · exact mem_product.mpr ⟨hq'.2, hqb.2⟩
          · dsimp
            omega
        · apply Prod.ext <;> simp
      · intro p hp
        have hp' := mem_filter.mp hp
        have hpb := mem_product.mp hp'.1
        have hlt : p.2 < p.1 := hp'.2
        have hi_eq : p.1 = p.2 + (p.1 - p.2) := by ring
        dsimp
        conv_lhs => rw [hi_eq]
        rw [logPair_of_lt (show p.2 < p.2 + (p.1 - p.2) by omega)]
        push_cast
        ring
    _ = ∑ q ∈ K ×ˢ B, Real.log (q.1 : ℝ) * v (q.2 + q.1) * (1 - v q.2) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hqt
      have hqb := mem_product.mp hq
      have hk := by simpa only [K, Finset.mem_Icc] using hqb.1
      have hj := by simpa only [B, siteBox, Finset.mem_Icc] using hqb.2
      have hnot : q.2 + q.1 ∉ B := by
        intro hi
        exact hqt (mem_filter.mpr ⟨hq, hi⟩)
      have hiN : (N : ℤ) < q.2 + q.1 := by
        by_contra! hle
        apply hnot
        simp only [B, siteBox, Finset.mem_Icc]
        omega
      simp [hv _ hiN]
    _ = _ := by exact Finset.sum_product _ _ _

/-- Reduction of the positive-lag interaction to the finite support box. -/
lemma boolLagInteraction_eq_finiteLag {η : ℤ → Bool} {N : ℕ}
    (hout : ∀ i, i ∉ siteBox N → η i = vacuumBool i) :
    boolLagInteraction η =
    2 * ∑ h ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)), ∑ j ∈ siteBox N,
      Real.log (h : ℝ) * boolCoord η (j + h) * (1 - boolCoord η j) := by
  let B := siteBox N
  have hinner (h : ℕ) : (∑' j : ℤ, boolLagTerm η h j) =
      ∑ j ∈ B, boolLagTerm η h j := by
    apply tsum_eq_sum
    intro j hj
    have hzero := boolParticleHole_eq_zero_of_notMem_box hout
      (i := j + ((h + 1 : ℕ) : ℤ)) (j := j) (by omega) (Or.inr hj)
    unfold boolLagTerm
    rw [hzero, mul_zero]
  unfold boolLagInteraction
  simp_rw [hinner]
  congr 1
  have houter : (∑' h : ℕ, ∑ j ∈ B, boolLagTerm η h j) =
      ∑ h ∈ Finset.range (2 * N), ∑ j ∈ B, boolLagTerm η h j := by
    apply tsum_eq_sum
    intro h hh
    have hge : 2 * N ≤ h := by simpa only [Finset.mem_range, not_lt] using hh
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := by simpa only [B, siteBox, Finset.mem_Icc] using hj
    have hgeZ : 2 * (N : ℤ) ≤ (h : ℤ) := by exact_mod_cast hge
    have hiN : (N : ℤ) < j + ((h + 1 : ℕ) : ℤ) := by
      push_cast
      omega
    have hibox : j + ((h + 1 : ℕ) : ℤ) ∉ siteBox N := by
      simp only [siteBox, Finset.mem_Icc, not_and, not_le]
      intro _
      exact hiN
    have hzero := boolParticleHole_eq_zero_of_notMem_box hout
      (i := j + ((h + 1 : ℕ) : ℤ)) (j := j) (by omega) (Or.inl hibox)
    unfold boolLagTerm
    rw [hzero, mul_zero]
  rw [houter]
  apply Finset.sum_bij (fun h _ => ((h + 1 : ℕ) : ℤ))
  · intro h hh
    simp only [Finset.mem_range] at hh
    simp only [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    have heq : a + 1 = b + 1 := by exact_mod_cast hab
    omega
  · intro h hh
    simp only [Finset.mem_Icc] at hh
    have hnonneg : 0 ≤ h := by omega
    have hc : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hnonneg
    refine ⟨h.toNat - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · push_cast
      omega
  · intro h hh
    apply Finset.sum_congr rfl
    intro j hj
    have heq : j + ((h + 1 : ℕ) : ℤ) = ((h + 1 : ℕ) : ℤ) + j := by ring
    unfold boolLagTerm boolParticleHole
    rw [heq]
    push_cast
    ring

/-- The finite Maya interaction is exactly the Boolean positive-lag
interaction. -/
theorem mayaLogEnergy_eq_boolLagInteraction (μ : YoungDiagram) :
    mayaLogEnergy μ.card (fun i => (eta μ i : ℝ)) = boolLagInteraction (mayaBool μ) := by
  have hout : ∀ i, i ∉ siteBox μ.card → mayaBool μ i = vacuumBool i :=
    (zeroChargeOnBox_mayaBool μ).1
  rw [boolLagInteraction_eq_finiteLag hout]
  unfold mayaLogEnergy
  rw [← siteBox_eq_supportBox]
  have hv : ∀ i : ℤ, (μ.card : ℤ) < i → ((eta μ i : ℤ) : ℝ) = 0 := by
    intro i hi
    have hibox : i ∉ siteBox μ.card := by
      simp only [siteBox, Finset.mem_Icc, not_and, not_le]
      intro _
      exact hi
    rw [eta_eq_vacuum_of_notMem_siteBox_card hibox]
    simp [vacuum, show ¬i < 0 by omega]
  rw [two_sum_particleHole_logPair_eq_finiteLag μ.card
    (fun i => ((eta μ i : ℤ) : ℝ)) hv]
  apply congrArg (2 * ·)
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [boolCoord, boolParticleHole, eta_eq_mayaBool_toNat, Int.cast_natCast]

/-- Expectation of an ordered Boolean particle--hole product. -/
theorem integral_boolParticleHole (x : ℝ) {i j : ℤ} (hij : i ≠ j) :
    (∫ η, boolParticleHole η i j ∂(besselInfiniteVolumeMeasure x).toMeasure) =
      besselProjectionX i i x * (1 - besselProjectionX j j x) +
        besselProjectionX i j x ^ 2 := by
  have hfun : (fun η => boolParticleHole η i j) =
      {η : ℤ → Bool | η i = true ∧ η j = false}.indicator 1 := by
    funext η
    cases hi : η i <;> cases hj : η j <;>
      simp [boolParticleHole, boolCoord, hi, hj, Set.indicator]
  rw [hfun, integral_indicator_one (by measurability), besselInfinite_particleHole x hij]

/-- Expectation of one complete positive-lag interaction row. -/
theorem integral_tsum_boolLagTerm (t : ℝ) (h : ℕ) :
    (∫ η, (∑' j : ℤ, boolLagTerm η h j)
      ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) =
    Real.log ((h + 1 : ℕ) : ℝ) *
      ((∑' j : ℤ, besselMeanProfile t (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile t j)) + besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
  let lag : ℤ := ((h + 1 : ℕ) : ℤ)
  let G : ℤ → (ℤ → Bool) → ℝ := fun j η => boolParticleHole η (j + lag) j
  let F : ℤ → (ℤ → Bool) → ℝ := fun j η => boolLagTerm η h j
  have hG0 (j : ℤ) (η : ℤ → Bool) : 0 ≤ G j η := boolParticleHole_nonneg _ _ _
  have hGint (j : ℤ) : Integrable (G j) (besselInfiniteVolumeMeasure (2 * t)).toMeasure := by
    apply Integrable.of_bound (by
      dsimp [G, boolParticleHole, boolCoord]
      fun_prop) 1
    filter_upwards [] with η
    dsimp [G, boolParticleHole, boolCoord]
    cases η (j + lag) <;> cases η j <;> norm_num
  have hFint (j : ℤ) : Integrable (F j) (besselInfiniteVolumeMeasure (2 * t)).toMeasure := by
    dsimp [F, boolLagTerm, lag]
    exact (hGint j).const_mul _
  have hEval (j : ℤ) : (∫ η, G j η ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) =
      besselMeanProfile t (j + lag) * (1 - besselMeanProfile t j) +
        besselProjection (j + lag) j t ^ 2 := by
    have hpq : j + lag ≠ j := by
      dsimp [lag]
      omega
    have hh := integral_boolParticleHole (2 * t) hpq
    simpa only [G, Concentration.besselProjectionX_diag_eq_besselMeanProfile,
      besselProjectionX_eq] using hh
  have hnorm (j : ℤ) :
      (∫ η, ‖F j η‖ ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) =
      Real.log ((h + 1 : ℕ) : ℝ) *
        (besselMeanProfile t (j + lag) * (1 - besselMeanProfile t j) +
          besselProjection (j + lag) j t ^ 2) := by
    have hfun : (fun η => ‖F j η‖) = (fun η => Real.log ((h + 1 : ℕ) : ℝ) * G j η) := by
      funext η
      exact Real.norm_of_nonneg (boolLagTerm_nonneg _ _ _)
    rw [hfun, integral_const_mul, hEval]
  have hsP := summable_besselMeanProfile_lag_terms t (h + 1)
  have hsC := summable_besselLagCorrelation_diagonal t h
  have hsum : Summable (fun j => ∫ η, ‖F j η‖
      ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) := by
    have hs := (hsP.add hsC).mul_left (Real.log ((h + 1 : ℕ) : ℝ))
    apply hs.congr
    intro j
    exact (hnorm j).symm
  calc
    (∫ η, (∑' j : ℤ, F j η) ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) =
        ∑' j : ℤ, ∫ η, F j η ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure :=
      (integral_tsum_of_summable_integral_norm hFint hsum).symm
    _ = ∑' j : ℤ, Real.log ((h + 1 : ℕ) : ℝ) *
        (besselMeanProfile t (j + lag) * (1 - besselMeanProfile t j) +
          besselProjection (j + lag) j t ^ 2) := by
      apply tsum_congr
      intro j
      dsimp only [F, boolLagTerm]
      rw [integral_const_mul]
      change Real.log ((h + 1 : ℕ) : ℝ) * (∫ η, G j η
        ∂(besselInfiniteVolumeMeasure (2 * t)).toMeasure) = _
      rw [hEval]
    _ = Real.log ((h + 1 : ℕ) : ℝ) *
        ((∑' j : ℤ, besselMeanProfile t (j + lag) * (1 - besselMeanProfile t j)) +
          besselLagCorrelation t lag) := by
      rw [tsum_mul_left, hsP.tsum_add hsC]
      rfl

local instance instAllYoungDiagramsMeasurableSpaceMean : MeasurableSpace AllYoungDiagrams := ⊤
local instance instAllYoungDiagramsDiscreteMeasurableSpaceMean :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

lemma measurable_boolLagTerm (h : ℕ) (j : ℤ) :
    Measurable (fun η => boolLagTerm η h j) := by
  unfold boolLagTerm boolParticleHole boolCoord
  fun_prop

lemma measurable_boolLagInteraction : Measurable boolLagInteraction := by
  unfold boolLagInteraction
  apply Measurable.const_mul
  apply Measurable.tsum
  intro h
  apply Measurable.tsum
  intro j
  exact measurable_boolLagTerm h j

/-- The interaction is integrable under the actual ranked Plancherel law. -/
lemma integrable_mayaLogEnergy (t : ℝ≥0) :
    Integrable (fun Λ : AllYoungDiagrams =>
      mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ)))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure := by
  have hY : Integrable (rankedPaperMayaEnergy (t : ℝ))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    (memLp_rankedPaperMayaEnergy t).integrable (by norm_num)
  have hR2 : Integrable (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ) ^ 2)
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    integrable_rank_sq_poissonizedPlancherel (t ^ 2)
  have hRmem : MemLp (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ)) 2
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).2 hR2
  have hR : Integrable (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    hRmem.integrable (by norm_num)
  have hsub := hY.sub ((integrable_const ((t : ℝ) ^ 2)).sub
    (hR.const_mul (2 * Real.log (t : ℝ))))
  have hfun : (fun Λ : AllYoungDiagrams => rankedPaperMayaEnergy (t : ℝ) Λ -
      ((t : ℝ) ^ 2 - (2 * Real.log (t : ℝ)) * (Λ.1 : ℝ))) =
      (fun Λ => mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ))) := by
    funext Λ
    have hc : Λ.2.1.card = Λ.1 := Λ.2.2
    rw [rankedPaperMayaEnergy, paperMayaEnergy, hc]
    ring
  exact hsub.congr (Filter.Eventually.of_forall (fun Λ => congrFun hfun Λ))

/-- Integrability transported to the actual infinite Bessel configuration. -/
lemma integrable_boolLagInteraction_bessel (t : ℝ≥0) :
    Integrable boolLagInteraction (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
  have hI := integrable_mayaLogEnergy t
  have hmap : Integrable boolLagInteraction (paperPlancherelMayaPMF t).toMeasure := by
    change Integrable boolLagInteraction
      ((poissonizedPlancherelPMF (t ^ 2)).map allMaya).toMeasure
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete]
    apply (integrable_map_measure measurable_boolLagInteraction.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).2
    apply hI.congr
    filter_upwards [] with Λ
    exact mayaLogEnergy_eq_boolLagInteraction Λ.2.1
  rwa [paperPlancherelMaya_toMeasure] at hmap

lemma integrable_tsum_boolLagTerm_bessel (t : ℝ≥0) :
    Integrable (fun η => ∑' h : ℕ, ∑' j : ℤ, boolLagTerm η h j)
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
  have h := (integrable_boolLagInteraction_bessel t).const_mul (1 / 2 : ℝ)
  apply h.congr
  filter_upwards [] with η
  unfold boolLagInteraction
  ring

/-- Ordinary Maya configurations have summable positive-lag rows. -/
lemma summable_boolLagTerm_rows_of_ordinary {η : ℤ → Bool}
    (hη : IsOrdinaryMaya η) : Summable (fun h : ℕ => ∑' j : ℤ, boolLagTerm η h j) := by
  obtain ⟨N, hout, _hcharge⟩ := hη.2
  apply summable_of_ne_finset_zero (s := Finset.range (2 * N))
  intro h hh
  have hge : 2 * N ≤ h := by simpa only [Finset.mem_range, not_lt] using hh
  have hzero : ∀ j : ℤ, boolLagTerm η h j = 0 := by
    intro j
    by_cases hj : j ∈ siteBox N
    · have hj' := by simpa only [siteBox, Finset.mem_Icc] using hj
      have hgeZ : 2 * (N : ℤ) ≤ (h : ℤ) := by exact_mod_cast hge
      have hiN : (N : ℤ) < j + ((h + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      have hibox : j + ((h + 1 : ℕ) : ℤ) ∉ siteBox N := by
        simp only [siteBox, Finset.mem_Icc, not_and, not_le]
        intro _
        exact hiN
      have hz := boolParticleHole_eq_zero_of_notMem_box hout
        (i := j + ((h + 1 : ℕ) : ℤ)) (j := j) (by omega) (Or.inl hibox)
      unfold boolLagTerm
      rw [hz, mul_zero]
    · have hz := boolParticleHole_eq_zero_of_notMem_box hout
        (i := j + ((h + 1 : ℕ) : ℤ)) (j := j) (by omega) (Or.inr hj)
      unfold boolLagTerm
      rw [hz, mul_zero]
  exact (tsum_congr hzero).trans tsum_zero

/-- The actual infinite Bessel interaction expectation is twice the sum of the
mean-profile and lag-correlation rows. -/
theorem integral_boolLagInteraction (t : ℝ≥0) :
    (∫ η, boolLagInteraction η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure) =
      2 * ∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
        ((∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
          (1 - besselMeanProfile (t : ℝ) j)) +
          besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ)) := by
  let H : ℕ → (ℤ → Bool) → ℝ := fun h η => ∑' j : ℤ, boolLagTerm η h j
  let B : (ℤ → Bool) → ℝ := fun η => ∑' h : ℕ, H h η
  have hsum : HasSum (fun h => ∫ η, H h η
      ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure)
      (∫ η, B η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure) := by
    apply hasSum_integral_of_dominated_convergence H
    · intro h
      exact (Measurable.tsum (fun j => measurable_boolLagTerm h j)).aestronglyMeasurable
    · intro h
      filter_upwards [] with η
      exact Real.norm_of_nonneg (tsum_nonneg (fun j => boolLagTerm_nonneg _ _ _)) |>.le
    · filter_upwards [ae_isOrdinaryMaya_bessel_paper t] with η hη
      exact summable_boolLagTerm_rows_of_ordinary hη
    · exact integrable_tsum_boolLagTerm_bessel t
    · filter_upwards [ae_isOrdinaryMaya_bessel_paper t] with η hη
      exact (summable_boolLagTerm_rows_of_ordinary hη).hasSum
  have hs2 : HasSum (fun h : ℕ => Real.log ((h + 1 : ℕ) : ℝ) *
      ((∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile (t : ℝ) j)) +
        besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ)))
      (∫ η, B η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure) := by
    apply hsum.congr_fun
    intro h
    exact (integral_tsum_boolLagTerm (t : ℝ) h).symm
  have htsum := hs2.tsum_eq
  change (∫ η, 2 * B η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure) = _
  rw [integral_const_mul, ← htsum]

/-- First rank moment of the actual Poissonized Plancherel law. -/
theorem integral_rank_poissonizedPlancherel (r : ℝ≥0) :
    (∫ Λ : AllYoungDiagrams, (Λ.1 : ℝ) ∂(poissonizedPlancherelPMF r).toMeasure) =
      (r : ℝ) := by
  calc
    (∫ Λ : AllYoungDiagrams, (Λ.1 : ℝ) ∂(poissonizedPlancherelPMF r).toMeasure) =
        ∫ n, (n : ℝ) ∂Measure.map Sigma.fst (poissonizedPlancherelPMF r).toMeasure :=
      (integral_map_of_stronglyMeasurable (μ := (poissonizedPlancherelPMF r).toMeasure)
        («φ» := Sigma.fst) (f := fun n : ℕ => (n : ℝ)) Measurable.of_discrete
        StronglyMeasurable.of_discrete).symm
    _ = ∫ n, (n : ℝ) ∂ProbabilityTheory.poissonMeasure r := by
      rw [map_rank_poissonizedPlancherel_toMeasure]
    _ = (r : ℝ) := Poissonized.integral_natCast_poissonMeasure r

/-- Integral transport of the finite Maya interaction to the Bessel law. -/
theorem integral_mayaLogEnergy_eq_boolLagInteraction (t : ℝ≥0) :
    (∫ Λ : AllYoungDiagrams,
      mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ))
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
    ∫ η, boolLagInteraction η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
  calc
    _ = ∫ η, boolLagInteraction η ∂(paperPlancherelMayaPMF t).toMeasure := by
      change _ = ∫ η, boolLagInteraction η
        ∂((poissonizedPlancherelPMF (t ^ 2)).map allMaya).toMeasure
      rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
        integral_map_of_stronglyMeasurable Measurable.of_discrete
          measurable_boolLagInteraction.stronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with Λ
      exact mayaLogEnergy_eq_boolLagInteraction Λ.2.1
    _ = _ := by rw [paperPlancherelMaya_toMeasure]

/-- Exact full-energy decomposition into the accepted non-correlation mean and
the actual lag-correlation series. -/
theorem integral_rankedPaperMayaEnergy_eq_besselMeanFromCorrelation (t : ℝ≥0)
    (ht : 1 ≤ (t : ℝ)) (input : BesselCorrelationFourierInput (t : ℝ)) :
    (∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
      besselMeanFromCorrelation (t : ℝ) := by
  have hY : Integrable (rankedPaperMayaEnergy (t : ℝ))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    (memLp_rankedPaperMayaEnergy t).integrable (by norm_num)
  have hRmem : MemLp (fun Λ : AllYoungDiagrams => (Λ.1 : ℝ)) 2
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure :=
    (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).2
      (integrable_rank_sq_poissonizedPlancherel (t ^ 2))
  have hR := hRmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hI : Integrable (fun Λ : AllYoungDiagrams =>
      mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ)))
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure := integrable_mayaLogEnergy t
  have hRint : (∫ Λ : AllYoungDiagrams,
      ((t : ℝ) ^ 2 - (2 * Real.log (t : ℝ)) * (Λ.1 : ℝ))
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
      (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 2 * Real.log (t : ℝ) := by
    rw [integral_sub (integrable_const _) (hR.const_mul _), integral_const_mul,
      integral_rank_poissonizedPlancherel]
    simp only [integral_const, probReal_univ, one_smul, NNReal.coe_pow]
    ring
  have henergy : (∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
      ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) =
      (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 2 * Real.log (t : ℝ) +
        2 * ∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
          ((∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
            (1 - besselMeanProfile (t : ℝ) j)) +
            besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ)) := by
    have hadd := integral_add ((integrable_const ((t : ℝ) ^ 2)).sub
      (hR.const_mul (2 * Real.log (t : ℝ)))) hI
    have hfun : (fun Λ : AllYoungDiagrams => rankedPaperMayaEnergy (t : ℝ) Λ) =
        (fun Λ => ((t : ℝ) ^ 2 - (2 * Real.log (t : ℝ)) * (Λ.1 : ℝ)) +
          mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ))) := by
      funext Λ
      have hc : Λ.2.1.card = Λ.1 := Λ.2.2
      rw [rankedPaperMayaEnergy, paperMayaEnergy, hc]
      ring
    rw [hfun]
    calc
      _ = (∫ Λ : AllYoungDiagrams,
          ((t : ℝ) ^ 2 - (2 * Real.log (t : ℝ)) * (Λ.1 : ℝ))
          ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) +
          ∫ Λ : AllYoungDiagrams,
            mayaLogEnergy Λ.2.1.card (fun i => (eta Λ.2.1 i : ℝ))
            ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure := hadd
      _ = _ := by
        rw [hRint, integral_mayaLogEnergy_eq_boolLagInteraction,
          integral_boolLagInteraction]
  have hsP := summable_log_mul_besselMeanProfile_lag ht
  have hsC : Summable (fun h : ℕ => Real.log ((h + 1 : ℕ) : ℝ) *
      besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ)) := by
    apply input.summable_log.congr
    intro h
    ring
  have hsplit : (∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
      ((∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile (t : ℝ) j)) +
        besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ))) =
      (∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
        (∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
          (1 - besselMeanProfile (t : ℝ) j))) +
      besselLagCorrelationTotal (t : ℝ) := by
    calc
      _ = ∑' h : ℕ, (Real.log ((h + 1 : ℕ) : ℝ) *
          (∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
            (1 - besselMeanProfile (t : ℝ) j)) +
          Real.log ((h + 1 : ℕ) : ℝ) *
            besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ)) := by
        apply tsum_congr
        intro h
        ring
      _ = (∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
          (∑' j : ℤ, besselMeanProfile (t : ℝ) (j + ((h + 1 : ℕ) : ℤ)) *
            (1 - besselMeanProfile (t : ℝ) j))) +
          ∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
            besselLagCorrelation (t : ℝ) ((h + 1 : ℕ) : ℤ) := hsP.tsum_add hsC
      _ = _ := by
        unfold besselLagCorrelationTotal
        congr 1
        apply tsum_congr
        intro h
        ring
  rw [henergy, hsplit]
  unfold besselMeanFromCorrelation besselNonCorrelationMean
  rw [integral_besselPairFirst_sq]
  linear_combination two_tsum_log_mul_besselMeanProfile_lag ht

/-- The genuine ranked Plancherel mean has the paper's logarithm-squared
error, once the actual lag Fourier input is supplied. -/
theorem exists_integral_rankedPaperMayaEnergy_sub_entropy_bound
    (inputs : ∀ s : ℝ, BesselCorrelationFourierInput s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) (ht : 1 ≤ (t : ℝ)),
      |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - sineEntropyConstant * (t : ℝ)| ≤
      C * (1 + Real.log (t : ℝ)) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselMeanFromCorrelation_sub_entropy_bound
  refine ⟨C, hCpos, ?_⟩
  intro t ht
  rw [integral_rankedPaperMayaEnergy_eq_besselMeanFromCorrelation t ht (inputs (t : ℝ))]
  exact hC (t : ℝ) ht (inputs (t : ℝ))

end

end LargestTypicalDegrees.PlancherelMaya
