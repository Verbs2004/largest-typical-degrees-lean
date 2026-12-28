/- Uniform convergence on compact sets for scalar multiples of continuous
functions, and finite sums of such limits. -/
import StableHurwitz

open scoped BigOperators Topology
open Finset Filter Set Metric

namespace LargestTypicalDegrees.Concentration.Phase6

variable {X : Type*} [TopologicalSpace X]

/-- Scalar multiplication of a fixed continuous function preserves locally
uniform convergence on compact sets. -/
theorem tendstoUniformlyOn_mul_of_compact
    {K : Set X} (hK : IsCompact K) {a : ℕ → ℂ} {c : ℂ}
    (ha : Tendsto a atTop (𝓝 c)) {g : X → ℂ} (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun n z => a n * g z) (fun z => c * g z) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKne hg.norm
  let B := ‖g x‖
  have hB : 0 ≤ B := norm_nonneg _
  have ha0 : Tendsto (fun n => c - a n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := c)).sub ha
  have hanorm : Tendsto (fun n => ‖c - a n‖) atTop (𝓝 0) := by
    simpa using ha0.norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpos : 0 < B + 1 := by linarith
  filter_upwards [hanorm.eventually (gt_mem_nhds (div_pos hε hpos))] with n hn z hz
  have hgz : ‖g z‖ ≤ B := hmax hz
  have hmul : ‖c - a n‖ * (B + 1) < ε := (lt_div_iff₀ hpos).mp hn
  calc
    dist (c * g z) (a n * g z) = ‖c - a n‖ * ‖g z‖ := by
      rw [dist_eq_norm, ← sub_mul, norm_mul]
    _ ≤ ‖c - a n‖ * B := mul_le_mul_of_nonneg_left hgz (norm_nonneg _)
    _ ≤ ‖c - a n‖ * (B + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε := hmul

/-- The corresponding statement for locally uniform convergence on the whole
complex line. -/
theorem tendstoLocallyUniformlyOn_mul
    [LocallyCompactSpace X] {a : ℕ → ℂ} {c : ℂ} (ha : Tendsto a atTop (𝓝 c))
    {g : X → ℂ} (hg : Continuous g) :
    TendstoLocallyUniformlyOn (fun n z => a n * g z) (fun z => c * g z)
      atTop Set.univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  exact tendstoUniformlyOn_mul_of_compact hK ha hg.continuousOn

/-- Finite sums of locally uniform limits on the complex line. -/
theorem tendstoLocallyUniformlyOn_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → X → ℂ) (b : ι → X → ℂ)
    (h : ∀ i ∈ s, TendstoLocallyUniformlyOn (a i) (b i) atTop Set.univ) :
    TendstoLocallyUniformlyOn (fun n z => ∑ i ∈ s, a i n z)
      (fun z => ∑ i ∈ s, b i z) atTop Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
      simpa using (tendsto_const_nhds.tendstoUniformlyOn_const (Set.univ : Set X))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end LargestTypicalDegrees.Concentration.Phase6
