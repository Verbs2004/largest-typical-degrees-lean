/-
Two-point mixtures of PMF couplings, with exact marginals and transport bounds.
-/
import FiniteFiberDisintegration

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase10

variable {α : Type*}

/-- A Boolean selector with weights `w0` on `false` and `w1` on `true`. -/
noncomputable def twoPointPMF (w0 w1 : ℝ≥0∞) (h : w0 + w1 = 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b w1 w0) (by
    rw [Fintype.sum_bool]
    simpa [add_comm] using h)

/-- The corresponding two-point mixture, with `ν₀` selected on `false`. -/
noncomputable def mixPMF (w0 w1 : ℝ≥0∞) (h : w0 + w1 = 1)
    (ν₀ ν₁ : PMF α) : PMF α :=
  (twoPointPMF w0 w1 h).bind (fun b => cond b ν₁ ν₀)

/-- The diagonal PMF coupling. -/
noncomputable def diagPMF (ν : PMF α) : PMF (α × α) := ν.map (fun a => (a, a))

/-- The swapped PMF coupling. -/
noncomputable def swapPMF (π : PMF (α × α)) : PMF (α × α) := π.map Prod.swap

@[simp] lemma diagPMF_map_fst (ν : PMF α) : (diagPMF ν).map Prod.fst = ν := by
  rw [diagPMF, PMF.map_comp]
  exact PMF.map_id ν

@[simp] lemma diagPMF_map_snd (ν : PMF α) : (diagPMF ν).map Prod.snd = ν := by
  rw [diagPMF, PMF.map_comp]
  exact PMF.map_id ν

@[simp] lemma swapPMF_map_fst (π : PMF (α × α)) :
    (swapPMF π).map Prod.fst = π.map Prod.snd := by
  simp [swapPMF, PMF.map_comp, Function.comp_def]

@[simp] lemma swapPMF_map_snd (π : PMF (α × α)) :
    (swapPMF π).map Prod.snd = π.map Prod.fst := by
  simp [swapPMF, PMF.map_comp, Function.comp_def]

lemma mem_support_diagPMF {ν : PMF α} {z : α × α}
    (hz : z ∈ (diagPMF ν).support) : z.1 = z.2 := by
  obtain ⟨a, _ha, hza⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact (congrArg Prod.fst hza).symm.trans (congrArg Prod.snd hza)

lemma mem_support_swapPMF {π : PMF (α × α)} {z : α × α}
    (hz : z ∈ (swapPMF π).support) : z.swap ∈ π.support := by
  obtain ⟨w, hw, hzw⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  simpa only [Prod.swap_prod_mk, Prod.mk.eta] using hzw.symm ▸ hw

/-- Existence of a PMF coupling on which the change of `f` is at most `c`. -/
def PMFTransportBound (ν ρ : PMF α) (f : α → ℝ) (c : ℝ) : Prop :=
  ∃ π : PMF (α × α), π.map Prod.fst = ν ∧ π.map Prod.snd = ρ ∧
    ∀ z, π z ≠ 0 → |f z.1 - f z.2| ≤ c

lemma pmfTransportBound_diag (ν : PMF α) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    PMFTransportBound ν ν f c := by
  refine ⟨diagPMF ν, diagPMF_map_fst ν, diagPMF_map_snd ν, ?_⟩
  intro z hz
  have hzz : z.1 = z.2 := mem_support_diagPMF ((PMF.mem_support_iff _ _).mpr hz)
  simp [hzz, hc]

/-- Mixing on the `false` branch with a diagonal and on the `true` branch with
`π` couples `ν₀` to the two-point mixture of `ν₀` and `ν₁`. -/
theorem pmfTransportBound_mix_left (w0 w1 : ℝ≥0∞) (h : w0 + w1 = 1)
    {ν₀ ν₁ : PMF α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hπ : PMFTransportBound ν₀ ν₁ f c) :
    PMFTransportBound ν₀ (mixPMF w0 w1 h ν₀ ν₁) f c := by
  rcases hπ with ⟨π, hfst, hsnd, hbound⟩
  let q := twoPointPMF w0 w1 h
  let P := q.bind (fun b => cond b π (diagPMF ν₀))
  have hPfst : P.map Prod.fst = ν₀ := by
    rw [show P.map Prod.fst = q.bind (fun b => (cond b π (diagPMF ν₀)).map Prod.fst) from
      PMF.map_bind q _ Prod.fst]
    have hbranches : (fun b => (cond b π (diagPMF ν₀)).map Prod.fst) = fun _ => ν₀ := by
      funext b
      cases b <;> simp [hfst]
    rw [hbranches, PMF.bind_const]
  have hPsnd : P.map Prod.snd = mixPMF w0 w1 h ν₀ ν₁ := by
    rw [show P.map Prod.snd = q.bind (fun b => (cond b π (diagPMF ν₀)).map Prod.snd) from
      PMF.map_bind q _ Prod.snd]
    have hbranches : (fun b => (cond b π (diagPMF ν₀)).map Prod.snd) =
        fun b => cond b ν₁ ν₀ := by
      funext b
      cases b <;> simp [hsnd]
    rw [hbranches]
    rfl
  refine ⟨P, hPfst, hPsnd, ?_⟩
  intro z hz
  obtain ⟨b, _hb, hz⟩ := (PMF.mem_support_bind_iff q _ z).mp
    ((PMF.mem_support_iff P z).mpr hz)
  cases b with
  | false =>
      have hzz : z.1 = z.2 := mem_support_diagPMF hz
      simp [hzz, hc]
  | true => exact hbound z ((PMF.mem_support_iff π z).mp hz)

/-- The corresponding coupling with `ν₁` as first marginal, using the
swapped supplied coupling on the `false` branch. -/
theorem pmfTransportBound_mix_right (w0 w1 : ℝ≥0∞) (h : w0 + w1 = 1)
    {ν₀ ν₁ : PMF α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hπ : PMFTransportBound ν₀ ν₁ f c) :
    PMFTransportBound ν₁ (mixPMF w0 w1 h ν₀ ν₁) f c := by
  rcases hπ with ⟨π, hfst, hsnd, hbound⟩
  let q := twoPointPMF w0 w1 h
  let P := q.bind (fun b => cond b (diagPMF ν₁) (swapPMF π))
  have hPfst : P.map Prod.fst = ν₁ := by
    rw [show P.map Prod.fst = q.bind
      (fun b => (cond b (diagPMF ν₁) (swapPMF π)).map Prod.fst) from
      PMF.map_bind q _ Prod.fst]
    have hbranches : (fun b => (cond b (diagPMF ν₁) (swapPMF π)).map Prod.fst) =
        fun _ => ν₁ := by
      funext b
      cases b <;> simp [hsnd]
    rw [hbranches, PMF.bind_const]
  have hPsnd : P.map Prod.snd = mixPMF w0 w1 h ν₀ ν₁ := by
    rw [show P.map Prod.snd = q.bind
      (fun b => (cond b (diagPMF ν₁) (swapPMF π)).map Prod.snd) from
      PMF.map_bind q _ Prod.snd]
    have hbranches : (fun b => (cond b (diagPMF ν₁) (swapPMF π)).map Prod.snd) =
        fun b => cond b ν₁ ν₀ := by
      funext b
      cases b <;> simp [hfst]
    rw [hbranches]
    rfl
  refine ⟨P, hPfst, hPsnd, ?_⟩
  intro z hz
  obtain ⟨b, _hb, hz⟩ := (PMF.mem_support_bind_iff q _ z).mp
    ((PMF.mem_support_iff P z).mpr hz)
  cases b with
  | false =>
      have hw := mem_support_swapPMF hz
      rw [abs_sub_comm]
      exact hbound z.swap ((PMF.mem_support_iff π z.swap).mp hw)
  | true =>
      have hzz : z.1 = z.2 := mem_support_diagPMF hz
      simp [hzz, hc]

end LargestTypicalDegrees.Concentration.Phase10
