/-
A polynomial Hurwitz zero-persistence lemma and its application to strict
real stability on finitely many variables.
-/
import StableOption
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open scoped BigOperators Polynomial Topology
open Finset Filter Set Metric

namespace LargestTypicalDegrees.Concentration.Phase6

open MvPolynomial

variable {α : Type*}

/-- The ordinary complex polynomial obtained by restricting to an affine
complex line. -/
noncomputable def lineSlice (z v : α → ℂ) (f : MvPolynomial α ℝ) : ℂ[X] :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) f

@[simp] lemma eval_lineSlice (z v : α → ℂ) (f : MvPolynomial α ℝ) (t : ℂ) :
    (lineSlice z v f).eval t =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => z i + t * v i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [lineSlice]
  | add p q hp hq =>
      rw [show lineSlice z v (p + q) = lineSlice z v p + lineSlice z v q by
        simp [lineSlice]]
      simp only [Polynomial.eval_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p i hp =>
      rw [show lineSlice z v (p * X i) = lineSlice z v p *
        (Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) by simp [lineSlice]]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

/-- Isolated zeros of a nonzero complex polynomial persist to sufficiently
close polynomial approximants.  This is the elementary local form of
Hurwitz's theorem needed below. -/
theorem exists_eval_eq_zero_of_tendstoUniformlyOn
    {F : ℕ → ℂ[X]} {q : ℂ[X]} {z₀ : ℂ} {r : ℝ}
    (hconv : TendstoUniformlyOn (fun n z => (F n).eval z) (fun z => q.eval z)
      atTop (closedBall z₀ r))
    (hr : 0 < r) (hq : q ≠ 0) (hq0 : q.eval z₀ = 0) :
    ∃ n z, z ∈ closedBall z₀ r ∧ (F n).eval z = 0 := by
  have hqan : AnalyticOnNhd ℂ (fun z => q.eval z) Set.univ :=
    AnalyticOnNhd.eval_polynomial q
  have hne : ∀ᶠ z in 𝓝[≠] z₀, q.eval z ≠ 0 := by
    rcases hqan z₀ (Set.mem_univ _) |>.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply hq
      apply Polynomial.funext
      intro z
      have heq := hqan.eq_of_eventuallyEq analyticOnNhd_const h
      have hz := congrFun heq z
      simpa using hz
    · exact h
  have hr' : closedBall z₀ r ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ hr
  obtain ⟨ρ, hρ, hρr, hρne⟩ : ∃ ρ > 0, closedBall z₀ ρ ⊆ closedBall z₀ r ∧
      ∀ z ∈ closedBall z₀ ρ, z ≠ z₀ → q.eval z ≠ 0 := by
    have hb : ∀ᶠ z in 𝓝 z₀, z ∈ closedBall z₀ r ∧ (z ≠ z₀ → q.eval z ≠ 0) := by
      filter_upwards [hr', eventually_nhdsWithin_iff.mp hne] with z hz hne'
      exact ⟨hz, hne'⟩
    obtain ⟨ρ, hρ, hsub⟩ := (nhds_basis_closedBall.mem_iff).mp hb
    exact ⟨ρ, hρ, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩
  have hconvρ := hconv.mono hρr
  have hcont : ContinuousOn (fun z => ‖q.eval z‖) (sphere z₀ ρ) :=
    q.continuous.norm.continuousOn
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le) hcont
  have hwne : w ≠ z₀ := by
    intro h
    have hdist : dist w z₀ = ρ := mem_sphere.mp hw
    rw [h, dist_self] at hdist
    exact hρ.ne' hdist.symm
  have hμ : 0 < ‖q.eval w‖ := norm_pos_iff.mpr (hρne w (sphere_subset_closedBall hw) hwne)
  let μ := ‖q.eval w‖
  have hbound : ∀ z ∈ sphere z₀ ρ, μ ≤ ‖q.eval z‖ := fun z hz => hmin hz
  have hsmall : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ,
      dist (q.eval z) ((F n).eval z) < μ / 4 := by
    exact (Metric.tendstoUniformlyOn_iff.mp hconvρ) (μ / 4) (by positivity)
  obtain ⟨n, hn⟩ := hsmall.exists
  refine ⟨n, ?_⟩
  have hcenter : dist (q.eval z₀) ((F n).eval z₀) < μ / 4 :=
    hn z₀ (mem_closedBall_self hρ.le)
  have ha : ‖(F n).eval z₀‖ < μ / 4 := by
    rw [hq0] at hcenter
    simpa [dist_eq_norm] using hcenter
  have hlower : ∀ z ∈ sphere z₀ ρ,
      μ / 2 ≤ ‖(F n).eval z - (F n).eval z₀‖ := by
    intro z hz
    have hz' : z ∈ closedBall z₀ ρ := sphere_subset_closedBall hz
    have hdist := hn z hz'
    have hμz := hbound z hz
    have htri : ‖q.eval z‖ ≤ ‖(F n).eval z - (F n).eval z₀‖ +
        ‖q.eval z - (F n).eval z‖ + ‖(F n).eval z₀‖ := by
      calc
        ‖q.eval z‖ = ‖((F n).eval z - (F n).eval z₀) +
            (q.eval z - (F n).eval z) + (F n).eval z₀‖ := by congr 1; ring
        _ ≤ ‖(F n).eval z - (F n).eval z₀‖ +
            ‖q.eval z - (F n).eval z‖ + ‖(F n).eval z₀‖ := by
          have h₁ := norm_add_le
            (((F n).eval z - (F n).eval z₀) + (q.eval z - (F n).eval z))
            ((F n).eval z₀)
          have h₂ := norm_add_le ((F n).eval z - (F n).eval z₀)
            (q.eval z - (F n).eval z)
          linarith
    rw [dist_eq_norm] at hdist
    linarith
  have hfreq : ∃ᶠ z in 𝓝 z₀, (F n).eval z ≠ (F n).eval z₀ := by
    by_contra h
    have hlocal : ∀ᶠ z in 𝓝 z₀, (F n).eval z = (F n).eval z₀ := by
      simpa only [not_frequently, not_not] using h
    have heq := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F n)).eq_of_eventuallyEq
      (g := fun _ : ℂ => (F n).eval z₀) (analyticOnNhd_const (𝕜 := ℂ)) hlocal
    have hwval := congrFun heq w
    have hb := hlower w hw
    simp only [hwval, sub_self, norm_zero] at hb
    linarith
  have hdiff : DiffContOnCl ℂ (fun z => (F n).eval z) (ball z₀ ρ) :=
    ⟨(F n).differentiableOn, (F n).continuous.continuousOn⟩
  have hsub := hdiff.ball_subset_image_closedBall hρ hlower hfreq
  have hzero_mem : (0 : ℂ) ∈ ball ((F n).eval z₀) ((μ / 2) / 2) := by
    rw [mem_ball]
    have ha' : ‖(F n).eval z₀‖ < (μ / 2) / 2 := by linarith
    simpa [dist_eq_norm] using ha'
  obtain ⟨z, hz, hzero⟩ := hsub hzero_mem
  exact ⟨z, hρr hz, hzero⟩

/-- A locally uniform, nonzero limit of strict real-stable polynomials is
strict real-stable.  Finite dimensionality makes the upper half-space open
and permits restriction to a generic affine line. -/
theorem strongRayleighRealPolynomial_of_tendstoLocallyUniformlyOn
    [Fintype α] {F : ℕ → MvPolynomial α ℝ} {f : MvPolynomial α ℝ}
    (hF : ∀ n, StrongRayleighRealPolynomial (F n))
    (hlim : TendstoLocallyUniformlyOn
      (fun n z => MvPolynomial.eval₂ Complex.ofRealHom z (F n))
      (fun z => MvPolynomial.eval₂ Complex.ofRealHom z f) atTop Set.univ)
    (hf : f ≠ 0) : StrongRayleighRealPolynomial f := by
  intro z hz
  by_contra hzero
  have hex : ∃ w : α → ℂ, MvPolynomial.eval₂ Complex.ofRealHom w f ≠ 0 := by
    by_contra! hall
    have hm : MvPolynomial.map Complex.ofRealHom f = 0 := by
      apply MvPolynomial.funext
      intro w
      rw [← MvPolynomial.eval₂_eq_eval_map]
      simp [hall w]
    have hf0 : f = 0 := by
      apply (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective).eq_iff.mp
      simpa using hm
    exact hf hf0
  obtain ⟨w, hw⟩ := hex
  let v : α → ℂ := fun i => w i - z i
  let ℓ : ℂ → α → ℂ := fun t i => z i + t * v i
  let q : ℂ[X] := lineSlice z v f
  have hq0 : q.eval 0 = 0 := by
    simpa [q, eval_lineSlice] using hzero
  have hq : q ≠ 0 := by
    intro hq'
    have h1 : q.eval 1 = 0 := by simp [hq']
    rw [show q.eval 1 = MvPolynomial.eval₂ Complex.ofRealHom w f by
      dsimp [q]
      rw [eval_lineSlice]
      congr 1
      funext i
      simp [v]] at h1
    exact hw h1
  let U : Set ℂ := {t | ∀ i, 0 < ((z i + t * v i).im)}
  have hUopen : IsOpen U := by
    dsimp [U]
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (by fun_prop)
  have h0U : (0 : ℂ) ∈ U := by
    intro i
    simpa [U] using hz i
  obtain ⟨r, hr, hUr⟩ := (Metric.nhds_basis_closedBall.mem_iff).mp
    (hUopen.mem_nhds h0U)
  have hlinecont : Continuous ℓ := by
    dsimp [ℓ]
    fun_prop
  have hloc := hlim.comp (t := Set.univ) ℓ (fun _ _ => Set.mem_univ _)
    hlinecont.continuousOn
  have hconv0 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) r)).mp (hloc.mono (Set.subset_univ _))
  have hconv : TendstoUniformlyOn
      (fun n t => (lineSlice z v (F n)).eval t) (fun t => q.eval t)
      atTop (closedBall 0 r) := by
    simpa only [Function.comp_def, eval_lineSlice, q, ℓ] using hconv0
  obtain ⟨n, t, ht, hzero'⟩ := exists_eval_eq_zero_of_tendstoUniformlyOn
    hconv hr hq hq0
  have hne := hF n (ℓ t) (fun i => hUr ht i)
  rw [show (lineSlice z v (F n)).eval t =
    MvPolynomial.eval₂ Complex.ofRealHom (ℓ t) (F n) by
      simp [eval_lineSlice, ℓ]] at hzero'
  exact hne hzero'

end LargestTypicalDegrees.Concentration.Phase6
