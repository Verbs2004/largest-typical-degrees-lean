/-
The sharp one-sided exponential bound for a centred two-point random variable
whose two values are at most one apart.  This is the binary-martingale step in
Pemantle--Peres's nonlinear rank-function concentration argument.
-/
import Mathlib

open scoped BigOperators
open Set

namespace LargestTypicalDegrees.Concentration.Phase7

/-- The Poisson exponential kernel `exp t - 1 - t`. -/
noncomputable def poissonExpKernel (t : ℝ) : ℝ := Real.exp t - 1 - t

lemma poissonExpKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ poissonExpKernel t := by
  have h := Real.add_one_le_exp t
  dsimp [poissonExpKernel]
  linarith

lemma hasDerivAt_poissonExpKernel (t : ℝ) :
    HasDerivAt poissonExpKernel (Real.exp t - 1) t := by
  unfold poissonExpKernel
  convert (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)) using 1 <;>
    (try ext x) <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq, sub_zero] <;> ring

lemma monotoneOn_poissonExpKernel : MonotoneOn poissonExpKernel (Set.Ici 0) := by
  have hd : Differentiable ℝ poissonExpKernel :=
    fun t => (hasDerivAt_poissonExpKernel t).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact hd.continuous.continuousOn
  · exact hd.differentiableOn.mono interior_subset
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_poissonExpKernel t).deriv]
    have ht0 : 0 ≤ t := ht.le
    have h := Real.add_one_le_exp t
    linarith

/-- The centred two-point exponential moment, with the first point having
probability `p` and separation `d` from the second. -/
noncomputable def binaryCenteredMGF (p d t : ℝ) : ℝ :=
  p * Real.exp (t * ((1 - p) * d)) +
    (1 - p) * Real.exp (t * (-p * d))

lemma binaryCenteredMGF_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d t : ℝ) :
    0 < binaryCenteredMGF p d t := by
  unfold binaryCenteredMGF
  by_cases hp : p = 0
  · simp [hp, Real.exp_pos]
  by_cases hq : p = 1
  · simp [hq, Real.exp_pos]
  have hp' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hq' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hq)
  positivity

/-- The unit-separation binary inequality for nonnegative exponential
parameters.  The proof compares logarithmic derivatives; after cancellation,
their difference is a multiple of `(exp t - 1)^2`. -/
lemma binaryCenteredMGF_unit_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) :
    binaryCenteredMGF p 1 t ≤
      Real.exp (p * (1 - p) * poissonExpKernel t) := by
  let L : ℝ → ℝ := fun x => binaryCenteredMGF p 1 x
  let R : ℝ → ℝ := fun x => p * (1 - p) * poissonExpKernel x
  let F : ℝ → ℝ := fun x => Real.log (L x) - R x
  have hLpos (x : ℝ) : 0 < L x := binaryCenteredMGF_pos hp0 hp1 1 x
  have hLder (x : ℝ) : HasDerivAt L
      (p * (1 - p) * (Real.exp ((1 - p) * x) - Real.exp (-p * x))) x := by
    have hlinA : HasDerivAt (fun y : ℝ => (1 - p) * y) (1 - p) x := by
      simpa using (hasDerivAt_id x).const_mul (1 - p)
    have hlinB : HasDerivAt (fun y : ℝ => -p * y) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have hA := hlinA.exp
    have hB := hlinB.exp
    have h := (hA.const_mul p).add (hB.const_mul (1 - p))
    have hdereq : p * (1 - p) *
        (Real.exp ((1 - p) * x) - Real.exp (-p * x)) =
        p * (Real.exp ((1 - p) * x) * (1 - p)) +
          (1 - p) * (Real.exp (-p * x) * -p) := by ring
    rw [hdereq]
    have hfun : L = (fun y => p * Real.exp ((1 - p) * y)) +
        (fun y => (1 - p) * Real.exp (-p * y)) := by
      funext y
      simp only [L, binaryCenteredMGF, Pi.add_apply]
      ring
    rw [hfun]
    exact h
  have hFder (x : ℝ) : HasDerivAt F
      ((p * (1 - p) * (Real.exp ((1 - p) * x) - Real.exp (-p * x))) / L x -
        p * (1 - p) * (Real.exp x - 1)) x := by
    have hlog := (hLder x).log (hLpos x).ne'
    have hR := (hasDerivAt_poissonExpKernel x).const_mul (p * (1 - p))
    exact hlog.sub hR
  have hkey (x : ℝ) :
      (Real.exp x - 1) * L x -
          (Real.exp ((1 - p) * x) - Real.exp (-p * x)) =
        p * Real.exp (-p * x) * (Real.exp x - 1) ^ 2 := by
    have h2 : Real.exp x * Real.exp (-p * x) = Real.exp ((1 - p) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : Real.exp x * Real.exp ((1 - p) * x) =
        Real.exp (-p * x) * (Real.exp x) ^ 2 := by
      rw [← h2]
      ring
    calc
      (Real.exp x - 1) * L x -
          (Real.exp ((1 - p) * x) - Real.exp (-p * x)) =
        p * (Real.exp x * Real.exp ((1 - p) * x)) +
          (1 - p) * (Real.exp x * Real.exp (-p * x)) -
          p * Real.exp ((1 - p) * x) - (1 - p) * Real.exp (-p * x) -
          Real.exp ((1 - p) * x) + Real.exp (-p * x) := by
            dsimp [L, binaryCenteredMGF]
            ring
      _ = p * Real.exp (-p * x) * (Real.exp x - 1) ^ 2 := by
        rw [h1, ← h2]
        ring
  have hanti : AntitoneOn F (Set.Ici 0) := by
    have hd : Differentiable ℝ F := fun x => (hFder x).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hd.continuous.continuousOn
    · exact hd.differentiableOn.mono interior_subset
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hFder x).deriv]
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (hLpos x)).mpr
      have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
      have hnon : 0 ≤ p * (1 - p) *
          (p * Real.exp (-p * x) * (Real.exp x - 1) ^ 2) := by positivity
      have hid := congrArg (fun y : ℝ => p * (1 - p) * y) (hkey x)
      calc
        p * (1 - p) * (Real.exp ((1 - p) * x) - Real.exp (-p * x)) =
            p * (1 - p) * (Real.exp x - 1) * L x -
              p * (1 - p) * (p * Real.exp (-p * x) * (Real.exp x - 1) ^ 2) := by
                rw [← hid]
                ring
        _ ≤ p * (1 - p) * (Real.exp x - 1) * L x := sub_le_self _ hnon
  have hFt : F t ≤ F 0 := hanti (by simp) (by exact ht) ht
  have hF0 : F 0 = 0 := by
    dsimp [F, L, R, binaryCenteredMGF, poissonExpKernel]
    simp
  rw [hF0] at hFt
  have hlog : Real.log (L t) ≤ R t := by
    dsimp [F] at hFt
    linarith
  calc
    binaryCenteredMGF p 1 t = L t := rfl
    _ = Real.exp (Real.log (L t)) := (Real.exp_log (hLpos t)).symm
    _ ≤ Real.exp (R t) := Real.exp_le_exp.mpr hlog

/-- Binary centered-MGF bound for a nonnegative separation at most one. -/
lemma binaryCenteredMGF_le_of_nonneg {p d t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 ≤ t) :
    binaryCenteredMGF p d t ≤
      Real.exp (p * (1 - p) * poissonExpKernel t) := by
  have hunit := binaryCenteredMGF_unit_le hp0 hp1 (mul_nonneg ht hd0)
  have hker : poissonExpKernel (t * d) ≤ poissonExpKernel t := by
    apply monotoneOn_poissonExpKernel
    · exact mul_nonneg ht hd0
    · exact ht
    · nlinarith
  calc
    binaryCenteredMGF p d t = binaryCenteredMGF p 1 (t * d) := by
      unfold binaryCenteredMGF
      congr 2 <;> ring
    _ ≤ Real.exp (p * (1 - p) * poissonExpKernel (t * d)) := hunit
    _ ≤ Real.exp (p * (1 - p) * poissonExpKernel t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hker (mul_nonneg hp0 (sub_nonneg.mpr hp1))

/-- **Two-point Bennett/Poisson bound.**  A centred random variable supported
on two values at most one apart has one-sided MGF at most the Poisson kernel
with parameter `p(1-p)`.  This is exactly the induction inequality needed for
nonlinear rank statistics; no independence is assumed in this lemma. -/
theorem binaryCenteredMGF_le {p d t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : |d| ≤ 1) (ht : 0 ≤ t) :
    binaryCenteredMGF p d t ≤
      Real.exp (p * (1 - p) * poissonExpKernel t) := by
  rcases abs_le.mp hd with ⟨hdneg, hdpos⟩
  by_cases hd0 : 0 ≤ d
  · exact binaryCenteredMGF_le_of_nonneg hp0 hp1 hd0 hdpos ht
  · have h := binaryCenteredMGF_le_of_nonneg (p := 1 - p) (d := -d) (t := t)
      (sub_nonneg.mpr hp1) (by linarith) (by linarith) (by linarith) ht
    have heq : binaryCenteredMGF p d t = binaryCenteredMGF (1 - p) (-d) t := by
      unfold binaryCenteredMGF
      have eA : t * ((1 - (1 - p)) * (-d)) = t * (-p * d) := by ring
      have eB : t * (-(1 - p) * (-d)) = t * ((1 - p) * d) := by ring
      rw [eA, eB]
      ring
    rw [heq]
    have hpq : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
    rw [hpq] at h
    exact h

end LargestTypicalDegrees.Concentration.Phase7
