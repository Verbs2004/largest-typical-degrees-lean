/-
Real-rootedness from the upper-half-plane condition.

For a real polynomial with nonnegative coefficients, excluding roots in the
open upper half-plane forces all complex roots to be real and nonpositive.
This is the algebraic input behind the total-count step of
Pemantle--Peres.  No assertion about multivariate stability or conditional
laws is made in this file.
-/
import Mathlib

open scoped BigOperators Topology NNReal ENNReal ComplexConjugate
open Finset Filter Polynomial

namespace LargestTypicalDegrees.Concentration

/-- A real polynomial has no roots in the open upper half-plane. -/
def NoUpperHalfPlaneRoots (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0

/-- A nonzero polynomial with nonnegative coefficients is strictly positive
at every strictly positive real point. -/
lemma eval_pos_of_coeff_nonneg {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  have hex : ∃ n, p.coeff n ≠ 0 := by
    by_contra h
    apply hp
    ext n
    by_contra hn
    exact h ⟨n, hn⟩
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i _hi
    exact mul_nonneg (hcoeff i) (pow_nonneg hx.le _)
  · obtain ⟨n, hn⟩ := hex
    refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_ne_zero hn)), ?_⟩
    exact mul_pos (lt_of_le_of_ne (hcoeff n) (Ne.symm hn)) (pow_pos hx n)

lemma aeval_eq_zero_of_mem_roots_map {p : ℝ[X]} {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) : aeval z p = 0 := by
  have hr := (Polynomial.mem_roots'.mp hz).2
  simpa only [Polynomial.IsRoot.def, Polynomial.aeval_def, ← Polynomial.eval_map] using hr

lemma aeval_conj_eq_zero_of_mem_roots_map {p : ℝ[X]} {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    aeval ((starRingEnd ℂ) z) p = 0 := by
  rw [Polynomial.aeval_conj, aeval_eq_zero_of_mem_roots_map hz, map_zero]

/-- Conjugate symmetry and the upper-half-plane condition force every complex
root to have zero imaginary part. -/
theorem im_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hupper : NoUpperHalfPlaneRoots p) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) : z.im = 0 := by
  by_contra him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hzero := aeval_conj_eq_zero_of_mem_roots_map hz
    have hpos' : 0 < ((starRingEnd ℂ) z).im := by simp; linarith
    exact hupper _ hpos' hzero
  · exact hupper z hpos (aeval_eq_zero_of_mem_roots_map hz)

/-- Every root lies in the range of the real-to-complex algebra map. -/
theorem mem_algebraMap_range_of_mem_roots_map_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hupper : NoUpperHalfPlaneRoots p) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    z ∈ (algebraMap ℝ ℂ).range := by
  have him := im_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · simp
  · simp [him]

/-- The real-rooted splitting conclusion. -/
theorem splits_of_noUpperHalfPlaneRoots {p : ℝ[X]}
    (hupper : NoUpperHalfPlaneRoots p) : p.Splits := by
  apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro z hz
  exact mem_algebraMap_range_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz

/-- A complex root is real and evaluates the original real polynomial to zero
at its real part. -/
lemma eval_re_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hupper : NoUpperHalfPlaneRoots p) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) : p.eval z.re = 0 := by
  have him := im_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz
  have hzre : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hzero := aeval_eq_zero_of_mem_roots_map hz
  rw [hzre, Polynomial.aeval_def] at hzero
  have hzero' : ((Polynomial.eval (R := ℝ) z.re p : ℝ) : ℂ) = 0 := by
    have hx : (z.re : ℂ) = algebraMap ℝ ℂ z.re := by rfl
    rw [hx, Polynomial.eval₂_at_apply] at hzero
    exact hzero
  exact_mod_cast hzero'

/-- Nonnegative coefficients force all roots to be nonpositive. -/
theorem re_nonpos_of_mem_roots_map_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hp : p ≠ 0) (hcoeff : ∀ n, 0 ≤ p.coeff n)
    (hupper : NoUpperHalfPlaneRoots p) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) : z.re ≤ 0 := by
  have hzero := eval_re_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz
  by_contra hpos
  have hx : 0 < z.re := lt_of_not_ge hpos
  have := eval_pos_of_coeff_nonneg hp hcoeff hx
  linarith

/-- Combined root-location theorem, in a form convenient for later
factorization into real linear factors. -/
theorem root_real_nonpos_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hp : p ≠ 0) (hcoeff : ∀ n, 0 ≤ p.coeff n)
    (hupper : NoUpperHalfPlaneRoots p) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    ∃ x : ℝ, x ≤ 0 ∧ z = (x : ℂ) ∧ p.eval x = 0 := by
  refine ⟨z.re, re_nonpos_of_mem_roots_map_of_noUpperHalfPlaneRoots
    hp hcoeff hupper hz, ?_, eval_re_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz⟩
  have him := im_eq_zero_of_mem_roots_map_of_noUpperHalfPlaneRoots hupper hz
  apply Complex.ext <;> simp [him]

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- Real version of nonpositivity, retaining root multiplicities. -/
theorem nonpos_of_mem_roots {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) (hupper : NoUpperHalfPlaneRoots p)
    {r : ℝ} (hr : r ∈ p.roots) : r ≤ 0 := by
  have hsplit := splits_of_noUpperHalfPlaneRoots hupper
  have hz : (r : ℂ) ∈ (p.map (algebraMap ℝ ℂ)).roots := by
    rw [hsplit.roots_map]
    exact Multiset.mem_map.mpr ⟨r, hr, rfl⟩
  have h := re_nonpos_of_mem_roots_map_of_noUpperHalfPlaneRoots
    hp hcoeff hupper hz
  simpa using h

/-- Bernoulli parameter associated to a nonpositive root. -/
noncomputable def bernoulliParam (r : ℝ) : ℝ := (1 - r)⁻¹

lemma bernoulliParam_mem_unitInterval {r : ℝ} (hr : r ≤ 0) :
    bernoulliParam r ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 1 ≤ 1 - r := by linarith
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hd⟩

/-- Linear root factors are scaled Bernoulli generating factors. -/
lemma sub_root_eq_scaled_bernoulli {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) (hupper : NoUpperHalfPlaneRoots p)
    {r : ℝ} (hr : r ∈ p.roots) (x : ℝ) :
    x - r = (1 - r) * ((1 - bernoulliParam r) + bernoulliParam r * x) := by
  have hr0 := nonpos_of_mem_roots hp hcoeff hupper hr
  have hd : 1 - r ≠ 0 := by linarith
  dsimp [bernoulliParam]
  field_simp [hd]
  ring

/-- **Bernoulli generating-function factorization.**  With the normalization
`p(1)=1`, evaluation at any real `x` is the product of the Bernoulli factors
associated to all roots, counted with multiplicity. -/
theorem eval_eq_prod_bernoulli_of_noUpperHalfPlaneRoots
    {p : ℝ[X]} (hp : p ≠ 0) (hcoeff : ∀ n, 0 ≤ p.coeff n)
    (hupper : NoUpperHalfPlaneRoots p) (hnorm : p.eval 1 = 1) (x : ℝ) :
    p.eval x = (p.roots.map
      (fun r => (1 - bernoulliParam r) + bernoulliParam r * x)).prod := by
  let B : ℝ → ℝ := fun r => (1 - bernoulliParam r) + bernoulliParam r * x
  have hfactor : p.roots.map (fun r => x - r) =
      p.roots.map (fun r => (1 - r) * B r) := by
    apply Multiset.map_congr rfl
    intro r hr
    exact sub_root_eq_scaled_bernoulli hp hcoeff hupper hr x
  have hnormfactor : p.leadingCoeff * (p.roots.map (fun r => 1 - r)).prod = 1 := by
    have h := (splits_of_noUpperHalfPlaneRoots hupper).eval_eq_prod_roots 1
    rw [hnorm] at h
    exact h.symm
  have heval := (splits_of_noUpperHalfPlaneRoots hupper).eval_eq_prod_roots x
  rw [hfactor, Multiset.prod_map_mul] at heval
  calc
    p.eval x = p.leadingCoeff *
        ((p.roots.map (fun r => 1 - r)).prod * (p.roots.map B).prod) := heval
    _ = (p.leadingCoeff * (p.roots.map (fun r => 1 - r)).prod) *
        (p.roots.map B).prod := by ring
    _ = (p.roots.map B).prod := by rw [hnormfactor, one_mul]
    _ = (p.roots.map
      (fun r => (1 - bernoulliParam r) + bernoulliParam r * x)).prod := rfl

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- Product form of the elementary Bernoulli-to-Poisson MGF majorant. -/
lemma prod_bernoulli_le_exp (s : Multiset ℝ) (q : ℝ → ℝ)
    (hq : ∀ r ∈ s, q r ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (s.map (fun r => (1 - q r) + q r * Real.exp u)).prod ≤
      Real.exp ((s.map q).sum * (Real.exp u - 1)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have hqr : q r ∈ Set.Icc (0 : ℝ) 1 := hq r (Multiset.mem_cons_self r s)
    have hqs : ∀ t ∈ s, q t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      exact hq t (Multiset.mem_cons_of_mem ht)
    have hfactor : (1 - q r) + q r * Real.exp u ≤
        Real.exp (q r * (Real.exp u - 1)) := by
      have h := Real.add_one_le_exp (q r * (Real.exp u - 1))
      have heq : (1 - q r) + q r * Real.exp u =
          1 + q r * (Real.exp u - 1) := by ring
      rw [heq]
      simpa [add_comm] using h
    have hnonneg (t : ℝ) (ht : t ∈ s) :
        0 ≤ (1 - q t) + q t * Real.exp u := by
      have hqt := hqs t ht
      exact add_nonneg (sub_nonneg.mpr hqt.2) (mul_nonneg hqt.1 (Real.exp_pos _).le)
    have hprod : 0 ≤ (s.map (fun t => (1 - q t) + q t * Real.exp u)).prod := by
      apply Multiset.prod_nonneg
      intro a ha
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
      exact hnonneg t ht
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    calc
      ((1 - q r) + q r * Real.exp u) *
          (s.map (fun t => (1 - q t) + q t * Real.exp u)).prod ≤
        Real.exp (q r * (Real.exp u - 1)) *
          Real.exp ((s.map q).sum * (Real.exp u - 1)) :=
      mul_le_mul hfactor (ih hqs) hprod (Real.exp_pos _).le
      _ = Real.exp ((q r + (s.map q).sum) * (Real.exp u - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Mean parameter in the Bernoulli factorization. -/
noncomputable def poissonMean (p : ℝ[X]) : ℝ := (p.roots.map bernoulliParam).sum

/-- Poissonian majorant for the total-count probability generating function. -/
theorem eval_exp_le_exp_poissonMean {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) (hupper : NoUpperHalfPlaneRoots p)
    (hnorm : p.eval 1 = 1) (u : ℝ) :
    p.eval (Real.exp u) ≤
      Real.exp (poissonMean p * (Real.exp u - 1)) := by
  rw [eval_eq_prod_bernoulli_of_noUpperHalfPlaneRoots hp hcoeff hupper hnorm]
  exact prod_bernoulli_le_exp p.roots bernoulliParam
    (fun r hr => bernoulliParam_mem_unitInterval
      (nonpos_of_mem_roots hp hcoeff hupper hr)) u

/-- Centered Poissonian MGF majorant, the generating-function content of
Pemantle--Peres Lemma 4.2. -/
theorem eval_exp_mul_exp_neg_mul_poissonMean_le
    {p : ℝ[X]} (hp : p ≠ 0) (hcoeff : ∀ n, 0 ≤ p.coeff n)
    (hupper : NoUpperHalfPlaneRoots p) (hnorm : p.eval 1 = 1) (u : ℝ) :
    p.eval (Real.exp u) * Real.exp (-u * poissonMean p) ≤
      Real.exp (poissonMean p * (Real.exp u - 1 - u)) := by
  have h := eval_exp_le_exp_poissonMean hp hcoeff hupper hnorm u
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u * poissonMean p)).le
  calc
    p.eval (Real.exp u) * Real.exp (-u * poissonMean p) ≤
        Real.exp (poissonMean p * (Real.exp u - 1)) *
          Real.exp (-u * poissonMean p) := hmul
    _ = Real.exp (poissonMean p * (Real.exp u - 1 - u)) := by
      rw [← Real.exp_add]
      congr 1
      ring

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

lemma leadingCoeff_prod_one_sub_roots_eq_one {p : ℝ[X]}
    (hupper : NoUpperHalfPlaneRoots p) (hnorm : p.eval 1 = 1) :
    p.leadingCoeff * (p.roots.map (fun r => 1 - r)).prod = 1 := by
  have h := (splits_of_noUpperHalfPlaneRoots hupper).eval_eq_prod_roots 1
  rw [hnorm] at h
  exact h.symm

lemma prod_one_sub_roots_erase_eq {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) (hupper : NoUpperHalfPlaneRoots p)
    {r : ℝ} (hr : r ∈ p.roots) :
    ((p.roots.erase r).map (fun a => 1 - a)).prod =
      (p.roots.map (fun a => 1 - a)).prod * bernoulliParam r := by
  have hr0 := nonpos_of_mem_roots hp hcoeff hupper hr
  have hd : 1 - r ≠ 0 := by linarith
  have hprod := Multiset.prod_map_erase (f := fun a : ℝ => 1 - a) hr
  calc
    ((p.roots.erase r).map (fun a => 1 - a)).prod =
        (1 - r) * ((p.roots.erase r).map (fun a => 1 - a)).prod *
          (1 - r)⁻¹ := by field_simp
    _ = (p.roots.map (fun a => 1 - a)).prod * bernoulliParam r := by
      rw [hprod]
      rfl

/-- The Bernoulli mean parameter is the derivative of the probability
generating polynomial at one, hence is the actual total-count mean. -/
theorem derivative_eval_one_eq_poissonMean {p : ℝ[X]} (hp : p ≠ 0)
    (hcoeff : ∀ n, 0 ≤ p.coeff n) (hupper : NoUpperHalfPlaneRoots p)
    (hnorm : p.eval 1 = 1) :
    p.derivative.eval 1 = poissonMean p := by
  classical
  let P : ℝ := (p.roots.map (fun a => 1 - a)).prod
  have hnormfactor : p.leadingCoeff * P = 1 :=
    leadingCoeff_prod_one_sub_roots_eq_one hupper hnorm
  have hmap : p.roots.map (fun a => ((p.roots.erase a).map (fun r => 1 - r)).prod) =
      p.roots.map (fun a => P * bernoulliParam a) := by
    apply Multiset.map_congr rfl
    intro r hr
    exact prod_one_sub_roots_erase_eq hp hcoeff hupper hr
  have hderiv := (splits_of_noUpperHalfPlaneRoots hupper).eval_derivative 1
  rw [hmap, Multiset.sum_map_mul_left] at hderiv
  change p.derivative.eval 1 = (p.roots.map bernoulliParam).sum
  calc
    p.derivative.eval 1 = p.leadingCoeff * (P * (p.roots.map bernoulliParam).sum) := hderiv
    _ = (p.leadingCoeff * P) * (p.roots.map bernoulliParam).sum := by ring
    _ = (p.roots.map bernoulliParam).sum := by rw [hnormfactor, one_mul]

end LargestTypicalDegrees.Concentration
