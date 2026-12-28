/-
Finite strong-Rayleigh generating-polynomial infrastructure.

The main proved example is the generating polynomial of an arbitrary finite
product of Bernoulli laws.  The hard stability theorem for determinantal
projection measures is not asserted here.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration

/-- A multivariate complex polynomial with no zero in the product of open upper
half-planes.  For the generating polynomial of a probability law this is the
strong-Rayleigh property. -/
def StrongRayleighPolynomial {ι : Type*} (p : MvPolynomial ι ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

lemma strongRayleighPolynomial_mul {ι : Type*} {p q : MvPolynomial ι ℂ}
    (hp : StrongRayleighPolynomial p) (hq : StrongRayleighPolynomial q) :
    StrongRayleighPolynomial (p * q) := by
  intro z hz
  rw [MvPolynomial.eval_mul]
  exact mul_ne_zero (hp z hz) (hq z hz)

lemma strongRayleighPolynomial_one {ι : Type*} :
    StrongRayleighPolynomial (1 : MvPolynomial ι ℂ) := by
  intro z hz
  simp

lemma strongRayleighPolynomial_prod {α ι : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℂ) (hf : ∀ a ∈ s, StrongRayleighPolynomial (f a)) :
    StrongRayleighPolynomial (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (strongRayleighPolynomial_one (ι := ι))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      apply strongRayleighPolynomial_mul
      · exact hf a (Finset.mem_insert_self _ _)
      · apply ih
        intro b hb
        exact hf b (Finset.mem_insert_of_mem hb)

/-- The generating factor `1-p+p*z_i` of a Bernoulli coordinate. -/
noncomputable def bernoulliPoly {ι : Type*} (i : ι) (p : ℝ) : MvPolynomial ι ℂ :=
  MvPolynomial.C (p : ℂ) * MvPolynomial.X i + MvPolynomial.C (1 - (p : ℂ))

lemma eval_bernoulliPoly {ι : Type*} (z : ι → ℂ) (i : ι) (p : ℝ) :
    MvPolynomial.eval z (bernoulliPoly i p) = 1 - (p : ℂ) + (p : ℂ) * z i := by
  simp [bernoulliPoly, add_comm]

/-- A Bernoulli factor with nonnegative parameter has no zero in the open upper
half-plane. -/
lemma strongRayleighPolynomial_bernoulliPoly {ι : Type*} (i : ι) {p : ℝ}
    (hp : 0 ≤ p) : StrongRayleighPolynomial (bernoulliPoly i p) := by
  intro z hz
  rw [eval_bernoulliPoly]
  by_cases hp0 : p = 0
  · subst p
    simp
  · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    intro hzero
    have him : (1 - (p : ℂ) + (p : ℂ) * z i).im = p * (z i).im := by
      simp [Complex.mul_im]
    have hzeroim : p * (z i).im = 0 := by
      rw [← him, hzero]
      rfl
    rcases mul_eq_zero.mp hzeroim with hp' | hz'
    · exact hp0 hp'
    · exact (ne_of_gt (hz i)) hz'

/-- Every finite independent-Bernoulli generating polynomial is strong
Rayleigh. -/
theorem strongRayleighPolynomial_independentBernoulli {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    StrongRayleighPolynomial (∏ i ∈ s, bernoulliPoly i (p i)) := by
  apply strongRayleighPolynomial_prod
  intro i hi
  exact strongRayleighPolynomial_bernoulliPoly i (hp i hi)

/-- Probability weight of a configuration, identified with the subset of sites
at which the Bernoulli variables equal one. -/
noncomputable def bernoulliWeight {ι : Type*} [DecidableEq ι]
    (p : ι → ℝ) (s t : Finset ι) : ℝ :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)

/-- Monomial of a finite binary configuration. -/
noncomputable def configurationMonomial {ι : Type*} (t : Finset ι) :
    MvPolynomial ι ℂ := ∏ i ∈ t, MvPolynomial.X i

/-- Powerset expansion: the product of Bernoulli factors really is the
configuration generating polynomial, with the expected product probabilities
as coefficients. -/
theorem independentBernoulliPoly_eq_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) :
    (∏ i ∈ s, bernoulliPoly i (p i)) =
      ∑ t ∈ s.powerset, MvPolynomial.C (bernoulliWeight p s t : ℂ) *
        configurationMonomial t := by
  classical
  unfold bernoulliPoly
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib]
  unfold bernoulliWeight configurationMonomial
  push_cast
  simp only [← map_prod, map_mul]
  ring

end LargestTypicalDegrees.Concentration
