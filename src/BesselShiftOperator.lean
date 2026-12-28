/-
Bilateral shift operators on square-summable bilateral complex sequences.
-/
import BesselAddition
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option maxHeartbeats 800000

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The bilateral shift by an integer on `ℓ²(ℤ,ℂ)`. -/
noncomputable def lpShift (k : ℤ) : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) := by
  let e : ℤ ≃ ℤ := Equiv.addRight (-k)
  have hmem (f : ℓ²(ℤ, ℂ)) : Memℓp (fun i => f (i - k)) 2 := by
    apply memℓp_gen
    have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have he := (e.summable_iff).2 hs
    simpa only [Function.comp_def, e, Equiv.coe_addRight, sub_eq_add_neg] using he
  have hmem' (f : ℓ²(ℤ, ℂ)) : Memℓp (fun i => f (i + k)) 2 := by
    apply memℓp_gen
    have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have he := ((Equiv.addRight k).summable_iff).2 hs
    simpa only [Function.comp_def, Equiv.coe_addRight] using he
  have hnorm (f : ℓ²(ℤ, ℂ)) :
      ‖(⟨fun i => f (i - k), hmem f⟩ : ℓ²(ℤ, ℂ))‖ = ‖f‖ := by
    have hs : ‖(⟨fun i => f (i - k), hmem f⟩ : ℓ²(ℤ, ℂ))‖ ^ 2 = ‖f‖ ^ 2 := by
      have h0 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (⟨fun i => f (i - k), hmem f⟩ : ℓ²(ℤ, ℂ))
      have h1 := lp.norm_rpow_eq_tsum (p := 2)
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h0 h1
      calc
        _ = ∑' i : ℤ, ‖f (i - k)‖ ^ (2 : ℕ) := h0
        _ = ∑' i : ℤ, ‖f i‖ ^ (2 : ℕ) := e.tsum_eq (fun i => ‖f i‖ ^ (2 : ℕ))
        _ = ‖f‖ ^ 2 := h1.symm
    nlinarith [norm_nonneg (⟨fun i => f (i - k), hmem f⟩ : ℓ²(ℤ, ℂ)), norm_nonneg f]
  exact LinearIsometryEquiv.mk
    { toFun := fun f => ⟨fun i => f (i - k), hmem f⟩
      invFun := fun f => ⟨fun i => f (i + k), hmem' f⟩
      left_inv := fun f => by apply lp.ext; funext i; simp
      right_inv := fun f => by apply lp.ext; funext i; simp
      map_add' := fun f g => by apply lp.ext; funext i; rfl
      map_smul' := fun c f => by apply lp.ext; funext i; rfl } hnorm

@[simp] theorem lpShift_apply (k : ℤ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    lpShift k f i = f (i - k) := by unfold lpShift; rfl

@[simp] theorem lpShift_symm_apply (k : ℤ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    (lpShift k).symm f i = f (i + k) := by unfold lpShift; rfl

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The bilateral shift as a continuous linear operator. -/
noncomputable def shiftCLM (k : ℤ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  (lpShift k).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem shiftCLM_apply (k : ℤ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    shiftCLM k f i = f (i - k) := rfl

lemma norm_shiftCLM_le (k : ℤ) : ‖shiftCLM k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖(lpShift k) f‖ ≤ 1 * ‖f‖
  rw [(lpShift k).norm_map, one_mul]

/-- Evaluation at a coordinate as a continuous linear functional. -/
noncomputable def lpEval (i : ℤ) : ℓ²(ℤ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : ℓ²(ℤ, ℂ) => f i
      map_add' := fun f g => by simpa using (besselShiftOperator x).map_add f g
      map_smul' := fun c f => by simpa using (besselShiftOperator x).map_smul c f }
    1 (fun f => by
      change ‖f i‖ ≤ 1 * ‖f‖
      simpa using lp.norm_apply_le_norm (p := 2) (by norm_num) f i)

@[simp] theorem lpEval_apply (i : ℤ) (f : ℓ²(ℤ, ℂ)) : lpEval i f = f i := rfl

/-- A Bessel-weighted bilateral shift operator. -/
noncomputable def besselShiftOperator (x : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  ∑' k : ℤ, (besselJZ k x : ℂ) • shiftCLM k

lemma summable_besselShiftOperator_terms (x : ℝ) :
    Summable (fun k : ℤ => (besselJZ k x : ℂ) • shiftCLM k) := by
  apply Summable.of_norm_bounded (summable_besselJZ x).norm
  intro k
  rw [norm_smul, Complex.norm_real]
  calc
    ‖besselJZ k x‖ * ‖shiftCLM k‖ ≤ ‖besselJZ k x‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_shiftCLM_le k) (norm_nonneg _)
    _ = ‖besselJZ k x‖ := by ring

lemma summable_norm_besselShiftOperator_terms (x : ℝ) :
    Summable (fun k : ℤ => ‖(besselJZ k x : ℂ) • shiftCLM k‖) := by
  apply Summable.of_nonneg_of_le (f := fun k : ℤ => ‖besselJZ k x‖)
  · intro k
    exact norm_nonneg _
  · intro k
    rw [norm_smul, Complex.norm_real]
    calc
      ‖besselJZ k x‖ * ‖shiftCLM k‖ ≤ ‖besselJZ k x‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_shiftCLM_le k) (norm_nonneg _)
      _ = ‖besselJZ k x‖ := by ring
  · exact (summable_besselJZ x).norm

lemma hasSum_besselShiftOperator_terms (x : ℝ) :
    HasSum (fun k : ℤ => (besselJZ k x : ℂ) • shiftCLM k) (besselShiftOperator x) :=
  (summable_besselShiftOperator_terms x).hasSum

@[simp] theorem besselShiftOperator_apply (x : ℝ) (f : ℓ²(ℤ, ℂ)) (i : ℤ) :
    besselShiftOperator x f i = ∑' k : ℤ, (besselJZ k x : ℂ) * f (i - k) := by
  have h1 := ContinuousLinearMap.hasSum (ContinuousLinearMap.apply ℂ (ℓ²(ℤ, ℂ)) f)
    (hasSum_besselShiftOperator_terms x)
  have h2 := ContinuousLinearMap.hasSum (lpEval i) h1
  have h3 := h2.congr_fun (fun k => by
    change (besselJZ k x : ℂ) * f (i - k) = _
    rfl)
  exact h3.tsum_eq.symm

@[simp] theorem shiftCLM_zero : shiftCLM 0 = 1 := by
  ext f i
  simp

@[simp] theorem shiftCLM_mul (k l : ℤ) : shiftCLM k * shiftCLM l = shiftCLM (k + l) := by
  ext f i
  simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- Parameterizing the fiber of `(a,b) ↦ a+b` over an integer. -/
def sumFiberEquiv (n : ℤ) : ℤ ≃ {p : ℤ × ℤ // p.1 + p.2 = n} where
  toFun a := ⟨(a, n - a), by simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      omega

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Continuous embedding of complex scalars into the `ℓ²` operator algebra. -/
noncomputable def scalarCLM : ℂ →L[ℂ] (ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) :=
  LinearMap.mkContinuous (Algebra.linearMap ℂ (ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))) 1
    (fun c => by
      change ‖c • (1 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))‖ ≤ 1 * ‖c‖
      rw [norm_smul]
      have h1 : ‖(1 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro f
        simp
      calc
        ‖c‖ * ‖(1 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))‖ ≤ ‖c‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = 1 * ‖c‖ := by ring)

@[simp] theorem scalarCLM_apply (c : ℂ) : scalarCLM c = c • 1 :=
  Algebra.algebraMap_eq_smul_one c

/-- Bessel--Gram sum on the `a+b=n` fiber. -/
theorem tsum_besselJZ_mul_neg_add_eq (x : ℝ) (n : ℤ) :
    (∑' a : ℤ, besselJZ a x * besselJZ (n - a) (-x)) =
      if n = 0 then 1 else 0 := by
  have hre := (Equiv.addRight n).tsum_eq (fun a : ℤ =>
    besselJZ a x * besselJZ (n - a) (-x))
  rw [← hre]
  calc
    (∑' c : ℤ, besselJZ (c + n) x * besselJZ (n - (c + n)) (-x)) =
        ∑' c : ℤ, besselJZ c x * besselJZ (c + n) x := by
      apply tsum_congr
      intro c
      rw [show n - (c + n) = -c by ring, besselJZ_neg_arg]
      simp
      ring
    _ = besselGram n x := by
      unfold besselGram
      apply tsum_congr
      intro c
      ring
    _ = if n = 0 then 1 else 0 := besselGram_eq_delta n x

/-- A Cauchy-product fiber of the Bessel shift operators. -/
theorem besselShiftOperator_product_fiber (x : ℝ) (n : ℤ) :
    (∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ((besselJZ p.1.1 x : ℂ) • shiftCLM p.1.1) *
        ((besselJZ p.1.2 (-x) : ℂ) • shiftCLM p.1.2)) =
      if n = 0 then 1 else 0 := by
  let c : ℤ → ℝ := fun a => besselJZ a x * besselJZ (n - a) (-x)
  have hc : Summable c := by
    have hs := (Equiv.addRight (-n)).summable_iff.2 (summable_besselJZ_mul_add_add n 0 x)
    apply hs.congr
    intro a
    dsimp [c]
    rw [show a + -n + n = a by ring, show a + -n + 0 = a - n by ring,
      show n - a = -(a - n) by ring, besselJZ_neg_arg]
    simp only [neg_neg]
  have hcC : Summable (fun a : ℤ => (c a : ℂ)) := Complex.ofRealCLM.summable hc
  have hscalar : HasSum (fun a : ℤ => scalarCLM (c a)) (scalarCLM (∑' a : ℤ, c a)) := by
    rw [← Complex.ofReal_tsum]
    have hof := Complex.ofRealCLM.hasSum hc.hasSum
    exact ContinuousLinearMap.hasSum scalarCLM hof
  have hmul := hscalar.mul_right (shiftCLM n)
  calc
    _ = ∑' a : ℤ, scalarCLM (c a) * shiftCLM n := by
      rw [← (sumFiberEquiv n).tsum_eq (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
        ((besselJZ p.1.1 x : ℂ) • shiftCLM p.1.1) *
          ((besselJZ p.1.2 (-x) : ℂ) • shiftCLM p.1.2))]
      apply tsum_congr
      intro a
      change (besselJZ a x : ℂ) • shiftCLM a *
        ((besselJZ (n - a) (-x) : ℂ) • shiftCLM (n - a)) =
          scalarCLM (c a) * shiftCLM n
      rw [smul_mul_smul, shiftCLM_mul, show a + (n - a) = n by ring,
        Algebra.smul_def]
      push_cast
      have hc' : ((c a : ℝ) : ℂ) = (besselJZ a x : ℂ) *
        (besselJZ (n - a) (-x) : ℂ) := by
        dsimp [c]
        push_cast
        rfl
      rw [hc']
      simp [scalarCLM, Algebra.smul_def]
    _ = scalarCLM (∑' a : ℤ, c a) * shiftCLM n := hmul.tsum_eq
    _ = if n = 0 then 1 else 0 := by
      rw [← Complex.ofReal_tsum, show (∑' a : ℤ, c a) = if n = 0 then 1 else 0 by
        simpa only [c] using tsum_besselJZ_mul_neg_add_eq x n]
      by_cases hn : n = 0
      · subst n
        simp [shiftCLM_zero]
      · simp [hn]

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The negative Bessel argument gives the right inverse. -/
theorem besselShiftOperator_mul_neg (x : ℝ) :
    besselShiftOperator x * besselShiftOperator (-x) = 1 := by
  have hprod := summable_mul_of_summable_norm
    (summable_norm_besselShiftOperator_terms x)
    (summable_norm_besselShiftOperator_terms (-x))
  have hmul := (hasSum_besselShiftOperator_terms x).mul
    (hasSum_besselShiftOperator_terms (-x)) hprod
  have hfiber := hmul.tsum_fiberwise (fun p : ℤ × ℤ => p.1 + p.2)
  have hs : HasSum (fun n : ℤ => if n = 0 then 1 else 0)
      (besselShiftOperator x * besselShiftOperator (-x)) := by
    apply hfiber.congr_fun
    intro n
    exact (besselShiftOperator_product_fiber x n).symm
  have hone : HasSum (fun n : ℤ => if n = 0 then 1 else 0)
      (1 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) := by
    simpa only [eq_comm] using
      (hasSum_ite_eq 0 (1 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)))
  exact hs.unique hone

/-- The negative Bessel argument gives the left inverse. -/
theorem besselShiftOperator_neg_mul (x : ℝ) :
    besselShiftOperator (-x) * besselShiftOperator x = 1 := by
  simpa using besselShiftOperator_mul_neg (-x)

/-- The adjoint of a bilateral shift is the opposite shift. -/
theorem adjoint_shiftCLM (k : ℤ) :
    ContinuousLinearMap.adjoint (shiftCLM k) = shiftCLM (-k) := by
  have h := LinearIsometryEquiv.adjoint_eq_symm (lpShift k)
  change ContinuousLinearMap.adjoint (↑↑(lpShift k)) = shiftCLM (-k)
  rw [h]
  ext f i
  simp [shiftCLM]

/-- The adjoint of a Bessel shift operator uses the negative argument. -/
theorem adjoint_besselShiftOperator (x : ℝ) :
    ContinuousLinearMap.adjoint (besselShiftOperator x) = besselShiftOperator (-x) := by
  have hterm (k : ℤ) :
      ContinuousLinearMap.adjoint ((besselJZ k x : ℂ) • shiftCLM k) =
        (besselJZ (-k) (-x) : ℂ) • shiftCLM (-k) := by
    rw [map_smulₛₗ, Complex.conj_ofReal, adjoint_shiftCLM]
    rw [besselJZ_neg_arg]
    simp only [neg_neg]
  have hm := (hasSum_besselShiftOperator_terms x).map ContinuousLinearMap.adjoint
    ContinuousLinearMap.adjoint.continuous
  simp only [Function.comp_def] at hm
  simp_rw [hterm] at hm
  exact ((Equiv.neg ℤ).hasSum_iff.mp hm).unique (hasSum_besselShiftOperator_terms (-x))

/-- Bessel shift operators are isometries. -/
theorem isometry_besselShiftOperator (x : ℝ) : Isometry (besselShiftOperator x) := by
  apply (ContinuousLinearMap.isometry_iff_adjoint_comp_self (besselShiftOperator x)).2
  rw [adjoint_besselShiftOperator]
  exact besselShiftOperator_neg_mul x

/-- Bessel shift operators are isometry equivalences. -/
noncomputable def besselShiftIsometry (x : ℝ) : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) := by
  have hleft : besselShiftOperator (-x) * besselShiftOperator x = 1 :=
    besselShiftOperator_neg_mul x
  have hright : besselShiftOperator x * besselShiftOperator (-x) = 1 :=
    besselShiftOperator_mul_neg x
  let e : ℓ²(ℤ, ℂ) ≃ₗ[ℂ] ℓ²(ℤ, ℂ) :=
    { toFun := besselShiftOperator x
      invFun := besselShiftOperator (-x)
      left_inv := fun f => by
        change (besselShiftOperator (-x) * besselShiftOperator x) f = f
        rw [hleft]
        rfl
      right_inv := fun f => by
        change (besselShiftOperator x * besselShiftOperator (-x)) f = f
        rw [hright]
        rfl
      map_add' := fun f g => by simpa using (besselShiftOperator x).map_add f g
      map_smul' := fun c f => by simpa using (besselShiftOperator x).map_smul c f }
  exact LinearIsometryEquiv.mk e (fun f => by
    change ‖besselShiftOperator x f‖ = ‖f‖
    simpa [dist_zero_right] using (isometry_besselShiftOperator x).dist_eq f 0)

@[simp] theorem besselShiftIsometry_apply (x : ℝ) (f : ℓ²(ℤ, ℂ)) :
    besselShiftIsometry x f = besselShiftOperator x f := by
  unfold besselShiftIsometry
  rfl

@[simp] theorem besselShiftIsometry_symm_apply (x : ℝ) (f : ℓ²(ℤ, ℂ)) :
    (besselShiftIsometry x).symm f = besselShiftOperator (-x) f := by
  unfold besselShiftIsometry
  rfl

end LargestTypicalDegrees
