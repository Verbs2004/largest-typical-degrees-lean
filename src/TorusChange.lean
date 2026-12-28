import Mathlib

open scoped BigOperators Topology
open MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- The sum--difference transformation on a two-dimensional torus. -/
def circleSumDiff {T : ℝ} (z : AddCircle T × AddCircle T) : AddCircle T × AddCircle T :=
  (z.1 + z.2, z.1 - z.2)

/-- The determinant-two sum--difference map preserves additive Haar measure.
Although it is not injective, it is a composition of Haar-preserving shears,
a coordinate doubling, and a coordinate swap. -/
theorem measurePreserving_circleSumDiff {T : ℝ} [Fact (0 < T)]
    (μ : Measure (AddCircle T)) [μ.IsAddHaarMeasure] :
    MeasurePreserving circleSumDiff (μ.prod μ) (μ.prod μ) := by
  have h1 : MeasurePreserving (fun z : AddCircle T × AddCircle T =>
      (z.1 + z.2, z.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_add_prod μ μ
  have hdouble : MeasurePreserving (fun x : AddCircle T => (2 : ℤ) • x) μ μ :=
    Measure.measurePreserving_zsmul μ (by norm_num : (2 : ℤ) ≠ 0)
  have h2 : MeasurePreserving (fun z : AddCircle T × AddCircle T =>
      (z.1, (2 : ℤ) • z.2)) (μ.prod μ) (μ.prod μ) := by
    have h := (MeasurePreserving.id μ).prod hdouble
    have heq : Prod.map id (fun x : AddCircle T => (2 : ℤ) • x) =
        (fun z : AddCircle T × AddCircle T => (z.1, (2 : ℤ) • z.2)) := by
      funext z
      rcases z with ⟨a, b⟩
      rfl
    rw [heq] at h
    exact h
  have h3 : MeasurePreserving (fun z : AddCircle T × AddCircle T =>
      (z.1 - z.2, z.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_sub_prod μ μ
  have h4 : MeasurePreserving (fun z : AddCircle T × AddCircle T =>
      (z.1, z.1 + z.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_add μ μ
  have h5 : MeasurePreserving (fun z : AddCircle T × AddCircle T =>
      (z.2, z.1)) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hc := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have heq : (fun z : AddCircle T × AddCircle T => (z.2, z.1)) ∘
      (fun z : AddCircle T × AddCircle T => (z.1, z.1 + z.2)) ∘
      (fun z : AddCircle T × AddCircle T => (z.1 - z.2, z.2)) ∘
      (fun z : AddCircle T × AddCircle T => (z.1, (2 : ℤ) • z.2)) ∘
      (fun z : AddCircle T × AddCircle T => (z.1 + z.2, z.2)) =
      circleSumDiff := by
    funext z
    rcases z with ⟨a, b⟩
    apply Prod.ext <;> simp [Function.comp_def, circleSumDiff, two_zsmul]
  rw [heq] at hc
  exact hc

/-- Pushforward form of the torus change of variables. -/
theorem map_circleSumDiff {T : ℝ} [Fact (0 < T)]
    (μ : Measure (AddCircle T)) [μ.IsAddHaarMeasure] :
    Measure.map circleSumDiff (μ.prod μ) = μ.prod μ :=
  (measurePreserving_circleSumDiff μ).map_eq


/-- Rescaling between two circle periods preserves normalized Haar measure. -/
theorem measurePreserving_equivAddCircle_haar (p q : ℝ)
    [Fact (0 < p)] [Fact (0 < q)] :
    MeasurePreserving (AddCircle.equivAddCircle p q
      (Fact.out : 0 < p).ne' (Fact.out : 0 < q).ne')
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  let hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  let hq : q ≠ 0 := (Fact.out : 0 < q).ne'
  let e := AddCircle.equivAddCircle p q hp hq
  refine AddMonoidHom.measurePreserving (f := e.toAddMonoidHom) ?_ ?_ ?_
  · exact (AddCircle.homeomorphAddCircle p q hp hq).continuous
  · exact e.surjective
  · simp



section AbsoluteSineLaw

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem periodic_abs_sin : Function.Periodic (fun x => |Real.sin x|) Real.pi := by
  intro x
  dsimp
  rw [Real.sin_add_pi, abs_neg]

theorem periodic_abs_sin_half : Function.Periodic (fun x => |Real.sin (x / 2)|)
    (2 * Real.pi) := by
  intro x
  dsimp
  have heq : (x + 2 * Real.pi) / 2 = x / 2 + Real.pi := by ring
  rw [heq, Real.sin_add_pi, abs_neg]

/-- Absolute sine on the circle of period `π`. -/
noncomputable def circleAbsSin : AddCircle Real.pi → ℝ := periodic_abs_sin.lift

/-- Absolute sine of half angle on the circle of period `2π`. -/
noncomputable def circleAbsHalfSin : AddCircle (2 * Real.pi) → ℝ := periodic_abs_sin_half.lift

/-- Halving identifies the period-`2π` circle with the period-`π` circle. -/
noncomputable def circleHalve : AddCircle (2 * Real.pi) ≃+ AddCircle Real.pi :=
  AddCircle.equivAddCircle _ _ (by positivity) Real.pi_ne_zero

theorem continuous_circleAbsSin : Continuous circleAbsSin := by
  unfold circleAbsSin Function.Periodic.lift
  apply continuous_quot_lift
  exact Real.continuous_sin.abs

theorem continuous_circleAbsHalfSin : Continuous circleAbsHalfSin := by
  unfold circleAbsHalfSin Function.Periodic.lift
  apply continuous_quot_lift
  exact (Real.continuous_sin.comp (continuous_id.div_const 2)).abs

theorem continuous_circleHalve : Continuous circleHalve := by
  exact (AddCircle.homeomorphAddCircle (2 * Real.pi) Real.pi
    (by positivity) Real.pi_ne_zero).continuous

theorem circleHalve_apply_mk (x : ℝ) :
    circleHalve (x : AddCircle (2 * Real.pi)) = ((x / 2 : ℝ) : AddCircle Real.pi) := by
  simp only [circleHalve, AddCircle.equivAddCircle_apply_mk]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem circleAbsHalfSin_eq_circleAbsSin_halve (u : AddCircle (2 * Real.pi)) :
    circleAbsHalfSin u = circleAbsSin (circleHalve u) := by
  refine QuotientAddGroup.induction_on u (fun x => ?_)
  rw [circleHalve_apply_mk]
  simp [circleAbsHalfSin, circleAbsSin, Function.Periodic.lift_coe]

/-- Halving preserves normalized Haar probability measure. -/
theorem measurePreserving_circleHalve :
    MeasurePreserving circleHalve AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  measurePreserving_equivAddCircle_haar (2 * Real.pi) Real.pi

/-- The absolute half-sine law on the `2π`-circle is the absolute sine law on
the `π`-circle. -/
theorem map_circleAbsHalfSin :
    Measure.map circleAbsHalfSin (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      Measure.map circleAbsSin (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)) := by
  rw [← measurePreserving_circleHalve.map_eq,
    Measure.map_map continuous_circleAbsSin.measurable continuous_circleHalve.measurable]
  congr 1
  funext u
  exact circleAbsHalfSin_eq_circleAbsSin_halve u


/-- Cosine lifted to the period-`2π` circle. -/
noncomputable def circleCos : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift

@[simp] theorem circleCos_coe (x : ℝ) :
    circleCos (x : AddCircle (2 * Real.pi)) = Real.cos x :=
  Real.cos_periodic.lift_coe x

@[simp] theorem circleAbsHalfSin_coe (x : ℝ) :
    circleAbsHalfSin (x : AddCircle (2 * Real.pi)) = |Real.sin (x / 2)| :=
  periodic_abs_sin_half.lift_coe x

@[simp] theorem circleAbsSin_coe (x : ℝ) :
    circleAbsSin (x : AddCircle Real.pi) = |Real.sin x| :=
  periodic_abs_sin.lift_coe x

@[simp] theorem circleAbsHalfSin_mk_add (x y : ℝ) :
    circleAbsHalfSin ((x : AddCircle (2 * Real.pi)) + (y : AddCircle (2 * Real.pi))) =
      |Real.sin ((x + y) / 2)| := by
  rw [← QuotientAddGroup.mk_add, circleAbsHalfSin_coe]

@[simp] theorem circleAbsHalfSin_mk_sub (x y : ℝ) :
    circleAbsHalfSin ((x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi))) =
      |Real.sin ((x - y) / 2)| := by
  rw [← QuotientAddGroup.mk_sub, circleAbsHalfSin_coe]

theorem continuous_circleCos : Continuous circleCos := by
  unfold circleCos Function.Periodic.lift
  apply continuous_quot_lift
  exact Real.continuous_cos

/-- Four times the product of the absolute half-sines on the `2π`-torus. -/
noncomputable def circleHalfSinProduct (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  4 * circleAbsHalfSin z.1 * circleAbsHalfSin z.2

/-- Four times the product of absolute sines on two independent `π`-circles. -/
noncomputable def circleSinProduct (z : AddCircle Real.pi × AddCircle Real.pi) : ℝ :=
  4 * circleAbsSin z.1 * circleAbsSin z.2

/-- Absolute cosine difference on two independent `2π`-circles. -/
noncomputable def circleCosDiffAbs (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  |circleCos z.1 - circleCos z.2|

theorem continuous_circleHalfSinProduct : Continuous circleHalfSinProduct := by
  exact (continuous_const.mul (continuous_circleAbsHalfSin.comp continuous_fst)).mul
    (continuous_circleAbsHalfSin.comp continuous_snd)

theorem continuous_circleSinProduct : Continuous circleSinProduct := by
  exact (continuous_const.mul (continuous_circleAbsSin.comp continuous_fst)).mul
    (continuous_circleAbsSin.comp continuous_snd)

theorem continuous_circleCosDiffAbs : Continuous circleCosDiffAbs := by
  exact ((continuous_circleCos.comp continuous_fst).sub
    (continuous_circleCos.comp continuous_snd)).abs

/-- The trigonometric identity after the sum--difference transformation. -/
theorem circleHalfSinProduct_sumDiff (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    circleHalfSinProduct (circleSumDiff z) = 2 * circleCosDiffAbs z := by
  rcases z with ⟨a, b⟩
  refine QuotientAddGroup.induction_on a (fun x => ?_)
  refine QuotientAddGroup.induction_on b (fun y => ?_)
  simp [circleHalfSinProduct, circleCosDiffAbs, circleSumDiff, Real.cos_sub_cos, abs_mul]
  ring

/-- Coordinatewise halving on the product torus. -/
noncomputable def circleHalveProd :
    AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle Real.pi × AddCircle Real.pi :=
  fun z => (circleHalve z.1, circleHalve z.2)

theorem measurePreserving_circleHalveProd :
    MeasurePreserving circleHalveProd
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have h := measurePreserving_circleHalve.prod measurePreserving_circleHalve
  have heq : Prod.map circleHalve circleHalve = circleHalveProd := by
    funext z
    rcases z with ⟨a, b⟩
    rfl
  rw [heq] at h
  exact h

theorem circleHalfSinProduct_eq_circleSinProduct_halve (z) :
    circleHalfSinProduct z = circleSinProduct (circleHalveProd z) := by
  simp [circleHalfSinProduct, circleSinProduct, circleHalveProd,
    circleAbsHalfSin_eq_circleAbsSin_halve]

/-- The half-angle product law on the `2π`-torus is the product of two
independent absolute-sine laws on the `π`-torus. -/
theorem map_circleHalfSinProduct :
    Measure.map circleHalfSinProduct
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) =
      Measure.map circleSinProduct
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle Real.pi × AddCircle Real.pi)) := by
  rw [← measurePreserving_circleHalveProd.map_eq,
    Measure.map_map continuous_circleSinProduct.measurable
      measurePreserving_circleHalveProd.measurable]
  congr 1
  funext z
  exact circleHalfSinProduct_eq_circleSinProduct_halve z

theorem map_circleHalfSinProduct_scaled (t : ℝ) :
    Measure.map (fun z => t * circleHalfSinProduct z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) =
      Measure.map (fun z => t * circleSinProduct z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle Real.pi × AddCircle Real.pi)) := by
  have hm : Measurable (fun x : ℝ => t * x) := measurable_const.mul measurable_id
  have h := congrArg (fun m : Measure ℝ => Measure.map (fun x : ℝ => t * x) m)
    map_circleHalfSinProduct
  rw [Measure.map_map hm continuous_circleHalfSinProduct.measurable,
    Measure.map_map hm continuous_circleSinProduct.measurable] at h
  simpa [Function.comp_def] using h

/-- The absolute cosine-difference law, after scaling by `2*t`, is the
independent absolute-sine product law, after scaling by `t`. -/
theorem map_circleCosDiffAbs (t : ℝ) :
    Measure.map (fun z => 2 * t * circleCosDiffAbs z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) =
      Measure.map (fun z => t * circleSinProduct z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle Real.pi × AddCircle Real.pi)) := by
  have hm : Measurable (fun x : ℝ => t * x) := measurable_const.mul measurable_id
  calc
    _ = Measure.map (fun z => t * circleHalfSinProduct (circleSumDiff z))
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) := by
      congr 1
      funext z
      rw [circleHalfSinProduct_sumDiff]
      ring
    _ = Measure.map (fun z => t * circleHalfSinProduct z)
        (Measure.map circleSumDiff
          (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
            Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))) := by
      change Measure.map ((fun x : ℝ => t * x) ∘ (circleHalfSinProduct ∘ circleSumDiff)) _ =
        Measure.map ((fun x : ℝ => t * x) ∘ circleHalfSinProduct)
          (Measure.map circleSumDiff _)
      rw [Measure.map_map (hm.comp continuous_circleHalfSinProduct.measurable)
        (measurePreserving_circleSumDiff AddCircle.haarAddCircle).measurable]
      rfl
    _ = Measure.map (fun z => t * circleHalfSinProduct z)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
          Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) := by
      rw [map_circleSumDiff]
    _ = _ := map_circleHalfSinProduct_scaled t


end AbsoluteSineLaw


end LargestTypicalDegrees.RandomizedRounding
