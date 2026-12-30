import CovarianceLoss.Intervention.Hastings












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology lp InnerProductSpace

universe u

section Events

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)



theorem real_opinion_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) (A : Set E) :
    (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real A =
      (1 - (a + n + 1)⁻¹) * (R.opinion n x).real A +
        (a + n + 1)⁻¹ * (R.smoothing n (x, y)).real A := by
  have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  rw [R.update, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]
  rfl

 
theorem le_real_opinion_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) (A : Set E) :
    (1 - (a + n + 1)⁻¹) * (R.opinion n x).real A ≤
      (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real A := by
  rw [real_opinion_snoc R ha]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) measureReal_nonneg)

 
theorem div_mul_le_real_opinion (ha : 0 < a) (x₀ : Fin 0 → E) (A : Set E) :
    ∀ (n : ℕ) (x : Fin n → E), a / (a + n) * (R.opinion 0 x₀).real A ≤ (R.opinion n x).real A
  | 0, x => by
    rw [Subsingleton.elim x x₀, Nat.cast_zero, add_zero, div_self ha.ne', one_mul]
  | n + 1, x => by
    have h := div_mul_le_real_opinion ha x₀ A n (Fin.init x)
    have h1 := le_real_opinion_snoc R ha.le n (Fin.init x) (x (Fin.last n)) A
    rw [Fin.snoc_init_self] at h1
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h ?_).trans h1)
    · rw [Nat.cast_succ]
      field_simp
      ring
    · exact sub_nonneg.2 (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity)))



theorem real_opinion_pos (ha : 0 < a) {x₀ : Fin 0 → E} {A : Set E}
    (h : 0 < (R.opinion 0 x₀).real A) (n : ℕ) (x : Fin n → E) : 0 < (R.opinion n x).real A :=
  lt_of_lt_of_le (by positivity) (div_mul_le_real_opinion R ha x₀ A n x)

end Events

section Refresh

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (w : Weights E) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀]




theorem refresh_opinion_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) :
    ((Policy.mix w Policy.refresh).rule Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹ * (1 - w.toFun n x)) •
          ((Policy.mix w Policy.refresh).rule Q₀ ha).opinion n x +
        ENNReal.ofReal ((a + n + 1)⁻¹ * (1 - w.toFun n x)) • Measure.dirac y := by
  have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  have h2 := w.nonneg n x
  have h3 := w.le_one n x
  rw [((Policy.mix w Policy.refresh).rule Q₀ ha).update,
    (Policy.mixture w Policy.refresh Q₀ ha).smoothing_eq, Policy.mixture_refresh_kernel,
    Policy.mixture_weight, smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_mul h0, add_left_comm, add_comm (ENNReal.ofReal _ • Measure.dirac y),
    ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 h1) (by positivity)]
  congr 3
  ring

 
theorem refresh_opinion_snoc_of_eq_one (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E)
    (h : w.toFun n x = 1) :
    ((Policy.mix w Policy.refresh).rule Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ((Policy.mix w Policy.refresh).rule Q₀ ha).opinion n x := by
  rw [refresh_opinion_snoc w Q₀ ha, h, sub_self, mul_zero, sub_zero, ENNReal.ofReal_one, one_smul,
    ENNReal.ofReal_zero, zero_smul, add_zero]

end Refresh

section States

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] {a : ℝ}
  (R : HarmonicRule E a)




theorem integral_pointFeature_opinion_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) {c : ℝ≥0}
    (hc : ∀ z, ∑' v, (R.smoothing n).sectR x v {z} ≤ c) :
    ∫ z, pointFeature z ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)) =
      ∫ z, pointFeature z ∂(R.opinion n x) + (a + n + 1)⁻¹ •
        (transposeOp ((R.smoothing n).sectR x) hc (pointFeature y) -
          ∫ z, pointFeature z ∂(R.opinion n x)) := by
  have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  rw [R.update, integral_add_measure
    ((integrable_pointFeature _).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_pointFeature _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0,
    transposeOp_pointFeature, Kernel.sectR_apply]
  module

variable [Fintype E] (M : Kernel E E) [IsMarkovKernel M]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem sum_sq_eq_norm_sq (z : ℓ²(E, ℝ)) : ∑ y, z y ^ 2 = ‖z‖ ^ 2 :=
  (hasSum_fintype _).unique (hasSum_sq z)

 
theorem norm_transposeOp_le_frobenius {c : ℝ≥0} (hc : ∀ y, ∑' x, M x {y} ≤ c) :
    ‖transposeOp M hc‖ ≤ √(∑ x, ∑ y, (M x).real {y} ^ 2) := by
  rw [transposeOp, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    ← sum_sq_eq_norm_sq, ← sum_sq_eq_norm_sq z, sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [averageOp_apply, integral_fintype (integrable_coord z (M x))]
  simp only [smul_eq_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

omit [Countable E] in
 
theorem sum_sq_kernel_le_card : ∑ x, ∑ y, (M x).real {y} ^ 2 ≤ Fintype.card E := by
  have h (x : E) : ∑ y, (M x).real {y} ^ 2 ≤ 1 := by
    have h1 : ∑ y, (M x).real {y} = 1 := by
      rw [sum_measureReal_singleton, coe_univ, probReal_univ]
    rw [← h1]
    refine sum_le_sum fun y _ => ?_
    rw [sq]
    exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
  refine (sum_le_sum fun x _ => h x).trans ?_
  simp

 
theorem norm_transposeOp_le_sqrt_card {c : ℝ≥0} (hc : ∀ y, ∑' x, M x {y} ≤ c) :
    ‖transposeOp M hc‖ ≤ √(Fintype.card E : ℝ) :=
  (norm_transposeOp_le_frobenius M hc).trans (Real.sqrt_le_sqrt (sum_sq_kernel_le_card M))

end States

end CovarianceLoss.Intervention
