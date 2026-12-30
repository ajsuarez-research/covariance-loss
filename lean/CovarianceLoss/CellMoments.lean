import CovarianceLoss.BetaRefresh

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E] {A : Set E} {s : ℝ}

noncomputable def cell (A : Set E) (p : ProbabilityMeasure E) := (p : Measure E).real A

theorem measurable_cell (hA : MeasurableSet A) : Measurable (cell A) :=
  ((Measure.measurable_coe hA).comp measurable_subtypeVal).ennreal_toReal

theorem cell_atom (hA : MeasurableSet A) (x : E) :
    cell A (atom x) = A.indicator (1 : E → ℝ) x := by
  change ((Measure.dirac x) A).toReal = _
  rw [Measure.dirac_apply' _ hA]
  by_cases h : x ∈ A <;> simp [h]

theorem cell_refresh (A : Set E) (x : E) (p : ProbabilityMeasure E) {w : ℝ}
    (hw : 0 < w ∧ w < 1) :
    cell A (refresh ((w, x), p)) = w * cell A p + (1 - w) * cell A (atom x) := by
  have hr : (retained w).toReal = w := by
    rw [retained, min_eq_left (ENNReal.ofReal_lt_one.mpr hw.2).le, ENNReal.toReal_ofReal hw.1.le]
  have hr' : retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (retained_le _)
  have he : 1 - retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  change (((1 - retained w) • (atom x : Measure E) + retained w • (p : Measure E)) A).toReal = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top he (measure_ne_top _ _))
      (ENNReal.mul_ne_top hr' (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (retained_le w) ENNReal.one_ne_top, hr, ENNReal.toReal_one, add_comm]
  rfl

theorem cell_pow_bound (A : Set E) (p : ProbabilityMeasure E) (n : ℕ) :
    ‖cell A p ^ n‖ ≤ 1 := by
  unfold cell
  rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg _)]
  exact pow_le_one₀ measureReal_nonneg measureReal_le_one

theorem cell_mix (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hA : MeasurableSet A) (n : ℕ) :
    let μ := stickLaw s hs q
    let F := fun z : E × ProbabilityMeasure E ↦ mixMoment s (cell A z.2) (cell A (atom z.1)) n
    Integrable F (q.prod μ) ∧
      (∫ z, F z ∂q.prod μ) = ∫ p, cell A p ^ n ∂μ := by
  intro μ F
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let W := betaMeasure s 1
  let g := fun z : ℝ × E × ProbabilityMeasure E ↦ refresh ((z.1, z.2.1), z.2.2)
  have hg : Measurable g := measurable_refresh.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have he : (W.prod (q.prod μ)).map g = μ := by
    rw [← Measure.prodAssoc_prod, Measure.map_map hg MeasurableEquiv.prodAssoc.measurable]
    exact stickLaw_refresh hs q
  have hm : Measurable (fun p ↦ cell A p ^ n) := (measurable_cell hA).pow_const _
  have hi : Integrable (fun z ↦ cell A (g z) ^ n) (W.prod (q.prod μ)) :=
    Integrable.of_bound (hm.comp hg).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ cell_pow_bound _ _ _)
  have hF (z : E × ProbabilityMeasure E) :
      F z = ∫ w, cell A (g (w, z)) ^ n ∂W := by
    apply integral_congr_ae
    filter_upwards [beta_open_interval s 1] with w hw
    exact congrArg (· ^ n) (cell_refresh A z.1 z.2 hw).symm
  constructor
  · rw [funext hF]
    exact hi.integral_prod_right
  · simp_rw [hF]
    rw [← integral_prod_symm _ hi]
    exact (integral_map hg.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun m ↦ ∫ p, cell A p ^ n ∂m) he)

theorem cell_moment_step (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hA : MeasurableSet A) (n : ℕ) :
    let μ := stickLaw s hs q
    (s + n) * (∫ p, cell A p ^ (n + 1) ∂μ) =
      (s * q.real A + n) * (∫ p, cell A p ^ n ∂μ) := by
  intro μ
  let P := q.prod μ
  let X := fun z : E × ProbabilityMeasure E ↦ cell A z.2
  let Y := fun x : E ↦ cell A (atom x)
  let F := fun k (z : E × ProbabilityMeasure E) ↦ mixMoment s (X z) (Y z.1) k
  let G := fun z : E × ProbabilityMeasure E ↦ X z ^ n * (1 - Y z.1)
  let m := fun k : ℕ ↦ ∫ p, cell A p ^ k ∂μ
  have hy (x) : Y x = 0 ∨ Y x = 1 := by
    unfold Y
    rw [cell_atom hA]
    by_cases h : x ∈ A <;> simp [h]
  have hiX : Integrable (fun z ↦ X z ^ (n + 1)) P :=
    Integrable.of_bound (((measurable_cell hA).comp measurable_snd).pow_const _).aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ cell_pow_bound A z.2 _)
  have hX : (∫ z, X z ^ (n + 1) ∂P) = m (n + 1) := by
    simpa only [one_mul, integral_const, probReal_univ, one_smul, X, P, m] using
      integral_prod_mul (μ := q) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun p ↦ cell A p ^ (n + 1))
  have hiy : Measurable Y := (measurable_cell hA).comp measurable_atom
  have hiG : Integrable G P := by
    have hm : Measurable X := (measurable_cell hA).comp measurable_snd
    refine Integrable.of_bound (((hm.pow_const n).mul
      (measurable_const.sub (hiy.comp measurable_fst))).aestronglyMeasurable) 1 ?_
    filter_upwards with z
    unfold G
    rcases hy z.1 with h | h
    · simp only [h, sub_zero, mul_one]
      exact cell_pow_bound A z.2 n
    · simp [h]
  have hG : (∫ z, G z ∂P) = (1 - q.real A) * m n := by
    have hiY : Integrable Y q := Integrable.of_bound hiy.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rcases hy x with h | h <;> simp [h])
    have hY : (∫ x, Y x ∂q) = q.real A := by
      simp only [Y, cell_atom hA]
      exact integral_indicator_one hA
    unfold P G X
    simp_rw [mul_comm (cell A _ ^ n)]
    rw [integral_prod_mul (fun x ↦ 1 - Y x) (fun p ↦ cell A p ^ n),
      integral_sub (integrable_const _) hiY, hY, integral_const, probReal_univ, one_smul]
  have hiF (k) : Integrable (F k) P := (cell_mix hs q hA k).1
  have hF (k) : (∫ z, F k z ∂P) = m k := (cell_mix hs q hA k).2
  have he (z : E × ProbabilityMeasure E) : (s + (n + 1 : ℕ)) * F (n + 1) z =
      s * X z ^ (n + 1) + (n + 1 : ℕ) * (F n z - s / (s + n) * G z) :=
    binary_mix_step hs (X z) (hy z.1) n
  have hf : Integrable (fun z ↦ F n z - s / (s + n) * G z) P :=
    (hiF n).sub (hiG.const_mul (s / (s + n)))
  have h := congrArg (fun f ↦ ∫ z, f z ∂P) (funext he)
  dsimp only at h
  rw [integral_const_mul, hF, integral_add (hiX.const_mul s) (hf.const_mul _),
    integral_const_mul, integral_const_mul, hX, integral_sub (hiF n) (hiG.const_mul _),
    integral_const_mul, hF, hG, Nat.cast_add, Nat.cast_one] at h
  change (s + n) * m (n + 1) = (s * q.real A + n) * m n
  have hp : 0 < s + n := by positivity
  field_simp at h
  apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
  linear_combination h

theorem cell_mean (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hA : MeasurableSet A) :
    (∫ p, cell A p ∂stickLaw s hs q) = q.real A := by
  have he := cell_moment_step hs q hA 0
  simp only [Nat.cast_zero, Nat.zero_add, add_zero, pow_one, pow_zero, integral_const, probReal_univ,
    one_smul, mul_one] at he
  exact mul_left_cancel₀ hs.ne' he

theorem cell_variance_factor (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hA : MeasurableSet A) :
    (∫ p, cell A p ^ 2 ∂stickLaw s hs q) = q.real A * (s * q.real A + 1) / (s + 1) := by
  have he := cell_moment_step hs q hA 1
  simp only [Nat.cast_one, pow_one, cell_mean hs q hA] at he
  rw [eq_div_iff (by positivity), mul_comm, mul_comm (q.real A)]
  exact he

end CovarianceLoss.Dirichlet
