import CovarianceLoss.Intervention.RedrawCoverage









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀]
  [NullSingletonClass P] {f : E → ℝ} {B a : ℝ} {u : ℕ → ℝ} {φ : ℕ → ℕ}

 
theorem shift_eq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (β m : ℝ) :
    β * (√n * m) / (a + n) = β * (m / √n) * (n / (n + a)) := by
  have h1 : a + n ≠ 0 := by positivity
  have h2 : β * (m / √n) * n = β * m * (n / √n) := by ring
  rw [add_comm (n : ℝ) a, mul_div_assoc', eq_div_iff h1, div_mul_cancel₀ _ h1, h2, Real.div_sqrt]
  ring

section Error

variable (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
  (hmn : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0))
  (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)

include hmn hf hB

omit [Nonempty E] in
 
theorem tendsto_measure_shift {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω |
      η ≤ |√n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) -
          (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * (√n * ∑ i ∈ range n, u i) / (a + n)|})
      atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := Q₀) hB)
  refine tendsto_measure_abs_ge (fun n => ?_) (squeeze_zero
    (fun n => integral_nonneg fun _ => abs_nonneg _)
    (fun n => integral_abs_shift_le (Q₀ := Q₀) (P := P) ha h0 h1 hf hB n)
    (tendsto_shift_bound ha (fun n => sum_nonneg fun i _ => h0 i) hmn (by positivity)
      (Real.sqrt_nonneg _))) hη
  have hm : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) :=
    ((((redrawRule Q₀ ha.le h0 h1).measurable_integral_opinion hf n).comp
      (measurable_samplePrefix n)).sub ((measurable_empMean hf n).comp
        (measurable_samplePrefix n))).const_mul _
  have hi : Integrable (fun ω : ℕ → E =>
      √n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω))) (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (√n * (B + B)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_integral_le_of_abs_le hB) (abs_empMean_le hB0 hB n _))) (Real.sqrt_nonneg _)
  exact hi.sub (integrable_const _)

omit [Nonempty E] in


theorem tendsto_measure_centering (hφ : Tendsto φ atTop atTop) {b : ℝ}
    (hb : Tendsto (fun k => (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) *
      ((∑ i ∈ range (φ k), u i) / √(φ k))) atTop (𝓝 b)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P) {ω | η ≤ |√(φ k) *
      (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion (φ k) (samplePrefix (φ k) ω)) -
        empMean f (φ k) (samplePrefix (φ k) ω)) - b|}) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) *
      (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k)) atTop (𝓝 b) := by
    have h2 := hb.mul ((tendsto_natCast_div_add_atTop a).comp hφ)
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hφ.eventually_gt_atTop 0] with k hk
    exact (shift_eq ha hk _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_measure_shift (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB (half_pos hη)).comp hφ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hs)).2 _ (half_pos hη)]
    with k hk
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs] at hk
  have h2 := abs_sub_le (√(φ k) * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion (φ k)
    (samplePrefix (φ k) ω)) - empMean f (φ k) (samplePrefix (φ k) ω)))
      ((∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k)) b
  linarith

omit [Nonempty E] in


theorem tendsto_measure_escape (hφ : Tendsto φ atTop atTop)
    (hb : Tendsto (fun k => |∫ y, f y ∂Q₀ - ∫ y, f y ∂P| *
      ((∑ i ∈ range (φ k), u i) / √(φ k))) atTop atTop) (K : ℝ) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P) {ω | |√(φ k) *
      (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion (φ k) (samplePrefix (φ k) ω)) -
        ∫ y, f y ∂P)| ≤ K}) atTop (𝓝 0) := by
  set β := ∫ y, f y ∂Q₀ - ∫ y, f y ∂P with hβ
  have hs : Tendsto (fun k => |β * (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k)|)
      atTop atTop := by
    refine (hb.atTop_mul_pos one_pos ((tendsto_natCast_div_add_atTop a).comp hφ)).congr' ?_
    filter_upwards [hφ.eventually_gt_atTop 0] with k hk
    have h2 : 0 ≤ ∑ i ∈ range (φ k), u i := sum_nonneg fun i _ => h0 i
    rw [shift_eq ha hk, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg h2 (Real.sqrt_nonneg _)),
      abs_of_nonneg (by positivity : 0 ≤ (φ k : ℝ) / (φ k + a))]
    rfl
  have h2 : Tendsto (fun k => ENNReal.ofReal (√Var[f; P] /
      (|β * (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k)| - K - 1))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => |β * (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k)| - K - 1)
        atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ hs)
    simpa using ENNReal.tendsto_ofReal (h3.const_div_atTop √Var[f; P])
  have h4 := ((tendsto_measure_shift (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB one_pos).comp hφ).add
    h2
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs.eventually_gt_atTop (K + 1)] with k hk
  set S := β * (√(φ k) * ∑ i ∈ range (φ k), u i) / (a + φ k) with hS
  have ht : 0 < |S| - K - 1 := by linarith
  obtain ⟨hXi, hX⟩ := integral_abs_empMean_sub_le (P := P) hf hB (φ k)
  have h5 : (Measure.infinitePi fun _ : ℕ => P) {ω | |S| - K - 1 ≤
      |√(φ k) * (empMean f (φ k) (samplePrefix (φ k) ω) - ∫ y, f y ∂P)|} ≤
        ENNReal.ofReal (√Var[f; P] / (|S| - K - 1)) := by
    have h6 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (Measure.infinitePi fun _ : ℕ => P)
      fun ω => abs_nonneg (√(φ k) * (empMean f (φ k) (samplePrefix (φ k) ω) - ∫ y, f y ∂P)))
      hXi.abs (|S| - K - 1)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ ht, mul_comm]
    exact h6.trans hX
  refine le_trans ?_ (add_le_add le_rfl h5)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hcon
  obtain ⟨h7, h8⟩ := hcon
  set q := ∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion (φ k) (samplePrefix (φ k) ω))
  set e := empMean f (φ k) (samplePrefix (φ k) ω)
  have h9 : S = √(φ k) * (q - ∫ y, f y ∂P) - (√(φ k) * (q - e) - S) -
      √(φ k) * (e - ∫ y, f y ∂P) := by ring
  have h10 : |S| ≤ |√(φ k) * (q - ∫ y, f y ∂P)| + |√(φ k) * (q - e) - S| +
      |√(φ k) * (e - ∫ y, f y ∂P)| := by
    nth_rewrite 1 [h9]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

end Error

end CovarianceLoss.Intervention
