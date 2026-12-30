import CovarianceLoss.GaussianInterval.SingleLevel
import CovarianceLoss.HorizonQuantile
import CovarianceLoss.ParametricLimit.EstimatedStart


















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open CovarianceLoss.GeneralGains
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

 
theorem tendsto_abs_scale_atTop {α b : ℕ → ℝ} {c : ℝ} (h : IsScale α b c) (hc : 0 < c) :
    Tendsto (fun n => |b n|) atTop atTop := by
  have hT := tendsto_tsum_laterSteps_sq α
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h.variance.eventually_const_lt (half_lt_self hc),
    hT.eventually_lt_const (by positivity : 0 < c / (2 * (K ^ 2 + 1)))] with n h1 h2
  change c / 2 < b n ^ 2 * ∑' k, laterSteps α n k ^ 2 at h1
  set T : ℝ := ∑' k, laterSteps α n k ^ 2 with hTdef
  have h3 : 0 ≤ T := tsum_nonneg fun k => sq_nonneg _
  rw [lt_div_iff₀ (by positivity)] at h2
  by_contra h4
  have h5 : b n ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 h4).le 2
  nlinarith [mul_le_mul_of_nonneg_right h5 h3]

 
theorem isWeaklyConsistent_of_clt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Θ : Set F} {ϑ : ∀ n, Ω n → F} {θs : F} {b : ℕ → ℝ} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω' → F}
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ) (hb : Tendsto (fun n => |b n|) atTop atTop)
    (h : TendstoInDistribution (fun n ω => b n • (ϑ n ω - θs)) atTop X μ P') :
    IsWeaklyConsistent μ Θ ϑ θs := by
  refine isWeaklyConsistent_of_dist hmem fun δ hδ => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have := FiniteDimensional.proper_real F
  have h1 := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_singleton (μ := P'.map X))
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h1
  obtain ⟨r, hr⟩ := (h1.eventually_lt_const hε).exists
  have h2 : IsClosed {x : F | r + 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have h2' : {x : F | r + 1 ≤ ‖x‖} ⊆ {x | r < ‖x‖} := fun x hx => (lt_add_one r).trans_le hx
  have h3 := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto h2).trans_lt
    ((measure_mono h2').trans_lt hr)
  filter_upwards [eventually_lt_of_limsup_lt h3, hb.eventually_ge_atTop ((r + 1) / δ)] with n h4 h5
  refine le_trans ?_ h4.le
  simp only [Measure.coe_toProbabilityMeasure]
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) h2.measurableSet]
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, dist_eq_norm] at hω
  rw [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs]
  rw [div_le_iff₀ hδ] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg _))

 
theorem tendstoInDistribution_inner_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → F} {b : ℕ → ℝ} {G : Measure F} [IsProbabilityMeasure G]
    (h : TendstoInDistribution (fun n ω => b n • X n ω) atTop id μ G) (t : F) {H : Measure ℝ}
    [IsProbabilityMeasure H] (hH : G.map (fun x => ⟪t, x⟫) = H) :
    TendstoInDistribution (fun n ω => b n * ⟪t, X n ω⟫) atTop id μ H := by
  have h1 := h.continuous_comp (innerSL ℝ t).continuous
  have h2 : G.map (innerSL ℝ t ∘ id) = H := hH
  have h3 (n : ℕ) (ω : Ω n) : innerSL ℝ t (b n • X n ω) = b n * ⟪t, X n ω⟫ :=
    real_inner_smul_right _ _ _
  refine ⟨fun n => (h1.forall_aemeasurable n).congr (ae_of_all _ (h3 n)), aemeasurable_id, ?_⟩
  have h4 := h1.tendsto
  simp only [h2] at h4
  simp only [Measure.map_id]
  exact h4.congr fun n => Subtype.ext (Measure.map_congr (ae_of_all _ (h3 n)))

 
theorem tendsto_lawQuantile_nhds_gaussianReal {v : ℝ} (hv : 0 < v) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun Q : ProbabilityMeasure ℝ => lawQuantile (Q : Measure ℝ) p)
      (𝓝 (gaussianReal 0 v.toNNReal).toProbabilityMeasure) (𝓝 (√v * normalQuantile p)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  refine HarmonicRule.tendsto_normal_lawQuantile (Real.sqrt_pos.2 hv) ?_ hp
  rwa [Real.sq_sqrt hv.le]

namespace GradientModel

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E] [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F}
  {B C c β : ℝ} {α b : ℕ → ℝ} {t θs : F} [StandardBorelSpace E] [Nonempty E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {ϑ : ∀ n, Ω n → F}

namespace IsRegular

 
theorem tendsto_measure_quantile (h : M.IsRegular Θ B C) (hs : M.Stays Θ α) (hα : ∀ n, 0 ≤ α n)
    (hb : IsScale α b c) (hc : ContinuousWithinAt (M.form t) Θ θs) (hv : 0 < c * M.form t θs)
    (hϑ : IsWeaklyConsistent μ Θ ϑ θs) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => μ n {ω | η ≤ |lawQuantile ((M.directionPosterior (laterSteps α n) t
      (ϑ n ω)).map fun x => b n * (x - ⟪t, ϑ n ω⟫)) p - √(c * M.form t θs) * normalQuantile p|})
        atTop (𝓝 0) := by
  have h1 := (tendsto_lawQuantile_nhds_gaussianReal hv hp).comp
    (h.tendsto_directionPosterior hs hα hb hc)
  have h2 := hϑ.tendsto_measure_notMem h1 (Metric.ball_mem_nhds _ hη)
  simpa only [Metric.mem_ball, Real.dist_eq, not_lt, Function.comp_apply,
    Measure.coe_toProbabilityMeasure] using h2

variable [∀ n, IsProbabilityMeasure (μ n)]




theorem tendsto_coverage (h : M.IsRegular Θ B C) (hs : M.Stays Θ α) (hα : ∀ n, 0 ≤ α n)
    (hb : IsScale α b c) (hb0 : ∀ᶠ n in atTop, 0 < b n)
    (hc : ContinuousWithinAt (M.form t) Θ θs) (hv : 0 < c * M.form t θs)
    (hϑ : IsWeaklyConsistent μ Θ ϑ θs) {H : Measure ℝ} [IsProbabilityMeasure H]
    [NullSingletonClass H]
    (hH : TendstoInDistribution (fun n ω => b n * ⟪t, θs - ϑ n ω⟫) atTop id μ H)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | ⟪t, θs⟫ ∈
      equalTailed (M.directionPosterior (laterSteps α n) t (ϑ n ω)) β}) atTop
        (𝓝 (H (Set.Icc (-(√(c * M.form t θs) * normalQuantile (1 - β / 2)))
          (√(c * M.form t θs) * normalQuantile (1 - β / 2))))) := by
  have h1 : β / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have h2 : 1 - β / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  refine tendsto_coverage_of_quantiles
    (ν := fun n ω => M.directionPosterior (laterSteps α n) t (ϑ n ω))
    (c := fun n ω => ⟪t, ϑ n ω⟫) (θ := fun _ _ => ⟪t, θs⟫) hb0 hβ (fun η hη => ?_)
    (fun η hη => h.tendsto_measure_quantile hs hα hb hc hv hϑ h2 hη) fun s u => ?_
  · rw [normalQuantile_one_sub h1.1 h1.2, mul_neg, neg_neg]
    exact h.tendsto_measure_quantile hs hα hb hc hv hϑ h1 hη
  · have h3 : (H.map id) (frontier (Set.Icc s u)) = 0 := by
      rw [Measure.map_id]
      refine ((Set.toFinite {s, u}).subset fun y hy => ?_).measure_zero _
      rcases lt_or_ge u s with hus | hsu
      · rw [Set.Icc_eq_empty (not_le.2 hus), frontier_empty] at hy
        exact hy.elim
      · rwa [frontier_Icc hsu] at hy
    have h4 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hH.tendsto h3
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h4
    refine h4.congr fun n => ?_
    rw [Measure.map_apply_of_aemeasurable (hH.forall_aemeasurable n) measurableSet_Icc]
    simp only [inner_sub_right]
    rfl





theorem tendsto_coverage_gaussian (h : M.IsRegular Θ B C) (hs : M.Stays Θ α) (hα : ∀ n, 0 ≤ α n)
    (hb : IsScale α b c) (hb0 : ∀ᶠ n in atTop, 0 < b n)
    (hc : ContinuousWithinAt (M.form t) Θ θs) (hv : 0 < c * M.form t θs)
    (hϑ : IsWeaklyConsistent μ Θ ϑ θs) {v : ℝ} (hv0 : 0 < v)
    (hclt : TendstoInDistribution (fun n ω => b n * ⟪t, ϑ n ω - θs⟫) atTop id μ
      (gaussianReal 0 v.toNNReal)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | ⟪t, θs⟫ ∈
      equalTailed (M.directionPosterior (laterSteps α n) t (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal
          (2 * stdCDF (√(c * M.form t θs / v) * normalQuantile (1 - β / 2)) - 1))) := by
  have hv1 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv0).ne'
  have hna : NullSingletonClass (gaussianReal 0 v.toNNReal) := nullSingletonClass_gaussianReal hv1
  have hz := (gaussianReal_Icc_normalQuantile hβ).2
  have h1 : TendstoInDistribution (fun n ω => b n * ⟪t, θs - ϑ n ω⟫) atTop id μ
      (gaussianReal 0 v.toNNReal) := by
    have h2 := hclt.continuous_comp continuous_neg
    have h3 : (gaussianReal 0 v.toNNReal).map (Neg.neg ∘ id) = gaussianReal 0 v.toNNReal := by
      rw [Function.comp_id, gaussianReal_map_neg, neg_zero]
    have h4 (n : ℕ) (ω : Ω n) : -(b n * ⟪t, ϑ n ω - θs⟫) = b n * ⟪t, θs - ϑ n ω⟫ := by
      rw [← neg_sub (ϑ n ω) θs, inner_neg_right, mul_neg]
    refine ⟨fun n => (h2.forall_aemeasurable n).congr (ae_of_all _ (h4 n)), aemeasurable_id, ?_⟩
    have h5 := h2.tendsto
    simp only [h3] at h5
    simp only [Measure.map_id]
    exact h5.congr fun n => Subtype.ext (Measure.map_congr (ae_of_all _ (h4 n)))
  have h6 := h.tendsto_coverage hs hα hb hb0 hc hv hϑ h1 hβ
  have h7 := gaussianReal_real_Icc_centered 0 hv1
    (r := √(c * M.form t θs) * normalQuantile (1 - β / 2)) (by positivity)
  rw [zero_sub, zero_add, Real.coe_toNNReal _ hv0.le] at h7
  rwa [← ofReal_measureReal (measure_ne_top _ _), h7, mul_div_right_comm, ← Real.sqrt_div hv.le]
    at h6





theorem tendsto_coverage_nominal (h : M.IsRegular Θ B C) (hs : M.Stays Θ α) (hα : ∀ n, 0 ≤ α n)
    (hb : IsScale α b c) (hc0 : 0 < c) (hb0 : ∀ᶠ n in atTop, 0 < b n)
    (hc : ContinuousWithinAt (M.form t) Θ θs) (hv : 0 < M.form t θs)
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ) {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ))
    (hclt : TendstoInDistribution (fun n ω => b n • (ϑ n ω - θs)) atTop id μ (G : Measure F))
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {ω | ⟪t, θs⟫ ∈
      equalTailed (M.directionPosterior (laterSteps α n) t (ϑ n ω)) β}) atTop
        (𝓝 (ENNReal.ofReal (1 - β))) := by
  have hcv : 0 < c * M.form t θs := mul_pos hc0 hv
  have hϑ : IsWeaklyConsistent μ Θ ϑ θs :=
    isWeaklyConsistent_of_clt hmem (tendsto_abs_scale_atTop hb hc0) hclt
  have h1 : (G : Measure F).map (fun x => ⟪t, x⟫) = gaussianReal 0 (c * M.form t θs).toNNReal := by
    refine Measure.ext_of_charFun (funext fun u => ?_)
    have ht : Measurable fun x : F => ⟪t, x⟫ := (innerSL ℝ t).continuous.measurable
    have h2 : charFun ((G : Measure F).map fun x : F => ⟪t, x⟫) u =
        charFun (G : Measure F) (u • t) := by
      rw [charFun_apply_real, charFun_apply, integral_map ht.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [real_inner_smul_right, real_inner_comm]
      push_cast
      ring_nf
    have h3 : M.form (u • t) θs = u ^ 2 * M.form t θs := by
      rw [form, form, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [real_inner_smul_left]
      ring
    rw [h2, hG, h3, charFun_gaussianReal, Real.coe_toNNReal _ hcv.le]
    push_cast
    congr 1
    ring
  have h4 := h.tendsto_coverage_gaussian hs hα hb hb0 hc hcv hϑ hcv
    (tendstoInDistribution_inner_smul hclt t h1) hβ
  rwa [div_self hcv.ne', Real.sqrt_one, one_mul,
    stdCDF_normalQuantile (by linarith [hβ.2]) (by linarith [hβ.1]),
    show 2 * (1 - β / 2) - 1 = 1 - β by ring] at h4

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
