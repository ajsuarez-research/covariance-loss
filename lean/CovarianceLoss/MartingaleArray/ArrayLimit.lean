import CovarianceLoss.MartingaleArray.FiniteRows




















namespace CovarianceLoss.MartingaleArray

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped Topology NNReal ENNReal



theorem norm_integral_cexp_sub_le_of_close {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S S' : Ω → ℝ} (hS : AEStronglyMeasurable S μ)
    (hS' : AEStronglyMeasurable S' μ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    ‖∫ ω, Complex.exp (((t * S ω : ℝ) : ℂ) * Complex.I) ∂μ -
        ∫ ω, Complex.exp (((t * S' ω : ℝ) : ℂ) * Complex.I) ∂μ‖ ≤
      |t| * δ + 2 * μ.real {ω | δ ≤ ‖S ω - S' ω‖} := by
  have hc : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hi {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
      Integrable (fun ω => Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (hc.comp_aestronglyMeasurable hX) 1
      (.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have hB : NullMeasurableSet {ω | δ ≤ ‖S ω - S' ω‖} μ :=
    nullMeasurableSet_le aemeasurable_const (hS.sub hS').norm.aemeasurable
  have i1 : Integrable (fun ω => |t| * δ + {ω | δ ≤ ‖S ω - S' ω‖}.indicator (fun _ => (2 : ℝ)) ω)
      μ := (integrable_const _).add ((integrable_const (2 : ℝ)).indicator₀ hB)
  rw [← integral_sub (hi hS) (hi hS')]
  refine (norm_integral_le_of_norm_le i1 (.of_forall fun ω => ?_)).trans_eq ?_
  · by_cases h1 : ω ∈ {ω | δ ≤ ‖S ω - S' ω‖}
    · rw [Set.indicator_of_mem h1]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      have : 0 ≤ |t| * δ := by positivity
      linarith
    · rw [Set.indicator_of_notMem h1, add_zero]
      have h2 : ‖S ω - S' ω‖ ≤ δ := (not_le.1 h1).le
      have h3 : Complex.exp (((t * S ω : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((t * S' ω : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((t * S' ω : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (Complex.I * ((t * (S ω - S' ω) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [norm_mul, Real.norm_eq_abs t]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator₀ hB),
      integral_indicator₀ hB, setIntegral_const, integral_const, probReal_univ, one_smul,
      smul_eq_mul, mul_comm (μ.real _)]

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {Y : ∀ n, ℕ → Ω n → ℝ}
  {K : ℕ → ℕ} {w : ℝ≥0}



theorem tendstoInDistribution_gaussianReal {S : ∀ n, Ω n → ℝ}
    (hS : ∀ n, AEMeasurable (S n) (μ n))
    (h : ∀ t : ℝ, Tendsto (fun n => ∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂μ n)
      atTop (𝓝 (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) :
    TendstoInDistribution S atTop id μ (gaussianReal 0 w) where
  forall_aemeasurable := hS
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id]
    have hg : charFun (gaussianReal 0 w) t = (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hg]
    refine (h t).congr fun n => ?_
    rw [charFun_apply_real, integral_map (hS n) (by fun_prop)]
    simp only [Complex.ofReal_mul]

 
theorem tendstoInDistribution_rowSum (h : ∀ n, DifferenceRow (μ n) (ℱ n) (Y n))
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ n {ω | ε ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑ k ∈ range (K n), ∫ ω in {ω | ε ≤ |Y n k ω|}, Y n k ω ^ 2 ∂μ n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => rowSum (Y n) (K n)) atTop id μ (gaussianReal 0 w) :=
  tendstoInDistribution_gaussianReal (fun n =>
    (((h n).stronglyMeasurable_rowSum (K n)).mono ((ℱ n).le _)).aestronglyMeasurable.aemeasurable)
    (tendsto_integral_cexp_rowSum h hv hL)



theorem exists_cutoff {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Z : ℕ → Ω → ℝ} {S A : Ω → ℝ} (hX : ∀ K, AEStronglyMeasurable (X K) μ)
    (hZ : ∀ K, AEStronglyMeasurable (Z K) μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun K => X K ω) atTop (𝓝 (S ω)))
    (hA : ∀ᵐ ω ∂μ, Tendsto (fun K => Z K ω) atTop (𝓝 (A ω))) (n : ℕ) :
    ∃ K, μ {ω | ((n : ℝ) + 1)⁻¹ ≤ ‖X K ω - S ω‖} ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ∧
      μ {ω | ((n : ℝ) + 1)⁻¹ ≤ ‖Z K ω - A ω‖} ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have h1 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hX hS) _ hn
  have h2 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hZ hA) _ hn
  have h3 : (0 : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := ENNReal.ofReal_pos.2 hn
  exact ((h1.eventually_le_const h3).and (h2.eventually_le_const h3)).exists






theorem tendstoInDistribution_of_lindeberg {S A : ∀ n, Ω n → ℝ}
    (h : ∀ n, DifferenceRow (μ n) (ℱ n) (Y n))
    (hS : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun K => ∑ k ∈ range K, Y n k ω) atTop (𝓝 (S n ω)))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun K => ∑ k ∈ range K,
      ((μ n)[fun ω => Y n k ω ^ 2 | ℱ n k]) ω) atTop (𝓝 (A n ω)))
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |A n ω - w|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑' k, ∫⁻ ω in {ω | ε ≤ |Y n k ω|}, ENNReal.ofReal (Y n k ω ^ 2) ∂μ n) atTop (𝓝 0)) :
    TendstoInDistribution S atTop id μ (gaussianReal 0 w) := by
  have hXm (n K : ℕ) : AEStronglyMeasurable (rowSum (Y n) K) (μ n) :=
    (((h n).stronglyMeasurable_rowSum K).mono ((ℱ n).le _)).aestronglyMeasurable
  have hZm (n K : ℕ) : AEStronglyMeasurable (rowSum (predVar (μ n) (ℱ n) (Y n)) K) (μ n) :=
    (integrable_rowSum_predVar K).aestronglyMeasurable
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) (μ n) :=
    aestronglyMeasurable_of_tendsto_ae _ (hXm n) (hS n)
  choose K hK1 hK2 using fun n => exists_cutoff (hXm n) (hZm n) (hS n) (hA n) n
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h0' : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h0
  have hv' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ n {ω | ε ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|}) atTop (𝓝 0) := by
    intro ε hε
    have h1 := (hv (ε / 2) (half_pos hε)).add h0'
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h0.eventually_le_const (half_pos hε)] with n hn
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hK2 n)))
    by_contra h2
    rw [Set.mem_union, not_or] at h2
    have h3 : |A n ω - w| < ε / 2 := not_le.1 h2.1
    have h4 : ‖rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - A n ω‖ < ((n : ℝ) + 1)⁻¹ :=
      not_le.1 h2.2
    have h5 : ε ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w| := hω
    have h6 := abs_sub_le (rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω) (A n ω) w
    rw [Real.norm_eq_abs] at h4
    linarith
  have hL' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑ k ∈ range (K n), ∫ ω in {ω | ε ≤ |Y n k ω|}, Y n k ω ^ 2 ∂μ n) atTop (𝓝 0) := by
    intro ε hε
    have h1 : Tendsto (fun n => ENNReal.ofReal
        (∑ k ∈ range (K n), ∫ ω in {ω | ε ≤ |Y n k ω|}, Y n k ω ^ 2 ∂μ n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL ε hε)
        (fun _ => zero_le) fun n => ?_
      simp only
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _]
      refine (sum_le_sum fun k _ => le_of_eq ?_).trans (sum_le_tsum _)
      exact ofReal_integral_eq_lintegral_ofReal ((h n).memLp k).integrable_sq.integrableOn
        (.of_forall fun ω => sq_nonneg _)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun n => ENNReal.toReal_ofReal ?_
    exact sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  refine tendstoInDistribution_gaussianReal (fun n => (hSm n).aemeasurable) fun t => ?_
  have h1 := tendsto_integral_cexp_rowSum h hv' hL' t
  have h2 : Tendsto (fun n => ∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂μ n -
      ∫ ω, Complex.exp (((t * rowSum (Y n) (K n) ω : ℝ) : ℂ) * Complex.I) ∂μ n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => |t| * ((n : ℝ) + 1)⁻¹ + 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (h0.const_mul |t|).add (h0.const_mul 2)
    refine squeeze_zero_norm (fun n => ?_) h3
    have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [norm_sub_rev]
    refine (norm_integral_cexp_sub_le_of_close (hXm n (K n)) (hSm n) hn t).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    exact ENNReal.toReal_le_of_le_ofReal hn (hK1 n)
  have h4 := h2.add h1
  rw [zero_add] at h4
  exact h4.congr fun n => sub_add_cancel _ _

end CovarianceLoss.MartingaleArray
