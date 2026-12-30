import CovarianceLoss.GaussianInterval.DirichletPrediction
import CovarianceLoss.MeasureValuedUrn.FourthMoments
import CovarianceLoss.MeasureValuedUrn.Moments


















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open CovarianceLoss.FixedKernel (StableLimit normalKernel)
open scoped ENNReal NNReal Topology

section Stable

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



def ConvergesStably (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (κ : Kernel Ω ℝ) : Prop :=
  ∀ W : Ω → ℝ, Integrable W μ → ∀ φ : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n => ∫ ω, W ω * φ (Y n ω) ∂μ) atTop (𝓝 (∫ ω, W ω * ∫ z, φ z ∂κ ω ∂μ))

 
theorem convergesStably_of_stableLimit [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} {κ : Kernel Ω ℝ}
    [IsMarkovKernel κ] (h : StableLimit μ Y κ) (hY : ∀ n, AEMeasurable (Y n) μ) :
    ConvergesStably μ Y κ := by
  intro W hW φ
  have hφi (ω : Ω) : ‖∫ z, φ z ∂κ ω‖ ≤ ‖φ‖ := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ φ.norm_coe_le_norm)).trans ?_
    rw [probReal_univ, mul_one]
  have hφm : AEStronglyMeasurable (fun ω => ∫ z, φ z ∂κ ω) μ :=
    (φ.continuous.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
  have hφY (n : ℕ) : AEStronglyMeasurable (fun ω => φ (Y n ω)) μ :=
    φ.continuous.comp_aestronglyMeasurable (hY n).aestronglyMeasurable
  have key {S : Ω → ℝ} (hS : AEStronglyMeasurable S μ) (hSb : ∀ ω, ‖S ω‖ ≤ ‖φ‖) {G : Ω → ℝ}
      (hG : Integrable G μ) : ‖∫ ω, W ω * S ω ∂μ - ∫ ω, G ω * S ω ∂μ‖ ≤
        (∫ ω, ‖W ω - G ω‖ ∂μ) * ‖φ‖ := by
    rw [← integral_sub (hW.mul_bdd hS (ae_of_all _ hSb)) (hG.mul_bdd hS (ae_of_all _ hSb)),
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hW.sub hG).norm.mul_const _) (ae_of_all _ fun ω => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hSb ω) (norm_nonneg _)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖φ‖ ≤ ε / 4 := by
    refine ⟨ε / 4 / (‖φ‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]
  obtain ⟨g, hg, hgi⟩ := (memLp_one_iff_integrable.2 hW).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hδ).ne'
  have hgi' : Integrable g μ := memLp_one_iff_integrable.1 hgi
  have h1 : ∫ ω, ‖(W - g) ω‖ ∂μ ≤ δ := by
    rw [integral_norm_eq_lintegral_eNorm (hW.sub hgi').aestronglyMeasurable]
    rw [eLpNorm_one_eq_lintegral_eNorm (hW.sub hgi').aestronglyMeasurable] at hg
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hg.le
  obtain ⟨D, hD⟩ := g.exists_forall_norm_le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h g g.measurable D hD φ) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := key (hφY n) (fun ω => φ.norm_coe_le_norm _) hgi'
  have h3 := key hφm hφi hgi'
  have h4 := hN n hn
  have h5 : (∫ ω, ‖W ω - g ω‖ ∂μ) * ‖φ‖ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hδε
  rw [Real.dist_eq] at h4 ⊢
  rw [Real.norm_eq_abs] at h2 h3
  have h6 := abs_le.1 (h2.trans h5)
  have h7 := abs_le.1 (h3.trans h5)
  have h8 := abs_lt.1 h4
  exact abs_lt.2 ⟨by linarith [h6.1, h7.2, h8.1], by linarith [h6.2, h7.1, h8.2]⟩

end Stable

section Variances

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (R : Kernel E E) (A : Set E)

 
noncomputable def limitVariance (P : ProbabilityMeasure E) : ℝ :=
  (∫ x in A, (R x).real A ∂(P : Measure E) -
    (P : Measure E).real A * (P : Measure E).real (A ∩ (zeroSet R)ᶜ)) / ν.real (zeroSet R)ᶜ

 
noncomputable def averageVariance (P : ProbabilityMeasure E) : ℝ :=
  (P : Measure E).real A * (1 - (P : Measure E).real A) - limitVariance ν R A P

variable {A}

theorem measurable_real_probabilityMeasure (hA : MeasurableSet A) :
    Measurable fun P : ProbabilityMeasure E => (P : Measure E).real A :=
  ((Measure.measurable_coe hA).comp measurable_subtypeVal).ennreal_toReal

theorem measurable_limitVariance (hA : MeasurableSet A) : Measurable (limitVariance ν R A) := by
  have h1 : Measurable fun P : ProbabilityMeasure E =>
      ∫ x in A, (R x).real A ∂(P : Measure E) := by
    have h2 : StronglyMeasurable (A.indicator fun x => (R x).real A) :=
      ((measurable_kernel_real R hA).indicator hA).stronglyMeasurable
    simp only [← integral_indicator hA]
    exact (h2.integral_kernel (κ := Dirichlet.evaluation E)).measurable
  exact (h1.sub ((measurable_real_probabilityMeasure hA).mul (measurable_real_probabilityMeasure
    (hA.inter (measurableSet_zeroSet R).compl)))).div_const _

 
theorem measurable_binomialVariance (hA : MeasurableSet A) :
    Measurable fun P : ProbabilityMeasure E =>
      (P : Measure E).real A * (1 - (P : Measure E).real A) :=
  (measurable_real_probabilityMeasure hA).mul (measurable_const.sub
    (measurable_real_probabilityMeasure hA))

theorem measurable_averageVariance (hA : MeasurableSet A) :
    Measurable (averageVariance ν R A) :=
  (measurable_binomialVariance hA).sub (measurable_limitVariance ν R hA)

end Variances

section Limits

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {θ : ℝ}
  {ν : Measure E} [IsProbabilityMeasure ν] {R : Kernel E E} {A : Set E}
  {T : Ω → ProbabilityMeasure E}



theorem IsMeasureValuedUrn.ae_tendsto_integral (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, f y ∂(urnLaw θ ν R (firstObservations X n ω))) atTop
      (𝓝 (∫ y, f y ∂(T ω : Measure E))) := by
  have := nonempty_of_isProbabilityMeasure ν
  have hk (n : ℕ) : IsMarkovKernel (urnKernel θ ν R n) := isMarkovKernel_urnKernel hR hθ n
  have hQ (n : ℕ) := isVectorCondLaw_of_hasCondDistrib (h n) (measurable_firstObservations hX n)
    (hX n)
  have hc := hex.isAdaptedCid hX
  exact (tendsto_predictive_integral_of_polish (𝒢 := observedFiltration X hX) hc hQ
    (ae_tendsto_predictive_of_empirical hc hQ hT) hf hB).2.1

theorem IsMeasureValuedUrn.ae_tendsto_predictive (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, Tendsto (fun n => predictive θ ν R X A n ω) atTop
      (𝓝 ((T ω : Measure E).real A)) := by
  filter_upwards [h.ae_tendsto_integral hR hθ hX hex hT (measurable_const.indicator hA)
    (abs_indicator_one_le A)] with ω hω
  simp only [integral_indicator_const _ hA, smul_eq_mul, mul_one] at hω
  exact hω

 
theorem IsMeasureValuedUrn.ae_tendsto_stepVariance (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, Tendsto (fun n => stepVariance θ ν R X A n ω) atTop
      (𝓝 (activeMass ν R * limitVariance ν R A (T ω))) := by
  have hb (x : E) : |A.indicator (fun x => (R x).real A) x| ≤ 1 := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, abs_of_nonneg measureReal_nonneg]
      exact hc.real_le_one x A
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact zero_le_one
  filter_upwards [h.ae_tendsto_integral hc.isFiniteMeasure hθ hX hex hT
      ((measurable_kernel_real R hA).indicator hA) hb,
    h.ae_tendsto_predictive hc.isFiniteMeasure hθ hX hex hT hA,
    h.ae_tendsto_predictive hc.isFiniteMeasure hθ hX hex hT
      (hA.diff (measurableSet_zeroSet R))] with ω h1 h2 h3
  have h4 : activeMass ν R * limitVariance ν R A (T ω) =
      ∫ y, A.indicator (fun x => (R x).real A) y ∂(T ω : Measure E) -
        (T ω : Measure E).real A * (T ω : Measure E).real (A \ zeroSet R) := by
    rw [limitVariance, Set.sdiff_eq, integral_indicator hA, activeMass, mul_div_cancel₀]
    exact hp.ne'
  rw [h4]
  refine (h1.sub (h2.mul h3)).congr fun n => ?_
  rw [stepVariance, integral_indicator hA]

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
theorem integrable_clock_pow_four (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Integrable (fun ω => clock θ R X n ω ^ 4) μ := by
  refine Integrable.of_bound (((measurable_clock θ R hX n).mono
    ((observedFiltration X hX).le n) le_rfl).pow_const 4).aestronglyMeasurable
      (((n : ℝ) + 1) ^ 4) (ae_of_all _ fun ω => ?_)
  rw [norm_pow, Real.norm_of_nonneg (clock_pos hθ n ω).le]
  exact pow_le_pow_left₀ (clock_pos hθ n ω).le (clock_le hθ n ω) 4



theorem IsMeasureValuedUrn.fourthMomentSteps (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) : FourthMomentSteps μ (observedFiltration X hX)
      (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) (fun ω => averageVariance ν R A (T ω))
        fun ω => limitVariance ν R A (T ω) := by
  have hR := hc.isFiniteMeasure
  have h1 (n : ℕ) : predictedMean μ (observedFiltration X hX)
      (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n =ᵐ[μ] predictive θ ν R X A n :=
    h.condExp_indicator hR hθ hX n hA
  have h2 (n : ℕ) : scaledStep μ (observedFiltration X hX)
      (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n =ᵐ[μ] scaledDrop θ ν R X A n := by
    filter_upwards [h1 n, h1 (n + 1)] with ω h3 h4
    rw [scaledStep, h3, h4, scaledDrop]
  have hlim := h.ae_tendsto_clock hc hθ hX hex hp
  have hv := h.ae_tendsto_stepVariance hc hθ hX hex hp hT hA
  have hP := h.ae_tendsto_predictive hR hθ hX hex hT hA
  obtain ⟨C, hC0, hC⟩ := h.exists_fourth_moment_clock_le hc hθ hX hex hp
  refine ⟨fun n => ?_, ⟨1, fun n ω => abs_indicator_one_le A _⟩, fun n => ?_, ⟨C, fun n => ?_⟩, ?_,
    ?_⟩
  · have h3 : Measurable fun x : Fin (n + 1) → E =>
        A.indicator (fun _ => (1 : ℝ)) (x (Fin.last n)) :=
      (measurable_const.indicator hA).comp (measurable_pi_apply _)
    exact (h3.comp (comap_measurable (firstObservations X (n + 1)))).stronglyMeasurable
  · exact (condExp_congr_ae (h1 (n + 1))).trans
      ((h.condExp_predictive hR hθ hX hex hA n).trans (h1 n).symm)
  · have h3 : ∫ ω, scaledStep μ (observedFiltration X hX)
        (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω ^ 4 ∂μ =
          ∫ ω, scaledDrop θ ν R X A n ω ^ 4 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h2 n] with ω h3
      rw [h3]
    rw [h3]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      (integrable_clock_pow_four hθ hX n) (ae_of_all _ fun ω => ?_)).trans (hC n)
    have h4 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_scaledDrop_le (X := X) (ν := ν) hc hθ A n ω) 4
    rwa [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul] at h4
  · have h3 (n : ℕ) : μ[fun ω => scaledStep μ (observedFiltration X hX)
        (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω ^ 2 | observedFiltration X hX n]
          =ᵐ[μ] fun ω => clock θ R X n ω ^ 2 * (activeMass ν R * stepVariance θ ν R X A n ω) := by
      refine (condExp_congr_ae ?_).trans (h.ae_condExp_drop_sq hc hθ hX hex hA n)
      filter_upwards [h2 n] with ω h4
      rw [h4]
    filter_upwards [ae_all_iff.2 h3, hlim, hv] with ω h4 h5 h6
    have h7 := (h5.pow 2).mul (h6.const_mul (activeMass ν R))
    have h8 : (activeMass ν R)⁻¹ ^ 2 *
        (activeMass ν R * (activeMass ν R * limitVariance ν R A (T ω))) =
          limitVariance ν R A (T ω) := by
      field_simp
    rw [h8] at h7
    exact h7.congr fun n => (h4 n).symm
  · have h3 (n : ℕ) : μ[fun ω => (A.indicator (fun _ => (1 : ℝ)) (X n ω) -
        predictedMean μ (observedFiltration X hX)
          (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω +
            scaledStep μ (observedFiltration X hX)
              (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω) ^ 2 |
                observedFiltration X hX n] =ᵐ[μ] fun ω =>
        predictive θ ν R X A n ω * (1 - predictive θ ν R X A n ω) -
          2 * clock θ R X n ω * stepVariance θ ν R X A n ω +
            clock θ R X n ω ^ 2 * (activeMass ν R * stepVariance θ ν R X A n ω) := by
      refine (condExp_congr_ae ?_).trans (h.ae_condExp_error_sq hc hθ hX hex hA n)
      filter_upwards [h1 n, h2 n] with ω h4 h5
      rw [h4, h5]
    filter_upwards [ae_all_iff.2 h3, hlim, hv, hP] with ω h4 h5 h6 h7
    have h8 := ((h7.mul (h7.const_sub 1)).sub ((h5.const_mul 2).mul h6)).add
      ((h5.pow 2).mul (h6.const_mul (activeMass ν R)))
    have h9 : (T ω : Measure E).real A * (1 - (T ω : Measure E).real A) -
        2 * (activeMass ν R)⁻¹ * (activeMass ν R * limitVariance ν R A (T ω)) +
          (activeMass ν R)⁻¹ ^ 2 *
            (activeMass ν R * (activeMass ν R * limitVariance ν R A (T ω))) =
              averageVariance ν R A (T ω) := by
      rw [averageVariance]
      field_simp
      ring
    rw [h9] at h8
    exact h8.congr fun n => (h4 n).symm



theorem IsMeasureValuedUrn.convergesConditionally_predictive (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R) (hTm : Measurable T)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) :
    ConvergesConditionally μ (fun n => observedFiltration X hX n)
      (fun n ω => √(n : ℝ) * (predictive θ ν R X A n ω - (T ω : Measure E).real A))
        (randomNormal 0 fun ω => limitVariance ν R A (T ω)) := by
  have hR := hc.isFiniteMeasure
  have h1 (n : ℕ) := h.condExp_indicator hR hθ hX n hA
  have hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ (observedFiltration X hX)
      (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω) atTop
        (𝓝 ((T ω : Measure E).real A)) := by
    filter_upwards [ae_all_iff.2 h1, h.ae_tendsto_predictive hR hθ hX hex hT hA] with ω h2 h3
    exact h3.congr fun n => (h2 n).symm
  refine ((h.fourthMomentSteps hc hθ hX hex hp hT hA).convergesConditionally hZ
    ((measurable_limitVariance ν R hA).comp hTm)).congr_ae fun n => ?_
  filter_upwards [h1 n] with ω h2
  rw [limitError, predictedMean, h2]

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] in
 
theorem measurable_empirical (hX : ∀ n, Measurable (X n)) (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, A.indicator (fun _ => (1 : ℝ)) (X i ω) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hA).comp (hX i)).const_mul _



theorem IsMeasureValuedUrn.convergesStably_average (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R) (hTm : Measurable T)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) :
    ConvergesStably μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, A.indicator (fun _ => (1 : ℝ)) (X i ω) - predictive θ ν R X A n ω))
        (normalKernel ((measurable_averageVariance ν R hA).comp hTm)) := by
  have h1 := (h.fourthMomentSteps hc hθ hX hex hp hT hA).stableLimit_average
    ((measurable_averageVariance ν R hA).comp hTm)
  refine convergesStably_of_stableLimit (vectorStableLimit_congr h1 fun n => ?_) fun n => ?_
  · filter_upwards [h.condExp_indicator hc.isFiniteMeasure hθ hX n hA] with ω h2
    rw [averageError, predictedMean, h2]
  · exact (((measurable_empirical hX hA n).sub ((measurable_predictive θ ν R hX hA n).mono
      ((observedFiltration X hX).le n) le_rfl)).const_mul _).aemeasurable



theorem IsMeasureValuedUrn.convergesStably_total (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R) (hTm : Measurable T)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) :
    ConvergesStably μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, A.indicator (fun _ => (1 : ℝ)) (X i ω) - (T ω : Measure E).real A))
        (normalKernel ((measurable_binomialVariance hA).comp hTm)) := by
  have hR := hc.isFiniteMeasure
  have hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ (observedFiltration X hX)
      (fun n ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) n ω) atTop
        (𝓝 ((T ω : Measure E).real A)) := by
    filter_upwards [ae_all_iff.2 fun n => h.condExp_indicator hR hθ hX n hA,
      h.ae_tendsto_predictive hR hθ hX hex hT hA] with ω h2 h3
    exact h3.congr fun n => (h2 n).symm
  have h1 := (h.fourthMomentSteps hc hθ hX hex hp hT hA).stableLimit_total hZ
    ((measurable_averageVariance ν R hA).comp hTm) ((measurable_limitVariance ν R hA).comp hTm)
  have h2 : normalKernel (((measurable_averageVariance ν R hA).comp hTm).add
      ((measurable_limitVariance ν R hA).comp hTm)) =
        normalKernel ((measurable_binomialVariance hA).comp hTm) := by
    refine Kernel.ext fun ω => ?_
    rw [FixedKernel.normalKernel_apply, FixedKernel.normalKernel_apply]
    exact congrArg (fun v : ℝ => gaussianReal 0 v.toNNReal) (sub_add_cancel _ _)
  rw [h2] at h1
  exact convergesStably_of_stableLimit h1 fun n => (((measurable_empirical hX hA n).sub
    ((measurable_real_probabilityMeasure hA).comp hTm)).const_mul _).aemeasurable

end Limits

end CovarianceLoss.MeasureValuedUrn
