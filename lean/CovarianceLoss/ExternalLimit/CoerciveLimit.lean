import CovarianceLoss.GaussianInterval.MomentConvergence
import CovarianceLoss.ExternalLimit.MartingaleSum













namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace NNReal ENNReal

universe u



theorem norm_charFun_map_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {B : Set Ω}
    (hB : MeasurableSet B) (h : ∀ ω, ω ∉ B → X ω = Y ω) (t : ℝ) :
    ‖charFun (μ.map X) t - charFun (μ.map Y) t‖ ≤ 2 * μ.real B := by
  have hbound : ∀ x : ℝ, ‖Complex.exp (t * x * Complex.I)‖ = 1 := fun x => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hmX : Measurable fun ω => Complex.exp (t * X ω * Complex.I) := by fun_prop
  have hmY : Measurable fun ω => Complex.exp (t * Y ω * Complex.I) := by fun_prop
  have hiX : Integrable (fun ω => Complex.exp (t * X ω * Complex.I)) μ :=
    Integrable.of_bound hmX.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hbound _).le)
  have hiY : Integrable (fun ω => Complex.exp (t * Y ω * Complex.I)) μ :=
    Integrable.of_bound hmY.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hbound _).le)
  rw [charFun_apply_real, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
    integral_map hY.aemeasurable (by fun_prop), ← integral_sub hiX hiY]
  have hb : ∀ ω, ‖Complex.exp (t * X ω * Complex.I) - Complex.exp (t * Y ω * Complex.I)‖ ≤
      B.indicator (fun _ => (2 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      refine (norm_sub_le _ _).trans ?_
      rw [hbound, hbound]
      norm_num
    · rw [Set.indicator_of_notMem hω, h ω hω, sub_self, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator hB)
    (ae_of_all _ hb)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (R : GainRecursion P H) {G Sg V : H →L[ℝ] H} (u : H)

omit [IsProbabilityMeasure P] [CompleteSpace H] in
theorem stronglyMeasurable_cmp (G : H →L[ℝ] H) (N n : ℕ) : StronglyMeasurable (cmp R G N n) := by
  unfold cmp
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => stronglyMeasurable_comp_prefix_next
    fun x y => ((j : ℝ) + 1)⁻¹ • windowProd G (j + 1) n (R.gain j x (R.noise y))

omit [IsProbabilityMeasure P] [CompleteSpace H] in
theorem measurable_scaled_inner_path (n : ℕ) :
    Measurable fun ω => √(n : ℝ) * ⟪u, R.path n ω⟫ :=
  (((innerSL ℝ u).continuous.comp_stronglyMeasurable
    (R.stronglyMeasurable_path n)).measurable).const_mul _

 
theorem tendsto_law_inner_path_of_contraction {ρ : ℝ} {N : ℕ} (hρ : 1 / 2 < ρ)
    (hN : startTime ρ ≤ N)
    (hG : ∀ n, N ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hc : ∀ n, N ≤ n → ∀ x,
      ‖1 - ((n : ℝ) + 1)⁻¹ • R.gain n x‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G))
    (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫)
    (hV : G * V + V * star G - V = G * Sg * star G) (hu : 0 ≤ ⟪u, V u⟫) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => √(n : ℝ) * ⟪u, R.path n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (⟪u, V u⟫).toNNReal).toProbabilityMeasure) := by
  refine tendsto_map_of_lintegral_abs_sub (P := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (X := fun n ω => √(n : ℝ) * ⟪u, R.path n ω⟫)
    (Y := fun n ω => √(n : ℝ) * ⟪u, cmp R G N n ω⟫)
    (fun n => measurable_scaled_inner_path R u n)
    (fun n => (((innerSL ℝ u).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_cmp R G N n)).measurable).const_mul _)
    (tendsto_law_cmp R u hρ hN hG hlim hSg hV hu) ?_
  have h0 := (tendsto_sqrt_mul_integral_norm_path_sub_cmp R hρ hN hG hc hlim).const_mul ‖u‖
  rw [mul_zero] at h0
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  simp only [Function.comp_apply]
  rw [← integral_const_mul, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    (((integrable_norm_path_sub_cmp R G N n).const_mul _).const_mul _)
    (ae_of_all _ fun ω => by positivity)]
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √(n : ℝ) * |⟪u, R.path n ω - cmp R G N n ω⟫|
      ≤ √(n : ℝ) * (‖u‖ * ‖R.path n ω - cmp R G N n ω‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.sqrt_nonneg _)
    _ = ‖u‖ * (√(n : ℝ) * ‖R.path n ω - cmp R G N n ω‖) := by ring




theorem tendsto_law_inner_path {ρ' : ℝ} (hρ' : 1 / 2 < ρ')
    (hG : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, G x⟫)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G))
    (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫)
    (hV : G * V + V * star G - V = G * Sg * star G) (hu : 0 ≤ ⟪u, V u⟫) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => √(n : ℝ) * ⟪u, R.path n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (⟪u, V u⟫).toNNReal).toProbabilityMeasure) := by
  obtain ⟨ε, ρ, hε, hρ, hκ⟩ : ∃ ε ρ : ℝ, 0 < ε ∧ 1 / 2 < ρ ∧ 0 < ρ' - ε - ρ :=
    ⟨(ρ' - 1 / 2) / 3, 1 / 2 + (ρ' - 1 / 2) / 3, by linarith, by linarith, by linarith⟩
  have htr : ∀ N, contractTime (max R.gainBound ‖G‖) (ρ' - ε - ρ) ρ ≤ N →
      Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
        fun ω => √(n : ℝ) * ⟪u, (truncate R G ε N).path n ω⟫).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 (⟪u, V u⟫).toNNReal).toProbabilityMeasure) := fun N hN =>
    tendsto_law_inner_path_of_contraction (truncate R G ε N) u hρ
      ((startTime_le_contractTime _ _ _).trans hN)
      (fun n hn => norm_one_sub_limit_le R hG hε.le hρ hκ (hN.trans hn))
      (fun n hn x => norm_one_sub_truncGain_le hG hε.le hρ hκ hn (hN.trans hn) x)
      (hlim.mono fun ω hω => tendsto_truncate_gainAt R G ε N hω) hSg hV hu
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (tendsto_measureReal_badSet R G hε hlim) (δ / 4)
    (by positivity)
  obtain ⟨N, hN₁, hNN₂⟩ : ∃ N, contractTime (max R.gainBound ‖G‖) (ρ' - ε - ρ) ρ ≤ N ∧ N₂ ≤ N :=
    ⟨max _ N₂, le_max_left _ _, le_max_right _ _⟩
  have hB : (Measure.infinitePi fun _ : ℕ => P).real (badSet R G ε N) < δ / 4 := by
    have h := hN₂ N hNN₂
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (htr N hN₁) t) (δ / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 := norm_charFun_map_sub_le (μ := Measure.infinitePi fun _ : ℕ => P)
    (measurable_scaled_inner_path R u n) (measurable_scaled_inner_path (truncate R G ε N) u n)
    (measurableSet_badSet R G ε N)
    (fun ω hω => by rw [truncate_path_eq_of_notMem hω]) t
  simp only [Measure.coe_toProbabilityMeasure] at h1 ⊢
  refine (dist_triangle _ (charFun ((Measure.infinitePi fun _ : ℕ => P).map
    fun ω => √(n : ℝ) * ⟪u, (truncate R G ε N).path n ω⟫) t) _).trans_lt ?_
  rw [dist_eq_norm]
  linarith

end CovarianceLoss.ExternalLimit
