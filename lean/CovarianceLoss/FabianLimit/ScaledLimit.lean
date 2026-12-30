import CovarianceLoss.FabianLimit.Multiplier
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

















namespace CovarianceLoss.FabianLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem tendsto_zero_of_recursion {γ : ℕ → ℝ} (hγ : StepSizes γ) {B : H →L[ℝ] H} {b : ℝ}
    (hb : 0 < b) (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) {D : ℕ → H →L[ℝ] H}
    (hD : Tendsto D atTop (𝓝 B)) {x f : ℕ → H} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, x (n + 1) = x n - γ n • D n (x n) + γ n • f n) :
    Tendsto x atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖f n‖) atTop (𝓝 0) := by simpa using hf.norm
  have h2 : ∀ᶠ n in atTop, ‖D n - B‖ ≤ b / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hD).eventually_le_const (half_pos hb)
  refine tendsto_zero_iff_norm_tendsto_zero.2 ((NegligibleForcing.of_tendsto h1).tendsto_zero hγ
    (by linarith : 0 < b / 4) (fun n => norm_nonneg _) ?_)
  filter_upwards [h, h2, eventually_norm_one_sub_smul_le hb hB hγ] with n h3 h4 h5
  have e : x n - γ n • D n (x n) = (1 - γ n • D n) (x n) := by simp
  rw [h3, e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.le_of_opNorm_le _ (h5 _ h4) _
  · rw [norm_smul, Real.norm_of_nonneg (hγ.nonneg n)]

 
noncomputable def driven (γ : ℕ → ℝ) (D : ℕ → Ω → H →L[ℝ] H) (f : ℕ → Ω → H) : ℕ → Ω → H
  | 0, _ => 0
  | n + 1, ω => driven γ D f n ω - γ n • D n ω (driven γ D f n ω) + f n ω



structure ScaledRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (γ : ℕ → ℝ) (W V T : ℕ → Ω → H)
    (D F : ℕ → Ω → H →L[ℝ] H) (B Φ Q₀ : H →L[ℝ] H) (t : H) : Prop where
  steps : StepSizes γ
  coercive : ∃ b > 0, ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫
  innovations : Innovations μ 𝒢 γ V Q₀
  measurable_state : ∀ n, AEStronglyMeasurable (W n) μ
  measurable_drift : ∀ n, StronglyMeasurable[𝒢 n] (D n)
  measurable_multiplier : ∀ n, StronglyMeasurable[𝒢 n] (F n)
  tendsto_drift : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 B)
  tendsto_multiplier : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 Φ)
  remainder : (∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 t)) ∨
    (∀ n, Integrable (T n) μ) ∧ Tendsto (fun n => ∫ ω, ‖T n ω - t‖ ∂μ) atTop (𝓝 0)
  step : ∀ n, ∀ᵐ ω ∂μ, W (n + 1) ω =
    W n ω - γ n • D n ω (W n ω) + √(γ n) • F n ω (V n ω) + γ n • T n ω

section Mean

variable {γ : ℕ → ℝ} {D : ℕ → Ω → H →L[ℝ] H} {f : ℕ → Ω → H}

theorem integrable_driven {g : ℝ} (hg : ∀ n ω, ‖D n ω‖ ≤ g)
    (hD : ∀ n, AEStronglyMeasurable (D n) μ) (hf : ∀ n, Integrable (f n) μ) (n : ℕ) :
    Integrable (driven γ D f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    have hc : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    have h1 : Integrable (fun ω => D n ω (driven γ D f n ω)) μ :=
      (ih.norm.const_mul g).mono' (hc.comp_aestronglyMeasurable ((hD n).prodMk ih.1))
        (.of_forall fun ω => ContinuousLinearMap.le_of_opNorm_le _ (hg n ω) _)
    exact (ih.sub (h1.smul (γ n))).add (hf n)

 
theorem tendsto_integral_norm_driven (hγ : StepSizes γ) {B : H →L[ℝ] H} {b : ℝ} (hb : 0 < b)
    (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) (hD : ∀ n, AEStronglyMeasurable (D n) μ)
    (hDB : ∀ n ω, ‖D n ω - B‖ ≤ b / 2) {T : ℕ → Ω → H} (hT : ∀ n, Integrable (T n) μ)
    (h0 : Tendsto (fun n => ∫ ω, ‖T n ω‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖driven γ D (fun n ω => γ n • T n ω) n ω‖ ∂μ) atTop (𝓝 0) := by
  have hg (n : ℕ) (ω : Ω) : ‖D n ω‖ ≤ ‖B‖ + b / 2 := by
    calc ‖D n ω‖ = ‖B + (D n ω - B)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B‖ + b / 2 := (norm_add_le _ _).trans (by linarith [hDB n ω])
  have hi := integrable_driven (γ := γ) hg hD (f := fun n ω => γ n • T n ω)
    fun n => (hT n).smul (γ n)
  refine (NegligibleForcing.of_tendsto h0).tendsto_zero hγ (by linarith : 0 < b / 4)
    (fun n => integral_nonneg fun ω => norm_nonneg _) ?_
  filter_upwards [eventually_norm_one_sub_smul_le hb hB hγ] with n hn
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi n).norm.const_mul _) ((hT n).norm.const_mul _)]
  refine integral_mono (hi (n + 1)).norm
    (((hi n).norm.const_mul _).add ((hT n).norm.const_mul _)) fun ω => ?_
  set x : H := driven γ D (fun n ω => γ n • T n ω) n ω with hx
  have e : driven γ D (fun n ω => γ n • T n ω) (n + 1) ω = (1 - γ n • D n ω) x + γ n • T n ω := by
    rw [driven, ← hx]
    simp
  change ‖driven γ D (fun n ω => γ n • T n ω) (n + 1) ω‖ ≤ (1 - b / 4 * γ n) * ‖x‖ + γ n * ‖T n ω‖
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.le_of_opNorm_le _ (hn _ (hDB n ω)) _
  · rw [norm_smul, Real.norm_of_nonneg (hγ.nonneg n)]

omit [InnerProductSpace ℝ H] in
 
theorem tendstoInMeasure_of_integral_norm {X : ℕ → Ω → H} (hX : ∀ n, Integrable (X n) μ)
    (h : Tendsto (fun n => ∫ ω, ‖X n ω‖ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop fun _ => 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have h1 (n : ℕ) : eLpNorm (X n - fun _ => 0) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
    have e : (X n - fun _ => 0) = X n := by
      funext ω
      simp
    rw [e, eLpNorm_one_eq_lintegral_eNorm (hX n).1, ofReal_integral_norm_eq_lintegral_eNorm (hX n)]
  simp only [h1]
  simpa using ENNReal.tendsto_ofReal h

end Mean

 
noncomputable def clippedState (γ : ℕ → ℝ) (V : ℕ → Ω → H) (D F : ℕ → Ω → H →L[ℝ] H)
    (B Φ : H →L[ℝ] H) (b : ℝ) : ℕ → Ω → H :=
  driven γ (fun n ω => clip (b / 2) B (D n ω)) fun n ω => √(γ n) • clip 1 Φ (F n ω) (V n ω)

 
theorem sub_step {W Z R V T t w : H} {D F : H →L[ℝ] H} {γ δ : ℝ} :
    (W - γ • D W + δ • F V + γ • T) - (Z - γ • D Z + δ • F V) - (R - γ • D R + γ • (T - t)) - w =
      (W - Z - R - w) - γ • D (W - Z - R - w) + γ • (t - D w) := by
  simp only [map_sub, smul_sub]
  abel

namespace ScaledRecursion

variable {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {W V T : ℕ → Ω → H} {D F : ℕ → Ω → H →L[ℝ] H}
  {B Φ Q₀ M : H →L[ℝ] H} {t w : H}

 
theorem centredRecursion [IsProbabilityMeasure μ] [FiniteDimensional ℝ H]
    (h : ScaledRecursion μ 𝒢 γ W V T D F B Φ Q₀ t) {b : ℝ} (hb : 0 < b)
    (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) :
    CentredRecursion μ 𝒢 γ (clippedState γ V D F B Φ b) (fun n ω => clip 1 Φ (F n ω) (V n ω))
      (fun n ω => clip (b / 2) B (D n ω)) B (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) b := by
  have hF : Multiplier μ 𝒢 (fun n ω => clip 1 Φ (F n ω)) Φ :=
    { measurable := fun n => stronglyMeasurable_clip (h.measurable_multiplier n) 1 Φ
      close := fun n ω => norm_clip_sub_le zero_le_one _ _
      tendsto := h.tendsto_multiplier.mono fun ω hω => tendsto_clip one_pos hω }
  have hξ := h.innovations.multiply hF h.steps.nonneg
  obtain ⟨K, -, -, hK⟩ := hξ.exists_moment_bound
  exact
    { steps := h.steps
      pos := hb
      coercive := hB
      start := fun ω => rfl
      step := fun n ω => rfl
      measurable_drift := fun n => stronglyMeasurable_clip (h.measurable_drift n) _ _
      drift_close := fun n ω => norm_clip_sub_le (half_pos hb).le _ _
      tendsto_drift := h.tendsto_drift.mono fun ω hω => tendsto_clip (half_pos hb) hω
      measurable_noise := hξ.measurable
      memLp_noise := hξ.memLp
      centred := hξ.centred
      moment := ⟨K, hK⟩
      variance := hξ.exists_variance_bound
      lindeberg := hξ.lindeberg }



theorem exists_remainder [IsProbabilityMeasure μ] (h : ScaledRecursion μ 𝒢 γ W V T D F B Φ Q₀ t)
    {b : ℝ} (hb : 0 < b) (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) (hw : B w = t) :
    ∃ R : ℕ → Ω → H, (∀ n, AEStronglyMeasurable (R n) μ) ∧
      TendstoInMeasure μ R atTop (fun _ => 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω - clippedState γ V D F B Φ b n ω - R n ω) atTop (𝓝 w) := by
  have hD0 (ω : Ω) (hω : Tendsto (fun n => D n ω) atTop (𝓝 B)) :
      Tendsto (fun n => D n ω w) atTop (𝓝 t) := by
    rw [← hw]
    exact ((ContinuousLinearMap.apply ℝ H w).continuous.tendsto B).comp hω
  have key (R : ℕ → Ω → H) (f : ℕ → Ω → H) (ω : Ω)
      (hD : Tendsto (fun n => D n ω) atTop (𝓝 B)) (hf : Tendsto (fun n => f n ω) atTop (𝓝 0))
      (hx : ∀ᶠ n in atTop, W (n + 1) ω - clippedState γ V D F B Φ b (n + 1) ω - R (n + 1) ω - w =
        (W n ω - clippedState γ V D F B Φ b n ω - R n ω - w) -
          γ n • D n ω (W n ω - clippedState γ V D F B Φ b n ω - R n ω - w) + γ n • f n ω) :
      Tendsto (fun n => W n ω - clippedState γ V D F B Φ b n ω - R n ω) atTop (𝓝 w) := by
    have h1 := tendsto_zero_of_recursion h.steps hb hB hD
      (x := fun n => W n ω - clippedState γ V D F B Φ b n ω - R n ω - w) hf hx
    simpa using h1.add_const w
  have hZ (ω : Ω) (hDω : Tendsto (fun n => D n ω) atTop (𝓝 B))
      (hFω : Tendsto (fun n => F n ω) atTop (𝓝 Φ)) :
      ∀ᶠ n in atTop, clip (b / 2) B (D n ω) = D n ω ∧ clippedState γ V D F B Φ b (n + 1) ω =
        clippedState γ V D F B Φ b n ω - γ n • D n ω (clippedState γ V D F B Φ b n ω) +
          √(γ n) • F n ω (V n ω) := by
    filter_upwards [eventually_clip_eq (half_pos hb) hDω, eventually_clip_eq one_pos hFω]
      with n h1 h2
    refine ⟨h1, ?_⟩
    rw [clippedState, driven, ← clippedState, h1, h2]
  rcases h.remainder with hT | ⟨hTi, hT⟩
  · refine ⟨fun _ _ => 0, fun n => aestronglyMeasurable_const,
      tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
        (.of_forall fun ω => tendsto_const_nhds), ?_⟩
    filter_upwards [h.tendsto_drift, h.tendsto_multiplier, hT, ae_all_iff.2 h.step]
      with ω h1 h2 h3 h4
    refine key (fun _ _ => 0) (fun n ω => T n ω - D n ω w) ω h1
      (by simpa using h3.sub (hD0 ω h1)) ?_
    filter_upwards [hZ ω h1 h2] with n h5
    rw [h4 n, h5.2]
    simp only [map_sub, smul_sub, map_zero, smul_zero]
    abel
  · set D' : ℕ → Ω → H →L[ℝ] H := fun n ω => clip (b / 2) B (D n ω) with hD'
    have hDm (n : ℕ) : AEStronglyMeasurable (D' n) μ :=
      ((stronglyMeasurable_clip (h.measurable_drift n) _ B).mono (𝒢.le n)).aestronglyMeasurable
    have hDB (n : ℕ) (ω : Ω) : ‖D' n ω - B‖ ≤ b / 2 := norm_clip_sub_le (half_pos hb).le _ _
    have hg (n : ℕ) (ω : Ω) : ‖D' n ω‖ ≤ ‖B‖ + b / 2 := by
      calc ‖D' n ω‖ = ‖B + (D' n ω - B)‖ := by rw [add_sub_cancel]
        _ ≤ ‖B‖ + b / 2 := (norm_add_le _ _).trans (by linarith [hDB n ω])
    have hTi' (n : ℕ) : Integrable (fun ω => T n ω - t) μ := (hTi n).sub (integrable_const t)
    have hRi (n : ℕ) : Integrable (driven γ D' (fun n ω => γ n • (T n ω - t)) n) μ :=
      integrable_driven hg hDm (fun n => (hTi' n).smul (γ n)) n
    refine ⟨driven γ D' fun n ω => γ n • (T n ω - t), fun n => (hRi n).1,
      tendstoInMeasure_of_integral_norm hRi
        (tendsto_integral_norm_driven h.steps hb hB hDm hDB hTi' hT), ?_⟩
    filter_upwards [h.tendsto_drift, h.tendsto_multiplier, ae_all_iff.2 h.step] with ω h1 h2 h4
    refine key _ (fun n ω => t - D n ω w) ω h1 (by simpa using (hD0 ω h1).const_sub t) ?_
    filter_upwards [hZ ω h1 h2] with n h5
    have h6 : driven γ D' (fun n ω => γ n • (T n ω - t)) (n + 1) ω =
        driven γ D' (fun n ω => γ n • (T n ω - t)) n ω -
          γ n • D n ω (driven γ D' (fun n ω => γ n • (T n ω - t)) n ω) + γ n • (T n ω - t) := by
      rw [driven, hD']
      simp only [h5.1]
    rw [h4 n, h5.2, h6]
    exact sub_step




theorem tendstoInDistribution [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] [MeasurableSpace H]
    [BorelSpace H] (h : ScaledRecursion μ 𝒢 γ W V T D F B Φ Q₀ t) (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint B v)⟫ +
      ⟪ContinuousLinearMap.adjoint B v, M v⟫ =
        ⟪v, (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) v⟫) (hw : B w = t)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → H}
    (hY : AEMeasurable Y P')
    (hYc : ∀ u, charFun (P'.map Y) u = (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)) :
    TendstoInDistribution W atTop (fun ω' => Y ω' + w) (fun _ => μ) P' := by
  obtain ⟨b, hb, hB⟩ := h.coercive
  have hZ := h.centredRecursion hb hB
  set Z := clippedState γ V D F B Φ b
  have hZm (n : ℕ) : AEMeasurable (Z n) μ :=
    ((hZ.stronglyMeasurable n).mono (𝒢.le n)).measurable.aemeasurable
  have h1 : TendstoInDistribution Z atTop Y (fun _ => μ) P' := by
    refine TendstoInDistribution.of_tendsto_charFun hZm hY fun u => ?_
    rw [hYc]
    refine (hZ.tendsto_integral_cexp hM hlyap u).congr fun n => ?_
    rw [charFun_apply, integral_map (hZm n) (by fun_prop)]
    simp_rw [real_inner_comm u]
  obtain ⟨R, hRm, hR, hlim⟩ := h.exists_remainder hb hB hw
  have hdm (n : ℕ) : AEStronglyMeasurable (fun ω => W n ω - Z n ω - R n ω) μ :=
    ((h.measurable_state n).sub (hZm n).aestronglyMeasurable).sub (hRm n)
  have h2 := h1.add_of_tendstoInMeasure_const (tendstoInMeasure_of_tendsto_ae hdm hlim)
    fun n => (hdm n).aemeasurable
  have h3 := h2.add_of_tendstoInMeasure_const hR fun n => (hRm n).aemeasurable
  refine h3.congr (fun n => .of_forall fun ω => ?_) (.of_forall fun ω' => ?_)
  · simp only [Pi.add_apply]
    abel
  · simp

end ScaledRecursion

end CovarianceLoss.FabianLimit
