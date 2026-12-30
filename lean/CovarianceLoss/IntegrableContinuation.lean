import CovarianceLoss.ObservedCost

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] {Φ : E → H}

theorem jointLaw_integrable (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Q := forecasts n (R.future n)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let X := fun k ω ↦ ∫ y, Φ y ∂Q (n + k) ω
    let Θ := R.terminalFeature Φ n x ∘ observations
    Integrable V μ ∧ (∀ k, X k =ᵐ[μ] μ[V | ℱ k]) ∧
      Martingale X ℱ μ ∧ UniformIntegrable X 1 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω))) ∧
      Tendsto (fun k ↦ eLpNorm (X k - Θ) 1 μ) atTop (𝓝 0) ∧
      Θ =ᵐ[μ] μ[V | ⨆ k, ℱ k] := by
  intro μ ℱ Q M V X Θ
  obtain ⟨_, _, h₀, hQ, _, _, hset⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  rw [R.future_zero] at h₀
  have hm : ∀ A, MeasurableSet A →
      (∫ ω, (M ω A).toReal ∂μ) = (R.opinion n x A).toReal := by
    intro A hA
    have h : (fun ω ↦ (R.opinion n x A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | ℱ 0] := by
      filter_upwards [h₀, hset 0 A hA] with ω he he'
      rw [Nat.add_zero, he] at he'
      exact he'
    rw [← integral_condExp (ℱ.le 0), ← integral_congr_ae h, integral_const,
      probReal_univ, one_smul]
  obtain ⟨hv, hx, hmart, hui, ht, hlim⟩ :=
    feature_path (μ := μ) (M := M) ℱ Q n (R.opinion n x) hm hQ hset hΦ hi
  have he : Θ =ᵐ[μ] μ[V | ⨆ k, ℱ k] := by
    filter_upwards [R.history_eq_withStart ha n x, ht] with ω hω h
    simp only [Q, forecasts_apply, hω] at h
    exact h.limUnder_eq
  refine ⟨hv, hx, hmart, hui, ?_, ?_, he⟩
  · filter_upwards [ht, he] with ω h he'
    rw [he']
    exact h
  · exact hlim.congr' (Eventually.of_forall fun k ↦
      eLpNorm_congr_ae ((EventuallyEq.rfl : X k =ᵐ[μ] X k).sub he.symm))

variable [MeasurableSpace H] [BorelSpace H]

include ha in
theorem tendsto_terminalFeature (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k ↦ ∫ z, Φ z ∂R.future n k (withStart x k y)) atTop
        (𝓝 (R.terminalFeature Φ n x y)) := by
  have hm (k : ℕ) : Measurable (fun y ↦ ∫ z, Φ z ∂R.future n k (withStart x k y)) :=
    (hΦ.integral_kernel (κ := R.future n k)).measurable.comp (measurable_withStart x k)
  have ht := (R.jointLaw_integrable ha n x hΦ hi).2.2.2.2.1
  rw [← R.jointLaw_observations ha n x, ae_map_iff measurable_observations.aemeasurable
    (measurableSet_tendsto_fun hm (R.stronglyMeasurable_terminalFeature hΦ n x).measurable)]
  filter_upwards [R.history_eq_withStart ha n x, ht] with ω hω h
  simpa only [forecasts_apply, hω, Function.comp_apply] using h

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in
theorem terminal_convex_order (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x))
    {ψ : H → ℝ} {K : ℝ≥0} (hc : ConvexOn ℝ Set.univ ψ) (hψ : LipschitzWith K ψ) :
    let c := ∫ z, Φ z ∂R.opinion n x
    let G := fun u : H ↦ ψ (Real.sqrt n • (u - c))
    (∫ y, G (R.terminalFeature Φ n x y) ∂continuation (R.future n) x) ≤
      ∫ p, G (∫ z, Φ z ∂(p : Measure E)) ∂stickLaw (a + n) (by positivity) (R.opinion n x) := by
  intro c G
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let V := fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω
  let Θ : JointPath.Path (Fin n → E) E (ProbabilityMeasure E) → H :=
    R.terminalFeature Φ n x ∘ observations
  obtain ⟨hv, _, _, _, _, _, he⟩ := R.jointLaw_integrable ha n x hΦ hi
  have hh : (∫ ω, G (Θ ω) ∂μ) ≤ ∫ ω, G (V ω) ∂μ :=
    scaled_convex_order (iSup_le ℱ.le) hv he c n hc hψ
  have hg : StronglyMeasurable G :=
    (hψ.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))).stronglyMeasurable
  have h₁ : μ.map (latent 0) = stickLaw (a + n) (by positivity) (R.opinion n x) := by
    refine (path_initial_latent (R.coupledStep ha n) (R.latentKernel ha n 0) x).trans ?_
    simp only [latentKernel, stickKernel_apply, Nat.cast_zero, add_zero, R.future_zero]
  have hm : Measurable (fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hg₁ : StronglyMeasurable (fun y ↦ G (R.terminalFeature Φ n x y)) :=
    hg.comp_measurable (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hg₂ : StronglyMeasurable (fun p : ProbabilityMeasure E ↦ G (∫ z, Φ z ∂(p : Measure E))) :=
    hg.comp_measurable hm
  rw [← R.jointLaw_observations ha n x, ← h₁,
    integral_map measurable_observations.aemeasurable hg₁.aestronglyMeasurable,
    integral_map (measurable_latent 0).aemeasurable hg₂.aestronglyMeasurable]
  exact hh

end CovarianceLoss.GaussianInterval.HarmonicRule
