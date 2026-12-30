import CovarianceLoss.ReverseRoute.TerminalProjection






























namespace CovarianceLoss.ReverseRoute

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass
open Operator
open scoped Topology ENNReal

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} (n : ℕ)
  (R : HarmonicRule E a) (ha : 0 < a) (x : Fin n → E) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
  (hi : MemLp Φ 2 (R.opinion n x))

include hΦ hi

 
theorem tendsto_latentMean :
    Tendsto (fun k => ∫ ω, ‖latentMean n Φ k ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2
      ∂R.jointLaw ha n x) atTop (𝓝 0) :=
  mean_square_transfer (memLp_latentMean n R ha x hi) (memLp_forecastMean n R ha x hi)
    (memLp_terminal n R ha x hΦ hi) (tendsto_latentMean_sub n R ha x hΦ hi)
    (tendsto_forecastMean n R ha x hΦ hi)

omit [MeasurableSpace H] [BorelSpace H] in
 
theorem integral_latent_sub_terminal :
    ∫ ω, (latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) ∂R.jointLaw ha n x =
      0 := by
  rw [integral_sub ((memLp_latentMean n R ha x hi 0).integrable one_le_two)
    ((memLp_terminal n R ha x hΦ hi).integrable one_le_two), integral_latentMean n R ha x hi,
    integral_terminal n R ha x hΦ hi, sub_self]




theorem hasSum_covariance_latent :
    HasSum (fun k : ℕ => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)
      (covariance (R.jointLaw ha n x) fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) := by
  have h1 := hasSum_integral_tensor_reverse (X := latentMean n Φ)
    (Θ := fun ω => R.terminalFeature Φ n x (observations ω))
    (G := tailField (Fin n → E) E (ProbabilityMeasure E)) (tailField_le _ _ _)
    (antitone_tailField _ _ _) (memLp_latentMean n R ha x hi 0)
    (condExp_latentMean n R ha x hΦ hi) (memLp_terminal n R ha x hΦ hi)
    (fun k => ((R.stronglyMeasurable_terminalFeature hΦ n x).comp_measurable
      (measurable_observations_tailField (k + 1))).aestronglyMeasurable)
    (tendsto_latentMean n R ha x hΦ hi)
  rw [TraceClass.covariance, integral_latent_sub_terminal n R ha x hΦ hi, map_zero, sub_zero]
  exact h1.congr_fun fun k => (integral_tensor_latentMean_step n R ha x hΦ hi k).symm



theorem covariance_latent_sub_terminal :
    covariance (R.jointLaw ha n x) (fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
  have h1 := covariance_eq_add_of_condExp
    (iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le) (memLp_latentMean n R ha x hi 0)
    (terminalFeature_projection n R ha x hΦ hi)
  rw [covariance_latentMean_zero n R ha x hΦ hi] at h1
  rw [h1, ← covariance_terminal_joint n R ha x hΦ]
  exact (add_sub_cancel_left _ _).symm

include ha



theorem hasSum_expected_deficit :
    HasSum (fun k : ℕ => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)
      ((a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) := by
  rw [← covariance_latent_sub_terminal n R ha x hΦ hi]
  exact hasSum_covariance_latent n R ha x hΦ hi

 
theorem covariance_terminalFeature :
    covariance (continuation (R.future n) x) (R.terminalFeature Φ n x) =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        ∑' k : ℕ, ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
          ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x := by
  rw [(hasSum_expected_deficit n R ha x hΦ hi).tsum_eq, sub_sub_cancel]

 
theorem integral_eq_norm_covariance :
    ∫ ω, ‖latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2 ∂R.jointLaw ha n x =
      ‖covariance (R.jointLaw ha n x) fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ := by
  have h1 : MemLp (fun ω => latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) 2
      (R.jointLaw ha n x) := (memLp_latentMean n R ha x hi 0).sub (memLp_terminal n R ha x hΦ hi)
  rw [norm_covariance h1, featureVariance, integral_latent_sub_terminal n R ha x hΦ hi, norm_zero,
    zero_pow two_ne_zero, sub_zero]




theorem hasSum_cost :
    HasSum (fun k : ℕ => (∫ y, R.stepDeficit Φ n k (withStart x k y) ∂continuation (R.future n) x) /
        ((a + n + k + 1) * (a + n + k + 2)))
      (∫ ω, ‖latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2
        ∂R.jointLaw ha n x) := by
  have h1 := hasSum_covariance_latent n R ha x hΦ hi
  have h2 : ∀ k : ℕ, ((((a + n + k + 1) * (a + n + k + 2))⁻¹ •
      ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H).IsPositive := fun k => by
    have h3 : 0 ≤ ((a + n + k + 1) * (a + n + k + 2))⁻¹ := by positivity
    rw [map_smul]
    exact (integral_isPositive (integrable_pathDeficit R ha n x hΦ hi k)
      (ae_deficit_isPositive R ha n x hΦ hi k)).smul_of_nonneg h3
  rw [integral_eq_norm_covariance n R ha x hΦ hi, norm_eq_trace (hasSum_isPositive h1 h2)]
  refine (trace.hasSum h1).congr_fun fun k => ?_
  rw [map_smul, trace_integral_pathDeficit R ha n x hΦ hi, smul_eq_mul, div_eq_inv_mul]

 
theorem featureLoss_eq_integral :
    n * ∫ ω, ‖latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2
      ∂R.jointLaw ha n x = R.featureLoss Φ n x := by
  rw [← (hasSum_cost n R ha x hΦ hi).tsum_eq, HarmonicRule.featureLoss, pathLoss]

 
theorem norm_covariance_latent :
    n * ‖covariance (R.jointLaw ha n x) fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ =
      R.featureLoss Φ n x := by
  rw [← integral_eq_norm_covariance n R ha x hΦ hi, featureLoss_eq_integral n R ha x hΦ hi]

 
theorem coupling_cost :
    ∫ ω, ‖Real.sqrt n • (R.terminalFeature Φ n x (observations ω) - ∫ y, Φ y ∂R.opinion n x) -
        Real.sqrt n • (latentMean n Φ 0 ω - ∫ y, Φ y ∂R.opinion n x)‖ ^ 2 ∂R.jointLaw ha n x =
      R.featureLoss Φ n x := by
  rw [rescale_cost, featureLoss_eq_integral n R ha x hΦ hi]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem second_moment_latent :
    ∫ ω, ‖Real.sqrt n • (latentMean n Φ 0 ω - ∫ y, Φ y ∂R.opinion n x)‖ ^ 2 ∂R.jointLaw ha n x =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ :=
  scaled_beta_variance ha n (R.jointLaw_initial_beta ha n x) hΦ hi

 
theorem second_moment_terminal_joint :
    ∫ ω, ‖Real.sqrt n • (R.terminalFeature Φ n x (observations ω) -
        ∫ y, Φ y ∂R.opinion n x)‖ ^ 2 ∂R.jointLaw ha n x =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x := by
  rw [← coupling_cost n R ha x hΦ hi, scaled_cost
    (iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le) (memLp_latentMean n R ha x hi 0)
    (terminalFeature_projection n R ha x hΦ hi), second_moment_latent n R ha x hΦ hi,
    sub_sub_cancel]

 
theorem second_moment_terminal :
    ∫ y, ‖Real.sqrt n • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2
        ∂continuation (R.future n) x =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x := by
  rw [← second_moment_terminal_joint n R ha x hΦ hi, ← R.jointLaw_observations ha n x,
    integral_map measurable_observations.aemeasurable]
  exact ((((R.stronglyMeasurable_terminalFeature hΦ n x).sub stronglyMeasurable_const).const_smul
    (Real.sqrt n)).norm.pow 2).aestronglyMeasurable





theorem transport_bounds :
    let F := fun u : H => Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) (R.opinion n x)).map
      (F ∘ fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    quadraticTransportSq L L' ≠ ∞ ∧ W ^ 2 ≤ R.featureLoss Φ n x ∧
      R.featureLoss Φ n x ≤ 2 * σ * W - W ^ 2 := by
  intro F L L' σ W
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  let U := fun ω : CoupledPath (Fin n → E) E => F (R.terminalFeature Φ n x (observations ω))
  let V := fun ω : CoupledPath (Fin n → E) E => F (latentMean n Φ 0 ω)
  have h1 : L = (R.jointLaw ha n x).map U := by
    unfold L
    rw [← R.jointLaw_observations ha n x, Measure.map_map
      (hF.comp (R.stronglyMeasurable_terminalFeature hΦ n x).measurable) measurable_observations]
    rfl
  have h2 : L' = (R.jointLaw ha n x).map V := R.initialFeature_map ha n x hΦ hF
  have h3 : MemLp U 2 (R.jointLaw ha n x) :=
    ((memLp_terminal n R ha x hΦ hi).sub (memLp_const _)).const_smul (Real.sqrt n)
  have h4 : MemLp V 2 (R.jointLaw ha n x) :=
    ((memLp_latentMean n R ha x hi 0).sub (memLp_const _)).const_smul (Real.sqrt n)
  obtain ⟨h5, -, h6⟩ := quadraticTransportSq_bounds h3 h4
  have h7 := transport_loss_le h3 h4 (second_moment_terminal_joint n R ha x hΦ hi)
    (second_moment_latent n R ha x hΦ hi) (coupling_cost n R ha x hΦ hi)
  unfold W
  rw [h1, h2]
  refine ⟨h5, ?_, h7⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  exact h6.trans_eq (coupling_cost n R ha x hΦ hi)

end CovarianceLoss.ReverseRoute
