import CovarianceLoss.TraceClass.ReverseLoss






















namespace CovarianceLoss.ReverseRoute

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass
open scoped Topology

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} (n : ℕ)
  (R : HarmonicRule E a) (ha : 0 < a) (x : Fin n → E) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
  (hi : MemLp Φ 2 (R.opinion n x))

include hΦ hi

 
theorem forecastMean_condExp (k : ℕ) :
    (fun ω => ∫ y, Φ y ∂R.future n k (history k ω)) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[latentMean n Φ 0 |
        observed (Fin n → E) E (ProbabilityMeasure E) k] := by
  obtain ⟨-, -, -, h1, -, -, h2⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  have h3 : Integrable Φ (latentMeasure E n 0 ∘ₘ R.jointLaw ha n x) := by
    rw [latentMeasure_comp n R ha x 0]
    exact hi.integrable one_le_two
  have h4 := feature_condExp ((observed (Fin n → E) E (ProbabilityMeasure E)).le k) (h1 k) (h2 k)
    hΦ h3
  have h5 : (fun ω => ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω) =
      fun ω => ∫ y, Φ y ∂R.future n k (history k ω) := funext fun ω => by rw [forecasts_apply]
  rw [h5] at h4
  exact h4

variable [SecondCountableTopology H]

 
theorem tendsto_ae_forecastMean :
    ∀ᵐ ω ∂R.jointLaw ha n x, Tendsto (fun k => ∫ y, Φ y ∂R.future n k (history k ω)) atTop
      (𝓝 ((R.jointLaw ha n x)[latentMean n Φ 0 |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω)) := by
  filter_upwards [ae_all_iff.2 (forecastMean_condExp n R ha x hΦ hi),
    tendsto_ae_condExp (observed (Fin n → E) E (ProbabilityMeasure E)) (latentMean n Φ 0)]
    with ω h1 h2
  exact h2.congr fun k => (h1 k).symm

 
theorem terminalFeature_projection :
    (fun ω => R.terminalFeature Φ n x (observations ω)) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[latentMean n Φ 0 |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] := by
  filter_upwards [R.history_eq_withStart ha n x, tendsto_ae_forecastMean n R ha x hΦ hi]
    with ω h1 h2
  simp only [h1] at h2
  exact h2.limUnder_eq

 
theorem memLp_terminal :
    MemLp (fun ω => R.terminalFeature Φ n x (observations ω)) 2 (R.jointLaw ha n x) :=
  ((memLp_latentMean n R ha x hi 0).condExp (by norm_num)).ae_eq
    (terminalFeature_projection n R ha x hΦ hi).symm

 
theorem integral_terminal :
    ∫ ω, R.terminalFeature Φ n x (observations ω) ∂R.jointLaw ha n x =
      ∫ y, Φ y ∂R.opinion n x := by
  rw [integral_congr_ae (terminalFeature_projection n R ha x hΦ hi),
    integral_condExp (iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le),
    integral_latentMean n R ha x hi 0]

 
theorem tendsto_forecastMean :
    Tendsto (fun k => ∫ ω, ‖∫ y, Φ y ∂R.future n k (history k ω) -
      R.terminalFeature Φ n x (observations ω)‖ ^ 2 ∂R.jointLaw ha n x) atTop (𝓝 0) := by
  have h1 : ∀ᵐ ω ∂R.jointLaw ha n x, Tendsto (fun k => ∫ y, Φ y ∂R.future n k (history k ω)) atTop
      (𝓝 (R.terminalFeature Φ n x (observations ω))) := by
    filter_upwards [tendsto_ae_forecastMean n R ha x hΦ hi,
      terminalFeature_projection n R ha x hΦ hi] with ω h2 h3
    rwa [h3]
  have h4 := feature_mean_square_limit (observed (Fin n → E) E (ProbabilityMeasure E))
    (fun j ω => ∫ y, Φ y ∂forecasts n (R.future n) j ω) n
    (fun ω => R.terminalFeature Φ n x (observations ω)) (memLp_latentMean n R ha x hi 0)
    (fun k => by simpa only [forecasts_apply] using forecastMean_condExp n R ha x hΦ hi k)
    (by simpa only [forecasts_apply] using h1)
  simpa only [forecasts_apply] using h4

end CovarianceLoss.ReverseRoute
