import CovarianceLoss.FeatureCovariance
import CovarianceLoss.TransportRegion.CovarianceSplit
















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section General

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {U : Ω → H}



theorem covarianceOperator_map_eq_featureCovariance (hU : MemLp U 2 μ)
    (h₀ : (∫ ω, U ω ∂μ) = 0) : covarianceOperator (μ.map U) = featureCovariance μ U := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [covarianceOperator_map_eq_covarianceBilin hU h₀ x y, featureCovariance,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

omit [SecondCountableTopology H] in
 
theorem featureCovariance_sub_const (hU : AEMeasurable U μ) (c : H) :
    featureCovariance μ (fun ω ↦ U ω - c) = featureCovariance μ U := by
  have h : μ.map (fun ω ↦ U ω - c) = (μ.map U).map fun z ↦ -c + z := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hU]
    refine congrArg (fun f ↦ μ.map f) (funext fun ω ↦ ?_)
    rw [Function.comp_apply]
    abel
  rw [featureCovariance, featureCovariance, h, covarianceBilin_map_const_add]

end General

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

 
theorem terminal_covariance (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    covarianceOperator ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) =
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
  have hT := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have h₁ : featureCovariance (R.jointLaw ha n x) (centeredTerminal R ha Φ n x) =
      featureCovariance (R.jointLaw ha n x)
        (fun ω ↦ R.terminalFeature Φ n x (observations ω) - ∫ y, Φ y ∂R.opinion n x) := by
    rw [featureCovariance, featureCovariance,
      Measure.map_congr (centeredTerminal_ae_eq R ha n x hΦ hi)]
  have h₂ : featureCovariance (R.jointLaw ha n x)
      (fun ω ↦ R.terminalFeature Φ n x (observations ω) - ∫ y, Φ y ∂R.opinion n x) =
      featureCovariance (R.jointLaw ha n x) (R.terminalFeature Φ n x ∘ observations) :=
    featureCovariance_sub_const (hT.comp measurable_observations).aemeasurable _
  rw [covarianceOperator_map_eq_featureCovariance (memLp_centeredTerminal R ha n x hi)
    (integral_centeredTerminal R ha n x hi), h₁, h₂, featureCovariance, featureCovariance,
    ← R.jointLaw_observations ha n x, Measure.map_map hT measurable_observations]

 
theorem initial_covariance (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    covarianceOperator ((R.jointLaw ha n x).map (centeredInitial R Φ n x)) =
      (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ := by
  obtain ⟨hv, -⟩ := initial_mean R ha n x hi
  have h : featureCovariance (R.jointLaw ha n x) (centeredInitial R Φ n x) =
      featureCovariance (R.jointLaw ha n x)
        (fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω) :=
    featureCovariance_sub_const hv.aestronglyMeasurable.aemeasurable _
  rw [covarianceOperator_map_eq_featureCovariance (memLp_centeredInitial R ha n x hi)
    (integral_centeredInitial R ha n x hi), h]
  exact featureCovariance_beta (by positivity) (R.jointLaw_initial_beta ha n x) hΦ hi

 
theorem residual_covariance (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    covarianceOperator ((R.jointLaw ha n x).map fun ω ↦
        centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) =
      (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
  rw [← initial_covariance R ha n x hΦ hi, ← terminal_covariance R ha n x hΦ hi,
    covariance_initial_eq_add R ha n x hi, add_sub_cancel_left]

include ha in
 
theorem residual_trace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    HasSum (fun i ↦ n * ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) (b i), b i⟫)
      (R.featureLoss Φ n x) := by
  let Z : CoupledPath (Fin n → E) E → H := fun ω ↦
    TraceClass.latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)
  have hZ : MemLp Z 2 (R.jointLaw ha n x) :=
    (TraceClass.memLp_latentMean n R ha x hi 0).sub
      (TraceClass.memLp_terminal_joint n R ha x hΦ hi)
  let D := TraceClass.covariance (R.jointLaw ha n x) Z
  have hD : (D : H →L[ℝ] H) =
      (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
    have h := congrArg (TraceClass.Operator.toCLM (H := H))
      (TraceClass.covariance_latent_sub_terminal n R ha x hΦ hi)
    simpa only [map_sub, map_smul, TraceClass.coe_covariance hi,
      TraceClass.coe_covariance (TraceClass.memLp_terminalFeature R ha n x hΦ hi)] using h
  have ht : (n : ℝ) * TraceClass.Operator.trace D = R.featureLoss Φ n x := by
    have h := TraceClass.norm_covariance_latent n R ha x hΦ hi
    change (n : ℝ) * ‖D‖ = R.featureLoss Φ n x at h
    rwa [TraceClass.Operator.norm_eq_trace (TraceClass.covariance_isPositive hZ)] at h
  have h := (TraceClass.Operator.hasSum_trace b D).mul_left (n : ℝ)
  rwa [hD, ht] at h




theorem featureCovariance_criterion (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
          featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 ↔
      ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) := by
  rw [← residual_covariance R ha n x hΦ hi, ← terminal_covariance R ha n x hΦ hi]
  exact covariance_criterion R ha n x hi



theorem lower_boundary_of_featureCovariance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (hAD : featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    W ^ 2 = R.featureLoss Φ n x := by
  refine lower_boundary_of_covariance R ha n x hΦ hi ?_
  rw [terminal_covariance R ha n x hΦ hi, residual_covariance R ha n x hΦ hi]
  exact hAD

end Rule

end CovarianceLoss.TransportRegion
