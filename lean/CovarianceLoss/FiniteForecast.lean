import CovarianceLoss.HorizonSplit

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

noncomputable def scaledHorizonLaw (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    ProbabilityMeasure H :=
  let P := (continuation (R.future n) x).map (withStart x k)
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  (P.map (F ∘ fun z ↦ ∫ y, Φ y ∂R.future n k z)).toProbabilityMeasure

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem scaledHorizonLaw_map (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
    let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
    (R.scaledHorizonLaw Φ n x k : Measure H) = μ.map (F ∘ X) := by
  intro μ F X
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hm := (hΦ.integral_kernel (κ := R.future n k)).measurable
  have he : μ.map (history k) = (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  unfold scaledHorizonLaw
  rw [Measure.coe_toProbabilityMeasure, ← he, Measure.map_map (hF.comp hm) (measurable_history k)]
  simp only [X, forecasts_apply, Function.comp_def]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem jointLaw_horizon_moments (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let P := (continuation (R.future n) x).map (withStart x k)
    let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
    let V := featureVariance P (fun z ↦ ∫ y, Φ y ∂R.future n k z)
    let c := ∫ z, Φ z ∂R.opinion n x
    MemLp X 2 μ ∧ (∫ ω, X ω ∂μ) = c ∧
      (∫ ω, ‖Real.sqrt n • (X ω - c)‖ ^ 2 ∂μ) = n * V ∧ 0 ≤ V := by
  intro μ P X V c
  obtain ⟨hX, _, hm, _⟩ := mixture_featureVariance (R.jointLaw_forecast_mixture ha n x k) hi
  have he : μ.map (history k) = P :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have hv : V = ∫ ω, ‖X ω - c‖ ^ 2 ∂μ := by
    have hx : V = featureVariance μ X := by
      unfold V X
      rw [← he, featureVariance_map (measurable_history k)
        (hΦ.integral_kernel (κ := R.future n k))]
      simp only [forecasts_apply]
    rw [hx, featureVariance_eq hX, hm]
  refine ⟨hX, hm, ?_, hv.symm ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩
  rw [hv]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
    integral_const_mul]

end CovarianceLoss.GaussianInterval.HarmonicRule
