import CovarianceLoss.TraceClass.StrongLaw

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open CovarianceLoss.TraceClass.Operator
open scoped Topology ENNReal NNReal

namespace CovarianceLoss.HilbertCoupling

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ}

variable [TopologicalSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {Y : Ω → E}
  {q : ℕ → Measure E} {p : Measure E}

omit [CompleteSpace H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem coupled_feature_integrals (hΦ : StronglyMeasurable Φ)
    (hc : ∀ᵐ y ∂p, ContinuousAt Φ y) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hx : ∀ n, μ.map (X n) = q n) (hy : μ.map Y = p)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : H → F} (hf : Continuous f)
    {C : ℝ} (hC : ∀ y, ‖f (Φ y)‖ ≤ C) :
    Tendsto (fun n ↦ ∫ y, f (Φ y) ∂q n) atTop (𝓝 (∫ y, f (Φ y) ∂p)) := by
  have hm := hf.comp_stronglyMeasurable hΦ
  have h (Z : Ω → E) (hZ : Measurable Z) :
      ∫ y, f (Φ y) ∂μ.map Z = ∫ ω, f (Φ (Z ω)) ∂μ :=
    integral_map hZ.aemeasurable hm.aestronglyMeasurable
  rw [← hy] at hc
  have h1 := ae_of_ae_map hY.aemeasurable hc
  simp_rw [← hx, ← hy, h Y hY, fun n ↦ h (X n) (hX n)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hm.comp_measurable (hX n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ hC (X n ω)) ?_
  filter_upwards [h1, hl] with ω hω h2
  exact (hf.tendsto _).comp (hω.tendsto.comp h2)

theorem traceNorm_limit_of_coupling [∀ n, IsProbabilityMeasure (q n)] [IsProbabilityMeasure p]
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : ∀ᵐ y ∂p, ContinuousAt Φ y) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hx : ∀ n, μ.map (X n) = q n) (hy : μ.map Y = p)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ traceNorm (featureCovariance (q n) Φ - featureCovariance p Φ))
      atTop (𝓝 0) := by
  refine (tendsto_covariance_iff (Q := q) (fun n ↦ memLp_two_of_norm_le hΦ hB (q n))
    (memLp_two_of_norm_le hΦ hB p)).mp (tendsto_covariance ?_ ?_)
  · exact coupled_feature_integrals hΦ hc hX hY hx hy hl continuous_id hB
  · apply coupled_feature_integrals hΦ hc hX hY hx hy hl continuous_tensor_self (C := B ^ 2)
    intro y
    rw [norm_tensor, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2

end CovarianceLoss.HilbertCoupling
