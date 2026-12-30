import CovarianceLoss.CoupledTraceLimit
import CovarianceLoss.GaussianInterval.VariationBounds
import CovarianceLoss.QuantileRepresentation
import CovarianceLoss.TraceClass.Consistency
















namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology InnerProductSpace

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ}



theorem traceNorm_featureCovariance_sub_le_six_mul [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] (hΦ : Measurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    traceNorm (featureCovariance Q Φ - featureCovariance P Φ) ≤
      ENNReal.ofReal (6 * B ^ 2 *
        sSup {r : ℝ | ∃ A, MeasurableSet A ∧ |Q.real A - P.real A| = r}) := by
  rw [← half_tvDist_eq_sSup]
  exact traceNorm_featureCovariance_sub_le Q P hΦ.stronglyMeasurable hB





theorem exists_common_probability_space [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {P : ProbabilityMeasure E} {q : ℕ → ProbabilityMeasure E} (h : Tendsto q atTop (𝓝 P))
    (hc : ∀ᵐ y ∂(P : Measure E), ContinuousAt Φ y) :
    ∃ (X : ℕ → ℝ → E) (Y : ℝ → E), (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, (volume.restrict (Ioo (0 : ℝ) 1)).map (X n) = (q n : Measure E)) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map Y = (P : Measure E) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        Tendsto (fun n => X n t) atTop (𝓝 (Y t)) ∧
        Tendsto (fun n => Φ (X n t)) atTop (𝓝 (Φ (Y t))) ∧
        Tendsto (fun n => TraceClass.Operator.tensor (Φ (X n t)) (Φ (X n t))) atTop
          (𝓝 (TraceClass.Operator.tensor (Φ (Y t)) (Φ (Y t)))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  obtain ⟨X, hm, hl, hX⟩ := exists_quantile_representation P
  refine ⟨fun n => X (q n), X P, fun n => hm _, hm _, fun n => hl _, hl _, ?_⟩
  have hc' : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ContinuousAt Φ (X P t) := by
    rw [← hl P] at hc
    exact ae_of_ae_map (hm P).aemeasurable hc
  filter_upwards [hX h, hc'] with t ht hct
  have h1 := hct.tendsto.comp ht
  exact ⟨ht, h1, (TraceClass.continuous_tensor_self.tendsto _).comp h1⟩

omit [MeasurableSpace E] in
 
theorem norm_tensor_self_le (hB : ∀ y, ‖Φ y‖ ≤ B) (y : E) :
    ‖TraceClass.Operator.tensor (Φ y) (Φ y)‖ ≤ B ^ 2 := by
  rw [TraceClass.Operator.norm_tensor, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2

end CovarianceLoss.PrintedForms
