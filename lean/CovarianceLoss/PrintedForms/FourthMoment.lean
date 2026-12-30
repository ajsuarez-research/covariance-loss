import CovarianceLoss.FeatureLaws
import CovarianceLoss.TransportMoments
import CovarianceLoss.WeakTransport











namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology InnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B a : ℝ}

 
theorem lintegral_fourth_scaledFeatureLaw_le (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤
      ENNReal.ofReal (48 * B ^ 4) := by
  have h (K : ℝ≥0) (hK : (K : ℝ) ≤ 48 * B ^ 4)
      (hz : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤ K) :
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤
        ENNReal.ofReal (48 * B ^ 4) := by
    refine hz.trans ?_
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal hK
  refine h _ ?_ (R.scaledFeature_fourth ha n x hΦ hb).1
  change 3 * B ^ 4 ≤ 48 * B ^ 4
  have : 0 ≤ B ^ 4 := by positivity
  linarith



theorem tendsto_wassersteinTwo_of_weak (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ → ℕ) (x : ∀ i, Fin (n i) → E)
    {ν : ProbabilityMeasure H}
    (h : Tendsto (fun i => R.scaledFeatureLaw Φ (n i) (x i)) atTop (𝓝 ν)) :
    Tendsto (fun i => wassersteinTwo (R.scaledFeatureLaw Φ (n i) (x i) : Measure H)
      (ν : Measure H)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ (n i) (x i) : Measure H)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(ν : Measure H))) :=
  ⟨tendsto_wassersteinTwo_of_fourth h fun i => (R.scaledFeature_fourth ha _ (x i) hΦ hb).1,
    tendsto_second_of_fourth h fun i => (R.scaledFeature_fourth ha _ (x i) hΦ hb).1⟩

end CovarianceLoss.PrintedForms
