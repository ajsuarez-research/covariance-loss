import CovarianceLoss.ObservedFourth
import CovarianceLoss.TransportMoments

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

noncomputable def scaledFeatureLaw (Φ : E → H) (n : ℕ) (x : Fin n → E) : ProbabilityMeasure H :=
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  ((continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)).toProbabilityMeasure

noncomputable def scaledStickLaw (ha : 0 < a) (Φ : E → H) (n : ℕ) (x : Fin n → E) :
    ProbabilityMeasure H :=
  let q := R.opinion n x
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
  ((stickLaw (a + n) (by positivity) q).map
    (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))).toProbabilityMeasure

theorem scaledFeature_second (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    (∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H)) =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x ∧
    (∫ z, ‖z‖ ^ 2 ∂(R.scaledStickLaw ha Φ n x : Measure H)) =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ := by
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Φ y ∂M ω
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hZ : Measurable (F ∘ μ[V | ⨆ k, ℱ k]) :=
    hF.comp (stronglyMeasurable_condExp.mono (iSup_le ℱ.le)).measurable
  have hT : Measurable (F ∘ V) := hF.comp (hΦ.integral_kernel (κ := M)).measurable
  have h₁ : (R.scaledFeatureLaw Φ n x : Measure H) = μ.map (F ∘ μ[V | ⨆ k, ℱ k]) :=
    R.terminalFeature_map ha n x hΦ hi hF
  have h₂ : (R.scaledStickLaw ha Φ n x : Measure H) = μ.map (F ∘ V) :=
    R.initialFeature_map ha n x hΦ hF
  have hm (P : Measure H) : AEStronglyMeasurable (fun z ↦ ‖z‖ ^ 2) P :=
    (continuous_norm.pow 2).aestronglyMeasurable
  obtain ⟨_, _, _, hσ, hz, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  rw [h₁, h₂, integral_map hZ.aemeasurable (hm _), integral_map hT.aemeasurable (hm _),
    R.featureLoss_eq_joint ha hΦ n x]
  exact ⟨hz, hσ⟩

theorem scaledFeature_fourth (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) :
    let K : ℝ≥0 := ⟨3 * B ^ 4, by positivity⟩
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledFeatureLaw Φ n x : Measure H)) ≤ K ∧
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledStickLaw ha Φ n x : Measure H)) ≤ K := by
  intro K
  obtain ⟨hi, hz, hC, _⟩ := R.observed_fourth ha n x hΦ hb
  obtain ⟨hv, hT, hD⟩ := R.jointLaw_stick_fourth ha n x hΦ hb
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  let μ := R.jointLaw ha n x
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Φ y ∂M ω
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hm : Measurable (F ∘ V) := hF.comp (hΦ.integral_kernel (κ := M)).measurable
  have he : (R.scaledStickLaw ha Φ n x : Measure H) = μ.map (F ∘ V) :=
    R.initialFeature_map ha n x hΦ hF
  have hV : MemLp (F ∘ V) 4 μ :=
    (hv.sub (memLp_const (∫ z, Φ z ∂R.opinion n x))).const_smul (Real.sqrt n)
  have hZ : MemLp id 4 (R.scaledFeatureLaw Φ n x : Measure H) := hi
  rw [ENNReal.coe_nnreal_eq]
  constructor
  · have h : Integrable (fun z ↦ ‖z‖ ^ 4) (R.scaledFeatureLaw Φ n x : Measure H) :=
      hZ.integrable_norm_pow (p := 4) (by decide)
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (sq_nonneg _)).trans (hz.trans hC))
  · have hg : Measurable (fun z : H ↦ ENNReal.ofReal (‖z‖ ^ 4)) :=
      (measurable_id.norm.pow_const 4).ennreal_ofReal
    rw [he, lintegral_map hg hm, ← ofReal_integral_eq_lintegral_ofReal
      (hV.integrable_norm_pow (p := 4) (by decide)) (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hT.trans hD)

end CovarianceLoss.GaussianInterval.HarmonicRule
