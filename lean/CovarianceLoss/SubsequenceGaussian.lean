import CovarianceLoss.SimultaneousLaws
import CovarianceLoss.GaussianInterval.FeatureImages

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem conditional_gaussian_subsequence (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {S : Measure (ℕ → E)} [IsFiniteMeasure S]
    (ht : VanishesUnder S (fun n ω => traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun n ω => R.scaledFeatureLaw Φ n (samplePrefix n ω)
    let D := fun n ω => boundedLipschitz (Z n ω : Measure H) (G : Measure H)
    let W := fun n ω => wassersteinTwo (Z n ω : Measure H) (G : Measure H)
    let L := fun n ω => R.featureLoss Φ n (samplePrefix n ω)
    let J := ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S,
      Tendsto (fun i => traceNorm (featureCovariance
        (R.opinion (φ (ψ i)) (samplePrefix (φ (ψ i)) ω)) Φ - featureCovariance p Φ))
          atTop (𝓝 0) ∧
      Tendsto (fun i => Z (φ (ψ i)) ω) atTop (𝓝 G) ∧
      Tendsto (fun i => D (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => W (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => L (φ (ψ i)) ω) atTop (𝓝 0)
    ((∀ U ∈ 𝓝 G, Tendsto (fun n => S {ω | Z n ω ∉ U}) atTop (𝓝 0)) ↔ J) ∧
      (VanishesUnder S D ↔ J) ∧ (VanishesUnder S W ↔ J) ∧ (TendstoInMeasure S L atTop 0 ↔ J) := by
  intro Z D W L J
  have hz (n : ℕ) : Measurable (Z n) :=
    (R.measurable_scaledFeatureLaw hΦ n).comp (measurable_samplePrefix n)
  have hd := fun n => (measurable_boundedLipschitz_pair (H := H)).comp
    ((hz n).prodMk (measurable_const (a := G)))
  have hw := fun n => (measurable_wassersteinTwo_pair (H := H)).comp
    ((hz n).prodMk (measurable_const (a := G)))
  have hl (n : ℕ) : AEStronglyMeasurable (L n) S :=
    ((Intervention.measurable_featureLoss R hΦ n).comp
      (measurable_samplePrefix n)).aestronglyMeasurable
  exact simultaneous_law_subsequence (G := G) (Z := Z) (D := D) (W := W) (L := L)
    ht hz hd hw hl fun n hn ω h =>
    R.gaussian_limit_iff_loss (G := G) (p := p) (n := n) ha hΦ hB hn.tendsto_atTop
      (fun i => samplePrefix (n i) ω) h hc hG

end CovarianceLoss.GaussianInterval.HarmonicRule
