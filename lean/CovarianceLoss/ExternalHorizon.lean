import CovarianceLoss.HorizonGaussian
import CovarianceLoss.ExternalGaussian

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {p : Measure E} [IsProbabilityMeasure p] {G : ProbabilityMeasure H}
  [IsGaussian (G : Measure H)] {S : Measure (ℕ → E)} {k : ℕ → ℕ} {r : ℝ}

include ha in
theorem ae_horizon_iff_prefixLoss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hr : 1 ≤ r) (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (ht : ∀ᵐ ω ∂S, Tendsto (fun n ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ))
        atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    ∀ᵐ ω ∂S,
      let Z := fun n ↦ R.scaledHorizonLaw Φ n (samplePrefix n ω) (k n)
      let L := fun n ↦ R.prefixLoss Φ n (samplePrefix n ω) (k n)
      (Tendsto Z atTop (𝓝 G) ↔ Tendsto L atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ wassersteinTwo (Z n : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto L atTop (𝓝 0)) := by
  filter_upwards [ht] with ω hω
  exact R.horizon_gaussian_iff_prefixLoss ha hΦ hb (n := id) tendsto_id
    (fun n ↦ samplePrefix n ω) hr hk hω hc hG

include ha in
theorem conditional_horizon_iff_prefixLoss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hr : 1 ≤ r) (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    VanishesUnder S (fun n ω ↦ wassersteinTwo
      (R.scaledHorizonLaw Φ n (samplePrefix n ω) (k n) : Measure H) (G : Measure H)) ↔
    TendstoInMeasure S (fun n ω ↦ R.prefixLoss Φ n (samplePrefix n ω) (k n)) atTop 0 := by
  rw [← vanishesUnder_enorm]
  constructor
  · intro hw
    refine ht.transfer hw fun n hn ω ht' hw' ↦ tendsto_zero_iff_eNorm_tendsto_zero.mp ?_
    exact (R.horizon_gaussian_iff_prefixLoss ha hΦ hb hn
      (fun i ↦ samplePrefix (n i) (ω i)) hr (k := k ∘ n) (hk.comp hn) ht' hc hG).2.mp hw'
  · intro hl
    refine ht.transfer hl fun n hn ω ht' hl' ↦ ?_
    exact (R.horizon_gaussian_iff_prefixLoss ha hΦ hb hn
      (fun i ↦ samplePrefix (n i) (ω i)) hr (k := k ∘ n) (hk.comp hn) ht' hc hG).2.mpr
        (tendsto_zero_iff_eNorm_tendsto_zero.mpr hl')

include ha in
theorem tendsto_prefixLoss_of_total (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {n k : ℕ → ℕ} {x : ∀ i, Fin (n i) → E}
    (hl : Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0) := by
  have hi (i) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun i ↦ ((R.prefixLoss_split ha (n i) (x i) hΦ (hi i)).2 (k i)).1)
    (fun i ↦ R.prefixLoss_le ha (n i) (x i) hΦ (hi i) (k i))

include ha in
theorem ae_horizon_of_loss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hr : 1 ≤ r) (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (ht : ∀ᵐ ω ∂S, Tendsto (fun n ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ))
        atTop (𝓝 0))
    (hl : ∀ᵐ ω ∂S, Tendsto (fun n ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    ∀ᵐ ω ∂S, Tendsto (fun n ↦ wassersteinTwo
      (R.scaledHorizonLaw Φ n (samplePrefix n ω) (k n) : Measure H) (G : Measure H))
        atTop (𝓝 0) := by
  filter_upwards [R.ae_horizon_iff_prefixLoss ha hΦ hb hr hk ht hc hG, hl] with ω he hω
  exact he.2.mpr (R.tendsto_prefixLoss_of_total ha hΦ hb
    (n := id) (x := fun n ↦ samplePrefix n ω) hω)

include ha in
theorem conditional_horizon_of_loss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hr : 1 ≤ r) (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hl : TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0)
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    VanishesUnder S (fun n ω ↦ wassersteinTwo
      (R.scaledHorizonLaw Φ n (samplePrefix n ω) (k n) : Measure H) (G : Measure H)) := by
  apply (R.conditional_horizon_iff_prefixLoss ha hΦ hb hr hk ht hc hG).mpr
  rw [← vanishesUnder_enorm] at hl ⊢
  refine hl.transfer hl fun n _ ω h _ ↦ tendsto_zero_iff_eNorm_tendsto_zero.mp ?_
  exact R.tendsto_prefixLoss_of_total ha hΦ hb (x := fun i ↦ samplePrefix (n i) (ω i))
    (tendsto_zero_iff_eNorm_tendsto_zero.mpr h)

end CovarianceLoss.GaussianInterval.HarmonicRule
