import CovarianceLoss.CompletionWeak
import CovarianceLoss.PrefixTransfer
import CovarianceLoss.HorizonGaussian

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology Real

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {p : Measure E} [IsProbabilityMeasure p] {G : ProbabilityMeasure H}
  [IsGaussian (G : Measure H)] {S : Measure (ℕ → E)}

theorem completion_gaussian_by_moments
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E) (k : ℕ → ℕ)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun i ↦ R.scaledCompletionLaw ha Φ (n i) (x i) (k i)
    let D := fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)
    (Tendsto Z atTop (𝓝 G) ↔ Tendsto D atTop (𝓝 0)) ∧
      (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto D atTop (𝓝 0)) := by
  have hi (i : ℕ) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hp := memLp_two_of_norm_le hΦ hb p
  have hs := horizon_target_second (t := 1) hp IsGaussian.memLp_two_id hc
    (by rw [one_smul, hG])
  rw [one_mul] at hs
  refine R.completion_iff_loss_of_weak_stick ha hΦ hn x hi k IsGaussian.memLp_two_id ?_
    (R.tendsto_stick_trace ha hΦ hb hn x ht (inner_feature_gaussian hp hc hG))
  rw [hs]
  exact (tendsto_featureVariance_of_trace hi hp ht).1

theorem ae_completion_iff_prefixLoss
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ → ℕ)
    (ht : ∀ᵐ ω ∂S, Tendsto (fun n ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ))
        atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    ∀ᵐ ω ∂S,
      let Z := fun n ↦ R.scaledCompletionLaw ha Φ n (samplePrefix n ω) (k n)
      let D := fun n ↦ R.prefixLoss Φ n (samplePrefix n ω) (k n)
      (Tendsto Z atTop (𝓝 G) ↔ Tendsto D atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ wassersteinTwo (Z n : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto D atTop (𝓝 0)) := by
  filter_upwards [ht] with ω hω
  exact R.completion_gaussian_by_moments ha hΦ hb (n := id) tendsto_id
    (fun n ↦ samplePrefix n ω) k hω hc hG

theorem conditional_completion_iff_prefixLoss
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ → ℕ)
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun n ω ↦ R.scaledCompletionLaw ha Φ n (samplePrefix n ω) (k n)
    let D := fun n ω ↦ R.prefixLoss Φ n (samplePrefix n ω) (k n)
    (VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) ∧
    (VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) := by
  intro Z D
  refine ht.law_criterion fun n hn ω ht' ↦ ?_
  exact R.completion_gaussian_by_moments ha hΦ hb hn
    (fun i ↦ samplePrefix (n i) (ω i)) (k ∘ n) ht' hc hG

include ha in
theorem conditional_raw_iff_prefixLoss
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ → ℕ)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    let Z := fun n ω ↦ R.scaledHorizonLaw Φ n (samplePrefix n ω) (k n)
    let D := fun n ω ↦ R.prefixLoss Φ n (samplePrefix n ω) (k n)
    (VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) ∧
    (VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) := by
  intro Z D
  refine ht.law_criterion fun n hn ω ht' ↦ ?_
  exact R.horizon_gaussian_iff_prefixLoss ha hΦ hb hn
    (fun i ↦ samplePrefix (n i) (ω i)) hr (k := k ∘ n) (hk.comp hn) ht' hc hG

end CovarianceLoss.GaussianInterval.HarmonicRule
