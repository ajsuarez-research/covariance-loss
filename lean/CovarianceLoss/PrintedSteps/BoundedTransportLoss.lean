import CovarianceLoss.ExternalProbability
import CovarianceLoss.FeatureLaws
import CovarianceLoss.GaussianInterval.Wasserstein
import CovarianceLoss.ObservedCost
import CovarianceLoss.QuadraticTransport
import CovarianceLoss.SpectralCollapse.CredibleBall




























namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal

universe u

 
theorem sqrt_toReal_quadraticTransportSq {H : Type*} [MeasurableSpace H] [PseudoEMetricSpace H]
    (μ ν : Measure H) : √(quadraticTransportSq μ ν).toReal = (wassersteinTwo μ ν).toReal := by
  rw [wassersteinTwo, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty





theorem wassersteinTwo_bounds (ha : 0 < a) (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    let W := (wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledStickLaw ha Φ n x : Measure H)).toReal
    wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H)
        (R.scaledStickLaw ha Φ n x : Measure H) ≠ ∞ ∧
      W ^ 2 ≤ R.featureLoss Φ n x ∧
      R.featureLoss Φ n x ≤
        2 * √(n / (a + n + 1) * featureVariance (R.opinion n x) Φ) * W - W ^ 2 := by
  intro W
  obtain ⟨h1, h2, h3⟩ := R.observed_transport ha n x hΦ hi
  have h0 : wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledStickLaw ha Φ n x : Measure H) ≠ ∞ := by
    rw [wassersteinTwo]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) h1
  have hW : √(quadraticTransportSq (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledStickLaw ha Φ n x : Measure H)).toReal = W :=
    sqrt_toReal_quadraticTransportSq _ _
  refine ⟨h0, ?_, ?_⟩
  · rw [← hW]
    exact h2
  · rw [← hW]
    exact h3

omit [StandardBorelSpace E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem scale_le_of_bound (ha : 0 < a) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    √(n / (a + n + 1) * featureVariance (R.opinion n x) Φ) ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary E))
  rw [Real.sqrt_le_iff]
  refine ⟨hB0, ?_⟩
  have h0 : (0 : ℝ) ≤ (n : ℝ) / (a + n + 1) := by positivity
  have h1 : (n : ℝ) / (a + n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hV : featureVariance (R.opinion n x) Φ ≤ B ^ 2 := featureVariance_le_sq hB
  linarith [mul_le_mul_of_nonneg_left hV h0, mul_le_mul_of_nonneg_right h1 (sq_nonneg B)]




theorem transport_tendsto_iff_loss_of_scale (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (n : ℕ → ℕ) (x : ∀ i, Fin (n i) → E) (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i))) {C : ℝ}
    (hσ : ∀ i, √(n i / (a + n i + 1) * featureVariance (R.opinion (n i) (x i)) Φ) ≤ C) :
    Tendsto (fun i ↦ wassersteinTwo (R.scaledFeatureLaw Φ (n i) (x i) : Measure H)
        (R.scaledStickLaw ha Φ (n i) (x i) : Measure H)) atTop (𝓝 0) ↔
      Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0) := by
  have hb (i : ℕ) := wassersteinTwo_bounds R ha (n i) (x i) hΦ (hi i)
  rw [← ENNReal.tendsto_toReal_zero_iff fun i ↦ (hb i).1]
  exact transport_tendsto_zero_iff
    (σ := fun i ↦ √(n i / (a + n i + 1) * featureVariance (R.opinion (n i) (x i)) Φ))
    (fun i ↦ ENNReal.toReal_nonneg) (fun i ↦ (hb i).2.1)
    (fun i ↦ (hb i).2.2.trans (sub_le_self _ (sq_nonneg _))) hσ




theorem transport_tendsto_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ → ℕ) (x : ∀ i, Fin (n i) → E) :
    Tendsto (fun i ↦ wassersteinTwo (R.scaledFeatureLaw Φ (n i) (x i) : Measure H)
        (R.scaledStickLaw ha Φ (n i) (x i) : Measure H)) atTop (𝓝 0) ↔
      Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0) :=
  transport_tendsto_iff_loss_of_scale R ha hΦ n x
    (fun _ ↦ MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))
    (fun i ↦ scale_le_of_bound R ha hB (n i) (x i))





theorem transport_inMeasure_iff_loss_of_scale (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    {S : Measure (ℕ → E)} (hi : ∀ n (x : Fin n → E), MemLp Φ 2 (R.opinion n x))
    (hσ : ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, S {ω | C <
      √(n / (a + n + 1) * featureVariance (R.opinion n (samplePrefix n ω)) Φ)} ≤ δ) :
    VanishesUnder S (fun n ω ↦ wassersteinTwo
        (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)
        (R.scaledStickLaw ha Φ n (samplePrefix n ω) : Measure H)) ↔
      TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0 := by
  have hb (n : ℕ) (ω : ℕ → E) :=
    wassersteinTwo_bounds R ha n (samplePrefix n ω) hΦ (hi n (samplePrefix n ω))
  have he : (fun n ω ↦ wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)
      (R.scaledStickLaw ha Φ n (samplePrefix n ω) : Measure H)) =
      fun n ω ↦ ‖(wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)
        (R.scaledStickLaw ha Φ n (samplePrefix n ω) : Measure H)).toReal‖ₑ := by
    funext n ω
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb n ω).1]
  rw [he, vanishesUnder_enorm]
  exact transport_in_measure_iff
    (σ := fun n ω ↦ √(n / (a + n + 1) * featureVariance (R.opinion n (samplePrefix n ω)) Φ))
    (fun n ↦ ae_of_all _ fun ω ↦ ENNReal.toReal_nonneg)
    (fun n ↦ ae_of_all _ fun ω ↦ (hb n ω).2.1)
    (fun n ↦ ae_of_all _ fun ω ↦ (hb n ω).2.2.trans (sub_le_self _ (sq_nonneg _))) hσ




theorem transport_inMeasure_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (S : Measure (ℕ → E)) :
    VanishesUnder S (fun n ω ↦ wassersteinTwo
        (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)
        (R.scaledStickLaw ha Φ n (samplePrefix n ω) : Measure H)) ↔
      TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0 := by
  refine transport_inMeasure_iff_loss_of_scale R ha hΦ
    (fun _ _ ↦ MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)) fun δ _ ↦ ?_
  refine ⟨max B 1, lt_max_of_lt_right one_pos, Eventually.of_forall fun n ↦ ?_⟩
  have h : {ω : ℕ → E | max B 1 <
      √(n / (a + n + 1) * featureVariance (R.opinion n (samplePrefix n ω)) Φ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (scale_le_of_bound R ha hB n (samplePrefix n ω)).trans (le_max_left _ _)
  rw [h, measure_empty]
  exact zero_le

end CovarianceLoss.PrintedSteps
