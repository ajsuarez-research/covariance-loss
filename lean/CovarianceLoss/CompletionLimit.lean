import CovarianceLoss.CompletionMoments
import CovarianceLoss.ConditionalGaussian

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

theorem completion_common_limit (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ → ℕ) (x : ∀ i, Fin (n i) → E) (k : ℕ → ℕ) {P : ProbabilityMeasure H}
    (ht : Tendsto (fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)) atTop (𝓝 P)) :
    let Z := fun i ↦ R.scaledCompletionLaw ha Φ (n i) (x i) (k i)
    let r := fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)
    (Tendsto Z atTop (𝓝 P) ↔ Tendsto r atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (P : Measure H)) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0)) := by
  intro Z r
  let T := fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)
  let K : ℝ≥0 := ⟨3 * B ^ 4, by positivity⟩
  have hi (i : ℕ) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hZ (i : ℕ) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Z i : Measure H)) ≤ K := by
    obtain ⟨hm, hv⟩ := R.scaledCompletion_fourth ha (n i) (x i) hΦ hb (k i)
    have h : Integrable (fun z ↦ ‖z‖ ^ 4) (Z i : Measure H) :=
      hm.integrable_norm_pow (p := 4) (by decide)
    rw [ENNReal.coe_nnreal_eq, ← ofReal_integral_eq_lintegral_ofReal h
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (sq_nonneg _)).trans hv)
  have hT (i : ℕ) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(T i : Measure H)) ≤ K :=
    (R.scaledFeature_fourth ha _ _ hΦ hb).2
  have he : Tendsto Z atTop (𝓝 P) ↔ Tendsto r atTop (𝓝 0) := by
    constructor
    · intro hz
      have h := (tendsto_second_of_fourth ht hT).sub (tendsto_second_of_fourth hz hZ)
      rw [sub_self] at h
      refine h.congr fun i ↦ ?_
      have h₁ := R.scaledCompletion_second ha (n i) (x i) hΦ (hi i) (k i)
      have h₂ := (R.scaledFeature_second ha (n i) (x i) hΦ (hi i)).2
      exact (congrArg₂ (· - ·) h₂ h₁).trans (sub_sub_cancel _ _)
    · intro hr
      apply tendsto_weak_of_transport ht
      have h := ENNReal.tendsto_ofReal hr
      rw [ENNReal.ofReal_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) ?_
      intro i
      obtain ⟨hf, hw, _⟩ := R.completion_transport ha (n i) (x i) hΦ (hi i) (k i)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hw
      exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hw)
  exact ⟨he, fun h ↦ he.mp (tendsto_weak_of_wassersteinTwo h),
    fun h ↦ tendsto_wassersteinTwo_of_fourth (he.mpr h) hZ⟩

theorem completion_gaussian_iff_prefixLoss (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) {p : Measure E} [IsProbabilityMeasure p]
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E) (k : ℕ → ℕ)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun i ↦ R.scaledCompletionLaw ha Φ (n i) (x i) (k i)
    let r := fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)
    (Tendsto Z atTop (𝓝 G) ↔ Tendsto r atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0)) :=
  R.completion_common_limit ha hΦ hb n x k (R.tendsto_stick_trace ha hΦ hb hn x ht
    (inner_feature_gaussian (memLp_two_of_norm_le hΦ hb p) hc hG))

end CovarianceLoss.GaussianInterval.HarmonicRule
