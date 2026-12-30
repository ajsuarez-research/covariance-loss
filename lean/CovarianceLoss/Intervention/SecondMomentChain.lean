import CovarianceLoss.ConditionalSecond
import Mathlib.MeasureTheory.Measure.Portmanteau














open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.Intervention

section Portmanteau

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  {G : ProbabilityMeasure H} {Q : ℕ → ProbabilityMeasure H}

 
theorem lintegral_sq_norm_le_liminf (ht : Tendsto Q atTop (𝓝 G)) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(G : Measure H)) ≤
      liminf (fun i ↦ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(Q i : Measure H)) atTop :=
  lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (G : Measure H)) (μs := fun i ↦ (Q i : Measure H)) (f := fun z ↦ ‖z‖ ^ 2)
    (by fun_prop) (fun z ↦ by positivity)
    fun _ hO ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hO



theorem second_le_liminf_of_weak [SecondCountableTopology H] (ht : Tendsto Q atTop (𝓝 G))
    (hq : ∀ i, MemLp id 2 (Q i : Measure H)) {K : ℝ}
    (hK : ∀ i, (∫ z, ‖z‖ ^ 2 ∂(Q i : Measure H)) ≤ K) :
    MemLp id 2 (G : Measure H) ∧
      (∫ z, ‖z‖ ^ 2 ∂(G : Measure H)) ≤
        liminf (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(Q i : Measure H)) atTop := by
  have hm (μ : Measure H) : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 2) μ :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hb (i : ℕ) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(Q i : Measure H)) ≤ ENNReal.ofReal K := by
    have h : Integrable (fun z : H ↦ ‖z‖ ^ 2) (Q i : Measure H) :=
      (hq i).integrable_norm_pow (p := 2) (by decide)
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hK i)
  have h := lintegral_sq_norm_le_liminf ht
  have hl : liminf (fun i ↦ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(Q i : Measure H)) atTop ≤
      ENNReal.ofReal K := liminf_le_of_frequently_le' (Frequently.of_forall hb)
  constructor
  · refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ⟨hm _, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
    exact (h.trans hl).trans_lt ENNReal.ofReal_lt_top
  · have hr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl) h
    rw [← ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top (Eventually.of_forall hb)] at hr
    have he (μ : Measure H) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂μ).toReal = ∫ z, ‖z‖ ^ 2 ∂μ :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) (hm μ)).symm
    simpa only [he] using hr

end Portmanteau

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem second_eq_featureVariance {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp Φ 2 p)
    {G : ProbabilityMeasure H} (hg : MemLp id 2 (G : Measure H))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    (∫ z, ‖z‖ ^ 2 ∂(G : Measure H)) = featureVariance p Φ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have h := featureCovariance_trace b hg
  rw [hG] at h
  have he := h.unique (featureCovariance_trace b hp)
  rwa [show featureVariance (G : Measure H) id = ∫ z, ‖z‖ ^ 2 ∂(G : Measure H) by
    simp [featureVariance, hc]] at he

 
theorem second_moment_chain (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i)))
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp Φ 2 p)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H} (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ)
    (hw : Tendsto (fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)) atTop (𝓝 G)) :
    let m := fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ (n i) (x i) : Measure H)
    let u := fun i ↦ (n i : ℝ) / (a + n i + 1) * featureVariance (R.opinion (n i) (x i)) Φ
    (featureVariance p Φ ≤ liminf m atTop ∧ liminf m atTop ≤ limsup m atTop ∧
      limsup m atTop ≤ limUnder atTop u ∧ limUnder atTop u = featureVariance p Φ) ∧
    Tendsto u atTop (𝓝 (featureVariance p Φ)) ∧
    ∀ i, m i = u i - R.featureLoss Φ (n i) (x i) ∧ 0 ≤ R.featureLoss Φ (n i) (x i) := by
  intro m u
  have hu : Tendsto u atTop (𝓝 (featureVariance p Φ)) := by
    have h := ((tendsto_nat_div_add ha).comp hn).mul (tendsto_featureVariance_of_trace hi hp ht).1
    rwa [one_mul] at h
  have hl (i : ℕ) : m i = u i - R.featureLoss Φ (n i) (x i) ∧
      0 ≤ R.featureLoss Φ (n i) (x i) :=
    ⟨(R.scaledFeature_second ha _ _ hΦ (hi i)).1,
      (sq_nonneg _).trans (R.observed_transport ha _ _ hΦ (hi i)).2.1⟩
  have hmu (i : ℕ) : m i ≤ u i := (hl i).1.trans_le (sub_le_self _ (hl i).2)
  have h0 (i : ℕ) : 0 ≤ m i := integral_nonneg fun _ ↦ by positivity
  obtain ⟨K, hK⟩ := hu.bddAbove_range
  have hmK (i : ℕ) : m i ≤ K := (hmu i).trans (hK ⟨i, rfl⟩)
  have habove : IsBoundedUnder (· ≤ ·) atTop m := isBoundedUnder_of ⟨K, hmK⟩
  have hbelow : IsBoundedUnder (· ≥ ·) atTop m := isBoundedUnder_of ⟨0, h0⟩
  obtain ⟨hg, hlow⟩ := second_le_liminf_of_weak hw
    (fun i ↦ R.memLp_scaledFeatureLaw ha _ _ hΦ (hi i)) hmK
  refine ⟨⟨(second_eq_featureVariance hp hg hc hG).symm.trans_le hlow,
    liminf_le_limsup habove hbelow, ?_, hu.limUnder_eq⟩, hu, hl⟩
  rw [hu.limUnder_eq, ← hu.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall hmu) hbelow.isCoboundedUnder_le
    hu.isBoundedUnder_le



theorem second_and_loss_of_chain (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i)))
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp Φ 2 p)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H} (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ)
    (hw : Tendsto (fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)) atTop (𝓝 G)) :
    Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ (n i) (x i) : Measure H)) atTop
      (𝓝 (featureVariance p Φ)) ∧
    Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ wassersteinTwo (R.scaledFeatureLaw Φ (n i) (x i) : Measure H)
      (G : Measure H)) atTop (𝓝 0) := by
  obtain ⟨⟨h₁, _, h₃, h₄⟩, hu, hl⟩ := second_moment_chain R ha hΦ hn x hi hp ht hc hG hw
  have h0 (i : ℕ) : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ (n i) (x i) : Measure H) :=
    integral_nonneg fun _ ↦ by positivity
  obtain ⟨K, hK⟩ := hu.bddAbove_range
  have hmK (i : ℕ) :
      (∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ (n i) (x i) : Measure H)) ≤ K :=
    ((hl i).1.trans_le (sub_le_self _ (hl i).2)).trans (hK ⟨i, rfl⟩)
  have hm := tendsto_of_le_liminf_of_limsup_le h₁ (h₃.trans h₄.le)
    (isBoundedUnder_of ⟨K, hmK⟩) (isBoundedUnder_of ⟨0, h0⟩)
  refine ⟨hm, ?_, ?_⟩
  · have h := hu.sub hm
    rw [sub_self] at h
    exact h.congr fun i ↦ (congrArg (_ - ·) (hl i).1).trans (sub_sub_cancel _ _)
  · have hz (i : ℕ) : MemLp id 2 (R.scaledFeatureLaw Φ (n i) (x i) : Measure H) :=
      R.memLp_scaledFeatureLaw ha _ _ hΦ (hi i)
    obtain ⟨hg, _⟩ := second_le_liminf_of_weak hw hz hmK
    exact (tendsto_wassersteinTwo_iff_weak_second hg hz).2
      ⟨hw, (second_eq_featureVariance hp hg hc hG).symm ▸ hm⟩

end CovarianceLoss.Intervention
