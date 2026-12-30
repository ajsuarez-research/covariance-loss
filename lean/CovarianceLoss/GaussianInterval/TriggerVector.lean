import CovarianceLoss.GaussianInterval.CountableIdentity
import CovarianceLoss.GaussianInterval.FeatureImages
import CovarianceLoss.GaussianInterval.TriggerCoverage













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {a B : ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

 
theorem integral_norm_sq_of_featureCovariance {G : Measure H} [IsGaussian G]
    (h0 : ∫ z, z ∂G = 0) (hi : MemLp Φ 2 P)
    (hG : featureCovariance G id = featureCovariance P Φ) :
    ∫ z, ‖z‖ ^ 2 ∂G = featureVariance P Φ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_orthonormal b.orthonormal
  have h1 := featureCovariance_trace (q := G) b IsGaussian.memLp_two_id
  rw [hG] at h1
  have h2 := h1.unique (featureCovariance_trace b hi)
  rw [← h2, featureVariance]
  simp only [id]
  rw [h0, norm_zero]
  ring

 
theorem integral_id_betaMeasure {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ u, u ∂(betaMeasure s t) = s / (s + t) := by
  have h := integral_pow_betaMeasure hs ht 1
  simpa using h

namespace HarmonicRule

variable [StandardBorelSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include hΦ hB



theorem ae_tendsto_traceNorm_urn :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) Φ -
        featureCovariance P Φ)) atTop (𝓝 0) := by
  refine (identityMixture Q₀ ha).ae_tendsto_traceNorm (m := fun _ => 0) ha.le (fun n x => ?_)
    (by simp) hΦ hB
  simp [Mixture.used, identityMixture]

variable {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ} (hk : 0 < k)
  (hPA : P A = 0)

include hk hPA

 
theorem ae_tendsto_traceNorm_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance ((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) Φ -
        featureCovariance P Φ)) atTop (𝓝 0) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_traceNorm_urn (P := P) Q₀ ha hΦ hB] with ω hω h
  refine h.congr fun n => ?_
  rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt hk)]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem ae_tendsto_centering_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n • (∫ y, Φ y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA] with ω hω
  refine (tendsto_smul_integral_sub_empiricalMean Q₀ ha hΦ hB ω).congr fun n => ?_
  rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt hk)]

variable {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]
  (h0 : ∫ z, z ∂(G : Measure H) = 0)
  (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ)

include h0 hG

 
theorem tendstoInDistribution_triggerRule :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, Φ y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop
        id (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) := by
  refine tendstoInDistribution_opinion_of_centering _ hΦ (memLp_two_of_norm_le hΦ hB P)
    (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_tendsto_centering_triggerRule Q₀ ha hΦ hB hA hk hPA)) h0 hG
  exact (((hΦ.integral_kernel (κ := (triggerRule Q₀ ha hA k).opinion n)).comp_measurable
    (measurable_samplePrefix n)).sub ((Intervention.stronglyMeasurable_empiricalMean hΦ
      n).comp_measurable (measurable_samplePrefix n))).const_smul _ |>.aestronglyMeasurable

variable [Nonempty E] (hη : 0 < a * Q₀.real A)

include hη

omit hk hPA in




theorem tendsto_scaledFeatureLaw_triggerRule {i : ℕ} (hik : i < k) {κ η : ℝ} (hκ' : κ = k - i)
    (hη' : η = a * Q₀.real A + i) [IsProbabilityMeasure (betaMeasure κ η)] {x : ∀ n, Fin n → E}
    (hx : ∀ᶠ n in atTop, hitCount A (x n) = i)
    (hC : Tendsto (fun n => traceNorm (featureCovariance
      ((triggerRule Q₀ ha hA k).opinion n (x n)) Φ - featureCovariance P Φ)) atTop (𝓝 0)) :
    Tendsto (fun n => (triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n (x n)) atTop
        (𝓝 (vectorMixture (betaMeasure κ η) (G : Measure H)).toProbabilityMeasure) ∧
      Tendsto (fun n => wassersteinTwo
        ((triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n (x n) : Measure H)
          (vectorMixture (betaMeasure κ η) (G : Measure H))) atTop (𝓝 0) ∧
      Tendsto (fun n => (triggerRule Q₀ ha hA k).featureLoss Φ n (x n)) atTop
        (𝓝 (η / (κ + η) * featureVariance P Φ)) := by
  have hκ0 : 0 < κ := by
    have h1 : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  have hη0 : 0 < η := by
    rw [hη']
    positivity
  have hi (q : Measure E) [IsProbabilityMeasure q] := memLp_two_of_norm_le hΦ hB q
  have hproj (t : H) : Tendsto (fun n => ((triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n
      (x n)).map fun z => ⟪t, z⟫) atTop (𝓝 ((vectorMixture (betaMeasure κ η)
        (G : Measure H)).toProbabilityMeasure.map fun z => ⟪t, z⟫)) := by
    have hf : Measurable fun y => ⟪t, Φ y⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
    have hfB := abs_inner_le_of_norm_le hB t
    have hvar (q : Measure E) [IsProbabilityMeasure q] :
        featureVariance q (fun y => ⟪t, Φ y⟫) = Var[fun y => ⟪t, Φ y⟫; q] :=
      featureVariance_eq_variance (memLp_two_of_abs_le hf hfB)
    have hV := (tendsto_featureVariance_of_trace (fun n => hi _) (hi P) hC).2 t
    simp only [hvar] at hV
    have hmk := (triggerRule Q₀ ha hA k).isMarkovKernel_terminalLaw hf
    have := isProbabilityMeasure_triggerLaw hκ0 hη0 Var[fun y => ⟪t, Φ y⟫; P].toNNReal
    have h1 := tendsto_centredErrorLaw_triggerRule' Q₀ ha hA hf hfB hη (i := i)
      (l := atTop.map fun n => (⟨n, x n⟩ : Σ n, Fin n → E))
      (v := Var[fun y => ⟪t, Φ y⟫; P].toNNReal) hκ' hη'
      (tendsto_map'_iff.2 tendsto_id) hik (eventually_map.2 hx)
      (tendsto_map'_iff.2 (by rwa [Real.coe_toNNReal _ (variance_nonneg _ P)]))
    have h2 := tendsto_map'_iff.1 h1
    have h3 : (triggerLaw κ η Var[fun y => ⟪t, Φ y⟫; P].toNNReal).toProbabilityMeasure =
        (vectorMixture (betaMeasure κ η) (G : Measure H)).toProbabilityMeasure.map
          fun z => ⟪t, z⟫ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure, map_inner_vectorMixture,
        inner_feature_gaussian (hi P) h0 hG, hvar, triggerLaw]
    rw [← h3]
    refine h2.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (map_inner_scaledFeatureLaw ha hΦ hB t n _).symm
  obtain ⟨h1, h2, h3⟩ :=
    (triggerRule Q₀ ha hA k).tendsto_scaledFeatureLaw_of_projections ha hΦ hB hC hproj
  refine ⟨h1, h2, ?_⟩
  have h4 : featureVariance P Φ - ∫ z, ‖z‖ ^ 2 ∂((vectorMixture (betaMeasure κ η)
      (G : Measure H)).toProbabilityMeasure : Measure H) = η / (κ + η) * featureVariance P Φ := by
    rw [Measure.coe_toProbabilityMeasure, integral_norm_sq_vectorMixture _
      (ae_betaMeasure_nonneg _ _), integral_id_betaMeasure hκ0 hη0,
      integral_norm_sq_of_featureCovariance h0 (hi P) hG]
    have h5 : κ + η ≠ 0 := by positivity
    field_simp
    ring
  rwa [h4] at h3





theorem ae_tendsto_scaledFeatureLaw_triggerRule
    [IsProbabilityMeasure (betaMeasure k (a * Q₀.real A))] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => (triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n (samplePrefix n ω)) atTop
        (𝓝 (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)).toProbabilityMeasure) ∧
      Tendsto (fun n => wassersteinTwo
        ((triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)
          (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H))) atTop (𝓝 0) ∧
      Tendsto (fun n => (triggerRule Q₀ ha hA k).featureLoss Φ n (samplePrefix n ω)) atTop
        (𝓝 (a * Q₀.real A / (k + a * Q₀.real A) * featureVariance P Φ)) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_traceNorm_triggerRule (P := P) Q₀ ha hΦ hB hA hk hPA] with ω hω hC
  exact tendsto_scaledFeatureLaw_triggerRule Q₀ ha hΦ hB hA h0 hG hη (i := 0) hk (by simp)
    (by simp) (Eventually.of_forall hω) hC




theorem tendsto_credibleBall_triggerRule (hC : featureCovariance P Φ ≠ 0) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * (triggerRule Q₀ ha hA k).credibleRadius Φ α n (samplePrefix n ω))
        atTop (fun _ => normQuantile
          (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, Φ y ∂P ∈
        (triggerRule Q₀ ha hA k).credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (ENNReal.ofReal (normCDF (G : Measure H) (normQuantile
          (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)) α)))) ∧
      normCDF (G : Measure H) (normQuantile
        (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)) α) < 1 - α := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := isProbabilityMeasureBeta hk0 hη
  have hβ : ∀ᵐ u ∂(betaMeasure k (a * Q₀.real A)), 0 < u ∧ u < 1 :=
    Dirichlet.beta_open_interval _ _
  have hγ0 := ne_dirac_of_featureCovariance_ne_zero hG hC
  obtain ⟨h1, h2⟩ := (triggerRule Q₀ ha hA k).tendsto_credibleBall_of_ae_tendsto hΦ h0 hγ0 hα
    (ν := (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)).toProbabilityMeasure)
    (continuousAt_lawQuantile_vectorMixture hβ h0 hγ0 hα)
    ((ae_tendsto_scaledFeatureLaw_triggerRule Q₀ ha hΦ hB hA hk hPA h0 hG hη).mono fun _ h => h.1)
    (tendstoInDistribution_triggerRule Q₀ ha hΦ hB hA hk hPA h0 hG)
  exact ⟨h1, h2, normCDF_normQuantile_vectorMixture_lt hβ h0 hγ0 hα⟩

end HarmonicRule










theorem general_null_trigger {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a) {A : Set E}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hQA : 0 < Q₀.real A) {k : ℕ} (hk : 0 < k)
    (P : Measure E) [IsProbabilityMeasure P] (hPA : P A = 0) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Φ : E → H} {B : ℝ} (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ ∫ z, z ∂(G : Measure H) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => wassersteinTwo ((HarmonicRule.triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n
          (samplePrefix n ω) : Measure H)
            (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H))) atTop (𝓝 0) ∧
        Tendsto (fun n => (HarmonicRule.triggerRule Q₀ ha hA k).featureLoss Φ n (samplePrefix n ω))
          atTop (𝓝 (a * Q₀.real A / (k + a * Q₀.real A) * featureVariance P Φ))) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        (featureCovariance P Φ ≠ 0 →
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, Φ y ∂P ∈
            (HarmonicRule.triggerRule Q₀ ha hA k).credibleBall Φ α n (samplePrefix n ω)}) atTop
            (𝓝 (ENNReal.ofReal (normCDF (G : Measure H) (normQuantile
              (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)) α)))) ∧
          normCDF (G : Measure H) (normQuantile
            (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H)) α) < 1 - α) ∧
        ∀ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ → ∃ c : ℝ, (0 < c ∧
            (triggerLaw k (a * Q₀.real A) 1).real (Iic c) = 1 - α / 2) ∧
          (∀ c' : ℝ, (triggerLaw k (a * Q₀.real A) 1).real (Iic c') = 1 - α / 2 → c' = c) ∧
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
            equalTailed ((HarmonicRule.triggerRule Q₀ ha hA k).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n
              (samplePrefix n ω)) α}) atTop (𝓝 (ENNReal.ofReal (2 * stdCDF c - 1))) ∧
          2 * stdCDF c - 1 < 1 - α := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hη : 0 < a * Q₀.real A := mul_pos ha hQA
  have hp := isProbabilityMeasureBeta hk0 hη
  have hβ : ∀ᵐ u ∂(betaMeasure k (a * Q₀.real A)), 0 < u ∧ u < 1 :=
    Dirichlet.beta_open_interval _ _
  have hi := memLp_two_of_norm_le hΦ hB P
  obtain ⟨G, hg, h0, hG, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  refine ⟨G, hg, h0, hG, (HarmonicRule.ae_tendsto_scaledFeatureLaw_triggerRule Q₀ ha hΦ hB hA hk
    hPA h0 hG hη).mono fun _ h => h.2, fun α hα => ⟨fun hC =>
      (HarmonicRule.tendsto_credibleBall_triggerRule Q₀ ha hΦ hB hA hk hPA h0 hG hη hC hα).2,
        fun ℓ hℓ => ?_⟩⟩
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hfB := abs_inner_le_of_norm_le hB ℓ
  have hv : 0 < Var[fun y => ⟪ℓ, Φ y⟫; P] := by
    rw [← featureVariance_eq_variance (memLp_two_of_abs_le hf hfB), ← featureCovariance_diagonal hi,
      real_inner_comm]
    exact hℓ
  obtain ⟨c, hc, huniq⟩ := existsUnique_rootMixture_cutoff hβ hα
  refine ⟨c, hc, fun c' hc' => huniq c' ⟨rootMixture_cutoff_pos hβ hα hc', hc'⟩, ?_⟩
  have h1 := HarmonicRule.tendsto_coverage_triggerRule Q₀ ha hA hk hPA hf hfB hη hv hα hc.2
  rwa [integral_inner (hi.integrable one_le_two)] at h1

end CovarianceLoss.GaussianInterval
