import CovarianceLoss.GaussianInterval.LimitLaw
import CovarianceLoss.GaussianInterval.PredictiveUpdates
























namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology

variable {Ω ι : Type*} [Fintype ι]

 
noncomputable def featureVector (f : ι → ℝ → ℝ) (ν : ProbabilityMeasure ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ∫ x, f i x ∂(ν : Measure ℝ)

 
noncomputable def distributionVector (t : ι → ℝ) (ν : ProbabilityMeasure ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (ν : Measure ℝ).real (Set.Iic (t i))

omit [Fintype ι] in
theorem distributionVector_eq (t : ι → ℝ) (ν : ProbabilityMeasure ℝ) : distributionVector t ν =
    featureVector (fun i => (Set.Iic (t i)).indicator fun _ => 1) ν := by
  unfold distributionVector featureVector
  congr 1
  funext i
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]

 
noncomputable def predictiveUpdate (Q : ℕ → Ω → ProbabilityMeasure ℝ) (s : ℝ) (k : ℕ) (ω : Ω) :
    ℝ :=
  (Q (k + 1) ω : Measure ℝ).real (Set.Iic s) - (Q k ω : Measure ℝ).real (Set.Iic s)

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
  {Q : ℕ → Ω → ProbabilityMeasure ℝ} {F : Ω → ProbabilityMeasure ℝ} {f : ι → ℝ → ℝ} {B : ℝ}
  {t : ι → ℝ} {U : Ω → Matrix ι ι ℝ}

omit [Fintype ι] in


structure UpdateConditions (μ : Measure Ω) (𝒢 : Filtration ℕ m₀)
    (Q : ℕ → Ω → ProbabilityMeasure ℝ) (t : ι → ℝ) (U : Ω → Matrix ι ι ℝ) : Prop where
  envelope : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
    (√((k : ℝ) + 1) * |predictiveUpdate Q (t i) k ω|) ∂μ ≠ ∞
  fourth_moments : ∀ i, Summable fun k : ℕ =>
    ((k : ℝ) + 1) ^ 2 * ∫ ω, predictiveUpdate Q (t i) k ω ^ 4 ∂μ
  covariance : ∀ᵐ ω ∂μ, Tendsto (fun k => predictableCovariance μ 𝒢
    (fun n ω => distributionVector t (Q n ω)) k ω) atTop (𝓝 (U ω))

variable [IsProbabilityMeasure μ]

namespace IsAdaptedCid

 
theorem martingale_featureVector (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n)) (hf : ∀ i, Measurable (f i))
    (hB : ∀ i x, |f i x| ≤ B) : Martingale (fun n ω => featureVector f (Q n ω)) 𝒢 μ :=
  martingale_toLp (M := fun i n ω => ∫ x, f i x ∂(Q n ω : Measure ℝ)) fun i =>
    h.martingale_predictive_integral hQ (hf i) (hB i)

 
theorem tendsto_eLpNorm_featureVector (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hf : ∀ i, Measurable (f i))
    (hB : ∀ i x, |f i x| ≤ B) : Integrable (fun ω => featureVector f (F ω)) μ ∧
      Tendsto (fun n => eLpNorm ((fun ω => featureVector f (Q n ω)) -
        fun ω => featureVector f (F ω)) 1 μ) atTop (𝓝 0) := by
  have h1 (i : ι) := h.tendsto_predictive_integral hQ hF (hf i) (hB i)
  exact ⟨integrable_toLp fun i => (h1 i).1, tendsto_eLpNorm_toLp
    (M := fun i n ω => ∫ x, f i x ∂(Q n ω : Measure ℝ))
    (fun i n => ((h.martingale_predictive_integral hQ (hf i) (hB i)).integrable
      n).aestronglyMeasurable) (fun i => (h1 i).1.aestronglyMeasurable) fun i => (h1 i).2.2.1⟩

end IsAdaptedCid

variable [DecidableEq ι]





theorem conditionalLimit_features (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hf : ∀ i, Measurable (f i))
    (hB : ∀ i x, |f i x| ≤ B)
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |∫ x, f i x ∂(Q (k + 1) ω : Measure ℝ) - ∫ x, f i x ∂(Q k ω : Measure ℝ)|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance (fun n ω => featureVector f (Q n ω)) n ω)
      atTop (𝓝 (U ω))) :
    VectorConditionalLimit μ (fun n => 𝒢 n)
      (fun n ω => √(n : ℝ) • (featureVector f (F ω) - featureVector f (Q n ω)))
        (randomVectorNormal U) :=
  vectorConditionalLimit_of_realizedCovariance (h.martingale_featureVector hQ hf hB)
    (h.tendsto_eLpNorm_featureVector hQ hF hf hB).1
    (h.tendsto_eLpNorm_featureVector hQ hF hf hB).2 ha hV




theorem studentizedLimit_features (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hf : ∀ i, Measurable (f i))
    (hB : ∀ i x, |f i x| ≤ B)
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |∫ x, f i x ∂(Q (k + 1) ω : Measure ℝ) - ∫ x, f i x ∂(Q k ω : Measure ℝ)|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance (fun n ω => featureVector f (Q n ω)) n ω)
      atTop (𝓝 (U ω))) {κ : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hκ : ∀ n, IsVectorCondLaw μ (𝒢 n) (fun ω => √(n : ℝ) •
      whitening (realizedCovariance (fun n ω => featureVector f (Q n ω)) n ω)
        (featureVector f (F ω) - featureVector f (Q n ω))) (κ n)) :
    ∀ᵐ ω ∂μ, (U ω).PosDef → Tendsto (fun n => κ n ω) atTop
      (𝓝 ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩) :=
  ae_tendsto_studentized_of_posDef (h.martingale_featureVector hQ hf hB)
    (h.tendsto_eLpNorm_featureVector hQ hF hf hB).1
    (h.tendsto_eLpNorm_featureVector hQ hF hf hB).2 ha hV hκ

section Printed

omit [DecidableEq ι] in


theorem distributionVector_facts (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hU : UpdateConditions μ 𝒢 Q t U) :
    Martingale (fun n ω => distributionVector t (Q n ω)) 𝒢 μ ∧
      Integrable (fun ω => distributionVector t (F ω)) μ ∧
      Tendsto (fun n => eLpNorm ((fun ω => distributionVector t (Q n ω)) -
        fun ω => distributionVector t (F ω)) 1 μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n =>
        realizedCovariance (fun n ω => distributionVector t (Q n ω)) n ω) atTop (𝓝 (U ω)) := by
  have hf (i : ι) : Measurable ((Set.Iic (t i)).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hB (i : ι) (x : ℝ) : |(Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ Set.Iic (t i) <;> simp [hx]
  have h1 := h.martingale_featureVector hQ hf hB
  obtain ⟨h2, h3⟩ := h.tendsto_eLpNorm_featureVector hQ hF hf hB
  simp only [← distributionVector_eq] at h1 h2 h3
  refine ⟨h1, h2, h3, ae_tendsto_realizedCovariance h1.stronglyAdapted (fun k i => ?_)
    hU.fourth_moments hU.covariance⟩
  have hc : Continuous fun x : EuclideanSpace ℝ ι => x i := by fun_prop
  refine MemLp.of_bound ((hc.comp_aestronglyMeasurable
    (h1.integrable (k + 1)).aestronglyMeasurable).sub
      (hc.comp_aestronglyMeasurable (h1.integrable k).aestronglyMeasurable)) 1
        (ae_of_all _ fun ω => ?_)
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one




theorem conditionalLimit_distribution (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hU : UpdateConditions μ 𝒢 Q t U) :
    VectorConditionalLimit μ (fun n => 𝒢 n)
      (fun n ω => √(n : ℝ) • (distributionVector t (F ω) - distributionVector t (Q n ω)))
        (randomVectorNormal U) := by
  obtain ⟨h1, h2, h3, h4⟩ := distributionVector_facts h hQ hF hU
  exact vectorConditionalLimit_of_realizedCovariance h1 h2 h3 hU.envelope h4






theorem studentizedLimit_distribution (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hU : UpdateConditions μ 𝒢 Q t U)
    (hpos : ∀ᵐ ω ∂μ, (U ω).PosDef) :
    (∀ᵐ ω ∂μ, Tendsto (fun n =>
        realizedCovariance (fun n ω => distributionVector t (Q n ω)) n ω) atTop (𝓝 (U ω))) ∧
      VectorConditionalLimit μ (fun n => 𝒢 n)
        (fun n ω => √(n : ℝ) •
          whitening (realizedCovariance (fun n ω => distributionVector t (Q n ω)) n ω)
            (distributionVector t (F ω) - distributionVector t (Q n ω)))
        fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := distributionVector_facts h hQ hF hU
  exact ⟨h4, vectorConditionalLimit_studentized h1 h2 h3 hU.envelope h4 hpos⟩

end Printed

end CovarianceLoss.GaussianInterval
