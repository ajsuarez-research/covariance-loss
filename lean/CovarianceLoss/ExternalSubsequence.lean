import CovarianceLoss.ExternalGaussian
import CovarianceLoss.WeakMeasurability

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {Ω : Type*} [MeasurableSpace Ω] {S : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}

theorem vanishesUnder_iff_edist :
    letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
    VanishesUnder S X ↔ TendstoInMeasure S X atTop 0 := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := ENNReal.nhds_zero_basis.mem_iff.mp (Metric.eball_mem_nhds 0 hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
    change ε ≤ edist (X n ω) (0 : ℝ≥0∞) at hω
    change δ ≤ X n ω
    exact le_of_not_gt fun hlt => hω.not_gt (Metric.mem_eball.mp (hd (mem_Iio.mpr hlt)))
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := EMetric.mem_nhds_iff.mp (Iio_mem_nhds hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
    change ε ≤ X n ω at hω
    change δ ≤ edist (X n ω) (0 : ℝ≥0∞)
    exact le_of_not_gt fun hlt => hω.not_gt (mem_Iio.mp (hd (Metric.mem_eball.mpr hlt)))

theorem VanishesUnder.exists_subseq_ae (h : VanishesUnder S X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂S, Tendsto (fun i => X (φ (ψ i)) ω) atTop (𝓝 0) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
  exact ((vanishesUnder_iff_edist.mp h).comp hφ.tendsto_atTop).exists_seq_tendsto_ae

theorem vanishesUnder_iff_subseq_ae [IsFiniteMeasure S] (hm : ∀ n, Measurable (X n)) :
    VanishesUnder S X ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂S, Tendsto (fun i => X (φ (ψ i)) ω) atTop (𝓝 0) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
  exact vanishesUnder_iff_edist.trans
    (exists_seq_tendstoInMeasure_atTop_iff fun n => (hm n).aestronglyMeasurable)

theorem VanishesUnder.pair_subseq_ae {Y : ℕ → Ω → ℝ≥0∞} (hx : VanishesUnder S X)
    (hy : VanishesUnder S Y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S,
      Tendsto (fun i => X (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => Y (φ (ψ i)) ω) atTop (𝓝 0) := by
  obtain ⟨a, ha, hx⟩ := hx.exists_subseq_ae hφ
  obtain ⟨b, hb, hy⟩ := hy.exists_subseq_ae (hφ.comp ha)
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [hx, hy] with ω h₁ h₂
  exact ⟨h₁.comp hb.tendsto_atTop, h₂⟩

theorem weak_in_probability_iff_subseq_ae [IsFiniteMeasure S]
    {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : ℕ → Ω → ProbabilityMeasure H} {G : ProbabilityMeasure H}
    (hm : ∀ n, Measurable (P n)) :
    (∀ U ∈ 𝓝 G, Tendsto (fun n => S {ω | P n ω ∉ U}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ᵐ ω ∂S, Tendsto (fun i => P (φ (ψ i)) ω) atTop (𝓝 G) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure H)
  let D (n : ℕ) (ω : Ω) := edist (P n ω) G
  have hd (n : ℕ) : Measurable (D n) :=
    measurable_weak_pair (hm n) (measurable_const (a := G)) continuous_edist.lowerSemicontinuous
  have he : (∀ U ∈ 𝓝 G, Tendsto (fun n => S {ω | P n ω ∉ U}) atTop (𝓝 0)) ↔
      VanishesUnder S D := by
    constructor
    · intro h ε hε
      simpa only [Metric.mem_eball, not_lt, D] using h _ (Metric.eball_mem_nhds G hε)
    · intro h U hU
      obtain ⟨ε, hε, he⟩ := EMetric.mem_nhds_iff.mp hU
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
        (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
      change ε ≤ edist (P n ω) G
      exact le_of_not_gt fun hlt => hω (he (Metric.mem_eball.mpr hlt))
  rw [he, vanishesUnder_iff_subseq_ae hd]
  have ht (φ ψ : ℕ → ℕ) (ω : Ω) :
      Tendsto (fun i => D (φ (ψ i)) ω) atTop (𝓝 0) ↔
        Tendsto (fun i => P (φ (ψ i)) ω) atTop (𝓝 G) := by
    rw [EMetric.tendsto_nhds (a := G), ENNReal.nhds_zero_basis.tendsto_right_iff]
    rfl
  simp_rw [ht]

theorem VanishesUnder.subseq_ae_imp (h : VanishesUnder S X)
    {p q : (ℕ → ℕ) → Ω → Prop}
    (hp : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S, p (φ ∘ ψ) ω)
    (hi : ∀ n : ℕ → ℕ, StrictMono n → ∀ ω,
      Tendsto (fun i => X (n i) ω) atTop (𝓝 0) → p n ω → q n ω) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S, q (φ ∘ ψ) ω := by
  intro φ hφ
  obtain ⟨a, ha, ht⟩ := h.exists_subseq_ae hφ
  obtain ⟨b, hb, hu⟩ := hp _ (hφ.comp ha)
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [ht, hu] with ω h₁ h₂
  exact hi _ (hφ.comp (ha.comp hb)) ω (h₁.comp hb.tendsto_atTop) h₂

end CovarianceLoss.GaussianInterval
