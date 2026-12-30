import CovarianceLoss.ExternalSubsequence

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

variable {Ω H : Type*} [MeasurableSpace Ω] {S : Measure Ω} [IsFiniteMeasure S]
    [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem simultaneous_law_subsequence {T D W : ℕ → Ω → ℝ≥0∞}
    {Z : ℕ → Ω → ProbabilityMeasure H} {L : ℕ → Ω → ℝ} {G : ProbabilityMeasure H}
    (ht : VanishesUnder S T) (hz : ∀ n, Measurable (Z n))
    (hd : ∀ n, Measurable (D n)) (hw : ∀ n, Measurable (W n))
    (hl : ∀ n, AEStronglyMeasurable (L n) S)
    (det : ∀ n : ℕ → ℕ, StrictMono n → ∀ ω, Tendsto (fun i => T (n i) ω) atTop (𝓝 0) →
      let r := Tendsto (fun i => L (n i) ω) atTop (𝓝 0)
      (Tendsto (fun i => Z (n i) ω) atTop (𝓝 G) ↔ r) ∧
      (Tendsto (fun i => D (n i) ω) atTop (𝓝 0) ↔ r) ∧
      (Tendsto (fun i => W (n i) ω) atTop (𝓝 0) ↔ r)) :
    let J := ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S,
      Tendsto (fun i => T (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => Z (φ (ψ i)) ω) atTop (𝓝 G) ∧
      Tendsto (fun i => D (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => W (φ (ψ i)) ω) atTop (𝓝 0) ∧
      Tendsto (fun i => L (φ (ψ i)) ω) atTop (𝓝 0)
    ((∀ U ∈ 𝓝 G, Tendsto (fun n => S {ω | Z n ω ∉ U}) atTop (𝓝 0)) ↔ J) ∧
      (VanishesUnder S D ↔ J) ∧ (VanishesUnder S W ↔ J) ∧ (TendstoInMeasure S L atTop 0 ↔ J) := by
  intro J
  let A (n : ℕ → ℕ) (ω : Ω) := Tendsto (fun i => T (n i) ω) atTop (𝓝 0)
  let B₀ (n : ℕ → ℕ) (ω : Ω) := Tendsto (fun i => Z (n i) ω) atTop (𝓝 G)
  let B₁ (n : ℕ → ℕ) (ω : Ω) := Tendsto (fun i => D (n i) ω) atTop (𝓝 0)
  let B₂ (n : ℕ → ℕ) (ω : Ω) := Tendsto (fun i => W (n i) ω) atTop (𝓝 0)
  let B₃ (n : ℕ → ℕ) (ω : Ω) := Tendsto (fun i => L (n i) ω) atTop (𝓝 0)
  let all := fun n ω => A n ω ∧ B₀ n ω ∧ B₁ n ω ∧ B₂ n ω ∧ B₃ n ω
  have iffJ (F : (ℕ → ℕ) → Ω → Prop)
      (hF : ∀ n, StrictMono n → ∀ ω, A n ω → (F n ω ↔ B₃ n ω)) :
      (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂S, F (φ ∘ ψ) ω) ↔ J := by
    constructor
    · intro h
      refine ht.subseq_ae_imp (p := F) (q := all) h fun n hn ω hA hf => ?_
      have h₃ := (hF n hn ω hA).mp hf
      obtain ⟨h₀, h₁, h₂⟩ := det n hn ω hA
      exact ⟨hA, h₀.mpr h₃, h₁.mpr h₃, h₂.mpr h₃, h₃⟩
    · intro h φ hφ
      obtain ⟨ψ, hψ, hf⟩ := h φ hφ
      refine ⟨ψ, hψ, ?_⟩
      filter_upwards [hf] with ω hω
      exact (hF _ (hφ.comp hψ) ω hω.1).mpr hω.2.2.2.2
  exact ⟨(weak_in_probability_iff_subseq_ae hz).trans (iffJ B₀ (fun n hn ω h => (det n hn ω h).1)),
    (vanishesUnder_iff_subseq_ae hd).trans (iffJ B₁ (fun n hn ω h => (det n hn ω h).2.1)),
    (vanishesUnder_iff_subseq_ae hw).trans (iffJ B₂ (fun n hn ω h => (det n hn ω h).2.2)),
    (exists_seq_tendstoInMeasure_atTop_iff hl).trans (iffJ B₃ (fun _ _ _ _ => Iff.rfl))⟩

end CovarianceLoss.GaussianInterval
