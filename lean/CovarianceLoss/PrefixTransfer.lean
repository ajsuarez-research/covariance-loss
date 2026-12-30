import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.ExternalProbability

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

theorem VanishesUnder.law_criterion {Ω : Type*} [MeasurableSpace Ω] {S : Measure Ω}
    {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [Nonempty H]
    {A : ℕ → Ω → ℝ≥0∞} (ha : VanishesUnder S A)
    {Z : ℕ → Ω → ProbabilityMeasure H} {G : ProbabilityMeasure H} {D : ℕ → Ω → ℝ}
    (h : ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ ω : ℕ → Ω,
      Tendsto (fun i ↦ A (n i) (ω i)) atTop (𝓝 0) →
      (Tendsto (fun i ↦ Z (n i) (ω i)) atTop (𝓝 G) ↔
        Tendsto (fun i ↦ D (n i) (ω i)) atTop (𝓝 0)) ∧
      (Tendsto (fun i ↦ wassersteinTwo (Z (n i) (ω i) : Measure H) (G : Measure H))
        atTop (𝓝 0) ↔ Tendsto (fun i ↦ D (n i) (ω i)) atTop (𝓝 0))) :
    (VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) ∧
    (VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S D atTop 0) := by
  rw [← vanishesUnder_enorm]
  have h₁ : VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) →
      VanishesUnder S (fun n ω ↦ ‖D n ω‖ₑ) := by
    intro hb
    refine ha.transfer hb fun n hn ω ht ht' ↦ tendsto_zero_iff_eNorm_tendsto_zero.mp ?_
    exact (h n hn ω ht).1.mp (tendsto_weak_of_boundedLipschitz ht')
  have h₂ : VanishesUnder S (fun n ω ↦ ‖D n ω‖ₑ) →
      VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) := by
    intro hd
    refine ha.transfer hd fun n hn ω ht ht' ↦ (h n hn ω ht).2.mpr ?_
    exact tendsto_zero_iff_eNorm_tendsto_zero.mpr ht'
  have h₃ : VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) →
      VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) := by
    intro hw ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hw ε hε)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦
        le_trans hω (boundedLipschitz_le_wassersteinTwo _ _)
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₁ ∘ h₃, h₂⟩⟩

end CovarianceLoss.GaussianInterval
