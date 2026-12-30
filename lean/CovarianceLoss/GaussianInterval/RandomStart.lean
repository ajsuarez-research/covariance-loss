import CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u




theorem hasCondDistrib_start {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (H₀ : Measure H) [SFinite H₀]
    (κ : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (κ k)] (n : ℕ) :
    HasCondDistrib (fun p : H × (ℕ → E) => p.2 n) (fun p => (p.1, samplePrefix n p.2)) (κ n)
      (H₀ ⊗ₘ continuationKernel κ) := by
  have h1 : Measurable fun p : H × (ℕ → E) => (p.1, samplePrefix n p.2) :=
    measurable_fst.prodMk ((measurable_samplePrefix n).comp measurable_snd)
  have h2 : Measurable fun p : H × (ℕ → E) => ((p.1, samplePrefix n p.2), p.2 n) :=
    h1.prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨h2.aemeasurable, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have h3 : Measurable fun z => ∫⁻ y, g (z, y) ∂(κ n z) := hg.lintegral_kernel_prod_right'
  have h7 : Measurable fun p : H × (ℕ → E) => g ((p.1, samplePrefix n p.2), p.2 n) := hg.comp h2
  have h8 : Measurable fun p : H × (ℕ → E) =>
      ∫⁻ y, g ((p.1, samplePrefix n p.2), y) ∂(κ n (p.1, samplePrefix n p.2)) := h3.comp h1
  rw [lintegral_map hg h2, Measure.lintegral_compProd hg, lintegral_map h3 h1,
    Measure.lintegral_compProd h7, Measure.lintegral_compProd h8]
  refine lintegral_congr fun l => ?_
  rw [continuationKernel_apply]
  exact test_conditional (continuation_draw κ l n) hg

end CovarianceLoss.Intervention
