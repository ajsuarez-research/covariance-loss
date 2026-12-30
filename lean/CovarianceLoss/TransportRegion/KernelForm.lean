import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Independence.Conditional















open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

variable {Ω 𝒯 𝒮 𝒰 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒰] [StandardBorelSpace 𝒰] [Nonempty 𝒰] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Ω → 𝒯} {S : Ω → 𝒮} {U : Ω → 𝒰} {π : 𝒯 → 𝒮}




theorem hasCondDistrib_comap_of_condIndepFun (hT : Measurable T) (hS : Measurable S)
    (hU : Measurable U) (hπ : Measurable π) (hST : ∀ ω, S ω = π (T ω))
    (h : T ⟂ᵢ[S, hS; μ] U) :
    HasCondDistrib U T ((condDistrib U S μ).comap π hπ) μ := by
  have h1 := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hU hT hS).1 h
  have h2 : HasCondDistrib U (fun ω ↦ (S ω, T ω)) ((condDistrib U S μ).prodMkRight 𝒯) μ :=
    (hasCondDistrib_iff_condDistrib_ae_eq (hS.prodMk hT).aemeasurable hU.aemeasurable).2 h1
  have h3 : HasCondDistrib U (fun ω ↦ (S ω, T ω))
      (((condDistrib U S μ).comap π hπ).comap Prod.snd measurable_snd : Kernel (𝒮 × 𝒯) 𝒰) μ := by
    refine ⟨h2.aemeasurable, h2.map_eq.trans (Measure.ext fun s hs ↦ ?_)⟩
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hS.prodMk hT),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hS.prodMk hT)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [Kernel.prodMkRight_apply, Kernel.comap_apply, hST ω]
  exact h3.comp_right

end CovarianceLoss.TransportRegion
