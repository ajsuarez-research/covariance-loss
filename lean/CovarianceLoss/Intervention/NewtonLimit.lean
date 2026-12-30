import CovarianceLoss.Intervention.NewtonVariance
import CovarianceLoss.Intervention.WorkingLimit
import CovarianceLoss.KernelVariance















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal

universe u

section Variance

variable {X : Type*} {Θ E : Type u} [MeasurableSpace X] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  [Nonempty Θ] [MeasurableSpace E] [StandardBorelSpace E] (F : Kernel Θ E) [IsMarkovKernel F]
  (H : Kernel X Θ) [IsMarkovKernel H]

 
noncomputable def mixtureVariance (f : E → ℝ) (x : X) : ℝ :=
  Var[fun y => ∫ z, f z ∂(secondKernel F H (x, y)); (F ∘ₖ H) x]

variable {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)

include hf hB in
 
theorem integral_secondKernel (q : X × E) :
    ∫ z, f z ∂(secondKernel F H q) = ∫ θ, ∫ z, f z ∂(F θ) ∂(posteriorKernel F H q) := by
  rw [secondKernel]
  exact Kernel.integral_comp (integrable_of_abs_le hf hB)

include hf hB in
 
theorem mixtureVariance_eq (x : X) :
    mixtureVariance F H f x = posteriorVariance F H (fun θ => ∫ z, f z ∂(F θ)) x := by
  simp only [mixtureVariance, posteriorVariance, integral_secondKernel F H hf hB]

include hf hB in
 
theorem mixtureVariance_le (x : X) : mixtureVariance F H f x ≤ Var[f; (F ∘ₖ H) x] := by
  have h1 : (secondKernel F H).sectR x ∘ₘ (F ∘ₖ H) x = (F ∘ₖ H) x := by
    rw [Kernel.comp_apply]
    exact secondKernel_invariant F H x
  have h2 : MemLp f 2 ((F ∘ₖ H) x) := memLp_two_of_abs_le hf hB
  obtain ⟨h3, -, h4, h5, -⟩ := invariant_variance h1 h2
  rw [mixtureVariance, ← featureVariance_eq_variance h2]
  refine (featureVariance_eq_variance h3).symm.le.trans ?_
  linarith

end Variance

section Limit

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ} {f : E → ℝ} {B : ℝ}



theorem ae_tendsto_smoothedVariance_newtonRule (ha : 0 ≤ a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha).workingLaw, Tendsto
      (fun n => smoothedVariance (newtonRule F H₀ ha) f n (samplePrefix n ω)) atTop
      (𝓝 (mixtureVariance F (newtonLimit F H₀ ha) f ω)) := by
  filter_upwards [ae_tendsto_posteriorVariance (F := F) (H₀ := H₀) (ha := ha)
    (hf.stronglyMeasurable.integral_kernel (κ := F)).measurable
      fun θ => abs_integral_le_of_abs_le hB] with ω hω
  rw [mixtureVariance_eq F _ hf hB]
  exact hω.congr fun n =>
    (mixtureVariance_eq F (newtonMixing F H₀ ha n) hf hB (samplePrefix n ω)).symm




theorem newton_conditional_limit (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((newtonRule F H₀ ha.le).terminalLaw f) n (samplePrefix n ω))
      (gaussianReal 0 (mixtureVariance F (newtonLimit F H₀ ha.le) f ω).toNNReal)) atTop (𝓝 0) :=
  ae_tendsto_wassersteinTwo_centredErrorLaw _ ha hf hB
    (ae_tendsto_smoothedVariance_newtonRule F H₀ ha.le hf hB)

end Limit

end CovarianceLoss.Intervention
