import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod









namespace CovarianceLoss.NormalCompletion

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} {m m₁ : MeasurableSpace α} {n m₂ : MeasurableSpace β}

 
theorem prod_mono (hm : m ≤ m₁) (hn : n ≤ m₂) : m.prod n ≤ m₁.prod m₂ :=
  MeasurableSpace.prod_mono hm hn

variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : α → ℝ} {g : β → ℝ}

 
theorem condExp_prod_mul (hm : m ≤ m₁) (hn : n ≤ m₂) (hf : Integrable f μ) (hg : Integrable g ν) :
    (μ.prod ν)[fun p => f p.1 * g p.2 | m.prod n] =ᵐ[μ.prod ν]
      fun p => (μ[f | m]) p.1 * (ν[g | n]) p.2 := by
  have hle := prod_mono hm hn
  have hF : Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := hf.mul_prod hg
  have hG : Integrable (fun p : α × β => (μ[f | m]) p.1 * (ν[g | n]) p.2) (μ.prod ν) :=
    integrable_condExp.mul_prod integrable_condExp
  have htot : ∫ p, (μ[f | m]) p.1 * (ν[g | n]) p.2 ∂(μ.prod ν) =
      ∫ p, f p.1 * g p.2 ∂(μ.prod ν) := by
    rw [integral_prod_mul, integral_prod_mul, integral_condExp hm, integral_condExp hn]
  have hset : ∀ s, MeasurableSet[m.prod n] s →
      ∫ p in s, (μ[f | m]) p.1 * (ν[g | n]) p.2 ∂(μ.prod ν) =
        ∫ p in s, f p.1 * g p.2 ∂(μ.prod ν) := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (@generateFrom_prod α β m n).symm (@isPiSystem_prod α β m n) with
    | empty => simp
    | basic t ht =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ht
      rw [setIntegral_prod_mul, setIntegral_prod_mul, setIntegral_condExp hm hf hA,
        setIntegral_condExp hn hg hB]
    | compl t ht ih =>
      rw [setIntegral_compl (hle t ht) hG, setIntegral_compl (hle t ht) hF, ih, htot]
    | iUnion t hd ht ih =>
      rw [integral_iUnion (fun i => hle _ (ht i)) hd hG.integrableOn,
        integral_iUnion (fun i => hle _ (ht i)) hd hF.integrableOn]
      exact tsum_congr ih
  have hmeas : StronglyMeasurable[m.prod n]
      fun p : α × β => (μ[f | m]) p.1 * (ν[g | n]) p.2 :=
    (stronglyMeasurable_condExp.comp_measurable (@measurable_fst α β m n)).mul
      (stronglyMeasurable_condExp.comp_measurable (@measurable_snd α β m n))
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle hF (fun s _ _ => hG.integrableOn)
    (fun s hs _ => hset s hs) hmeas.aestronglyMeasurable).symm

end CovarianceLoss.NormalCompletion
