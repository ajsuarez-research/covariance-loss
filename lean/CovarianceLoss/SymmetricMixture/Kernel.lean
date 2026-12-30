import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.WithDensity





















namespace CovarianceLoss.SymmetricMixture

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {S : Type u} [MeasurableSpace S] {τ : Measure S} {f : S → S → ℝ} {α β : Kernel S S}
  {C : ℝ}

 
noncomputable def mixtureValue (τ : Measure S) (f : S → S → ℝ) (α : Kernel S S) (x : S)
    (B : Set S) : ℝ :=
  ∫ z, (α z).real B * f x z ∂τ + (α x).real B * ∫ z, (1 - f x z) ∂τ

 
def IsMixture (β : Kernel S S) (τ : Measure S) (f : S → S → ℝ) (α : Kernel S S) : Prop :=
  ∀ (x : S) ⦃B : Set S⦄, MeasurableSet B → (β x).real B = mixtureValue τ f α x B

theorem integrable_weight [IsFiniteMeasure τ] (hf : Measurable (Function.uncurry f))
    (h0 : ∀ x z, 0 ≤ f x z) (hC : ∀ x z, f x z ≤ C) (x : S) : Integrable (f x) τ :=
  Integrable.of_bound (Measurable.of_uncurry_left hf).aestronglyMeasurable C
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (h0 x z)).trans_le (hC x z)))

theorem integrable_uncurry_weight {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable (Function.uncurry f)) (h0 : ∀ x z, 0 ≤ f x z) (hC : ∀ x z, f x z ≤ C) :
    Integrable (Function.uncurry f) (μ.prod ν) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (h0 p.1 p.2)).trans_le (hC p.1 p.2)))

theorem integral_one_sub [IsProbabilityMeasure τ] {x : S} (hfi : Integrable (f x) τ) :
    ∫ z, (1 - f x z) ∂τ = 1 - ∫ z, f x z ∂τ := by
  rw [integral_sub (integrable_const _) hfi, integral_const, probReal_univ, one_smul]

theorem measurable_atomWeight [SFinite τ] (hf : Measurable (Function.uncurry f)) :
    Measurable fun x => ∫ z, (1 - f x z) ∂τ := by
  have h1 : Measurable (Function.uncurry fun x z => 1 - f x z) := measurable_const.sub hf
  exact h1.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_mixtureValue [SFinite τ] (hf : Measurable (Function.uncurry f)) {B : Set S}
    (hB : MeasurableSet B) : Measurable fun x => mixtureValue τ f α x B := by
  have hm : Measurable fun z => (α z).real B := (α.measurable_coe hB).ennreal_toReal
  have h1 : Measurable (Function.uncurry fun x z => (α z).real B * f x z) :=
    (hm.comp measurable_snd).mul hf
  exact h1.stronglyMeasurable.integral_prod_right.measurable.add
    (hm.mul (measurable_atomWeight hf))

 
theorem mixtureValue_nonneg (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) (x : S) (B : Set S) :
    0 ≤ mixtureValue τ f α x B :=
  add_nonneg (integral_nonneg fun z => mul_nonneg measureReal_nonneg (h0 x z))
    (mul_nonneg measureReal_nonneg (integral_nonneg fun z => sub_nonneg.2 (h1 x z)))

theorem mixtureValue_univ [IsProbabilityMeasure τ] [IsMarkovKernel α] {x : S}
    (hfi : Integrable (f x) τ) : mixtureValue τ f α x Set.univ = 1 := by
  simp only [mixtureValue, probReal_univ, one_mul]
  rw [integral_one_sub hfi, add_sub_cancel]

 
theorem IsMixture.isMarkovKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hβ : IsMixture β τ f α) (hfi : ∀ x, Integrable (f x) τ) : IsMarkovKernel β := by
  refine ⟨fun x => ⟨?_⟩⟩
  have h1 := hβ x MeasurableSet.univ
  rwa [mixtureValue_univ (hfi x), measureReal_def, ENNReal.toReal_eq_one_iff] at h1

 
noncomputable def mixtureKernel (τ : Measure S) [SFinite τ] (f : S → S → ℝ) (α : Kernel S S)
    [IsSFiniteKernel α] : Kernel S S :=
  α ∘ₖ (Kernel.const S τ).withDensity (fun x z => ENNReal.ofReal (f x z)) +
    α.withDensity fun x _ => ENNReal.ofReal (∫ z, (1 - f x z) ∂τ)

theorem mixtureKernel_apply [SFinite τ] [IsSFiniteKernel α] (hf : Measurable (Function.uncurry f))
    (x : S) {B : Set S} (hB : MeasurableSet B) :
    mixtureKernel τ f α x B = ∫⁻ z, ENNReal.ofReal (f x z) * α z B ∂τ +
      ENNReal.ofReal (∫ z, (1 - f x z) ∂τ) * α x B := by
  have hF : Measurable (Function.uncurry fun x z => ENNReal.ofReal (f x z)) := hf.ennreal_ofReal
  have hr : Measurable (Function.uncurry fun (x : S) (_ : S) =>
      ENNReal.ofReal (∫ z, (1 - f x z) ∂τ)) :=
    (measurable_atomWeight hf).ennreal_ofReal.comp measurable_fst
  rw [mixtureKernel, add_apply, add_apply, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_withDensity _ hF _ (α.measurable_coe hB), Kernel.const_apply,
    Kernel.withDensity_apply _ hr, withDensity_const, smul_apply, smul_eq_mul]

 
theorem isMixture_mixtureKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hf : Measurable (Function.uncurry f)) (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) :
    IsMixture (mixtureKernel τ f α) τ f α := by
  intro x B hB
  have hm : Measurable fun z => (α z).real B := (α.measurable_coe hB).ennreal_toReal
  have hn (z : S) : 0 ≤ (α z).real B * f x z := mul_nonneg measureReal_nonneg (h0 x z)
  have hi : Integrable (fun z => (α z).real B * f x z) τ :=
    Integrable.of_bound (hm.mul (Measurable.of_uncurry_left hf)).aestronglyMeasurable 1
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hn z)).trans_le
        ((mul_le_of_le_one_left (h0 x z) measureReal_le_one).trans (h1 x z))))
  have h2 : ∫⁻ z, ENNReal.ofReal (f x z) * α z B ∂τ =
      ENNReal.ofReal (∫ z, (α z).real B * f x z ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
  have h3 : 0 ≤ ∫ z, (1 - f x z) ∂τ := integral_nonneg fun z => sub_nonneg.2 (h1 x z)
  rw [measureReal_def, mixtureKernel_apply hf x hB, h2, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal (integral_nonneg hn), ENNReal.toReal_mul, ENNReal.toReal_ofReal h3,
    mixtureValue, mul_comm (∫ z, (1 - f x z) ∂τ), measureReal_def]

theorem isMarkovKernel_mixtureKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hf : Measurable (Function.uncurry f)) (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) :
    IsMarkovKernel (mixtureKernel τ f α) :=
  (isMixture_mixtureKernel hf h0 h1).isMarkovKernel (integrable_weight hf h0 h1)

 
theorem IsMixture.eq_mixtureKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hβ : IsMixture β τ f α) (hf : Measurable (Function.uncurry f)) (h0 : ∀ x z, 0 ≤ f x z)
    (h1 : ∀ x z, f x z ≤ 1) : β = mixtureKernel τ f α := by
  have hM := hβ.isMarkovKernel (integrable_weight hf h0 h1)
  have hM' := isMarkovKernel_mixtureKernel (τ := τ) (α := α) hf h0 h1
  ext x B hB
  have h2 := (hβ x hB).trans (isMixture_mixtureKernel hf h0 h1 x hB).symm
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h2

 
theorem bind_mixtureKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) :
    τ.bind (mixtureKernel τ f α) = τ.bind α := by
  have hfi := integrable_weight (τ := τ) hf h0 h1
  ext B hB
  have hα : Measurable fun z => α z B := α.measurable_coe hB
  have hF : Measurable (Function.uncurry fun x z => ENNReal.ofReal (f x z) * α z B) :=
    hf.ennreal_ofReal.mul (hα.comp measurable_snd)
  have hr : Measurable fun x => ENNReal.ofReal (∫ z, (1 - f x z) ∂τ) * α x B :=
    (measurable_atomWeight hf).ennreal_ofReal.mul hα
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp only [mixtureKernel_apply hf _ hB]
  rw [lintegral_add_left hF.lintegral_prod_right, lintegral_lintegral_swap hF.aemeasurable,
    ← lintegral_add_right _ hr]
  refine lintegral_congr fun z => ?_
  have hz : Measurable fun x => ENNReal.ofReal (f x z) :=
    (Measurable.of_uncurry_right hf).ennreal_ofReal
  have h2 : ∫⁻ x, ENNReal.ofReal (f x z) ∂τ = ENNReal.ofReal (∫ x, f z x ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hfi z) (ae_of_all _ (h0 z))]
    exact lintegral_congr fun x => by rw [hsymm x z]
  rw [lintegral_mul_const _ hz, h2, ← add_mul,
    ← ENNReal.ofReal_add (integral_nonneg (h0 z)) (integral_nonneg fun y => sub_nonneg.2 (h1 z y)),
    integral_one_sub (hfi z), add_sub_cancel, ENNReal.ofReal_one, one_mul]

 
theorem invariant_mixtureKernel [IsProbabilityMeasure τ] [IsMarkovKernel α]
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) (hα : Kernel.Invariant α τ) :
    Kernel.Invariant (mixtureKernel τ f α) τ :=
  (bind_mixtureKernel hf hsymm h0 h1).trans hα.def

 
theorem IsMixture.invariant [IsProbabilityMeasure τ] [IsMarkovKernel α] (hβ : IsMixture β τ f α)
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) (hα : Kernel.Invariant α τ) :
    Kernel.Invariant β τ := by
  rw [hβ.eq_mixtureKernel hf h0 h1]
  exact invariant_mixtureKernel hf hsymm h0 h1 hα

end CovarianceLoss.SymmetricMixture
