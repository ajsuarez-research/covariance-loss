import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

 
theorem exists_lifted_coupling (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure B)
    [IsProbabilityMeasure P] {Y : A → E} {Z : B → E} (hY : Measurable Y) (hZ : Measurable Z)
    (γ : Measure (E × E)) [IsProbabilityMeasure γ] (h1 : γ.fst = μ.map Y) (h2 : γ.snd = P.map Z) :
    ∃ π : Measure (A × B), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = P ∧
      π.map (fun z => (Y z.1, Z z.2)) = γ := by
  let κ : Kernel E E := γ.condKernel
  let ν : Kernel E B := condDistrib id Z P
  let ρ : Kernel A B := (ν ∘ₖ κ).comap Y hY
  have hγ : μ.map Y ⊗ₘ κ = γ := by
    rw [← h1]
    exact γ.disintegrate γ.condKernel
  have hν : P.map Z ⊗ₘ ν = P.map fun b => (Z b, b) :=
    compProd_map_condDistrib hZ.aemeasurable aemeasurable_id
  have hPZ : IsProbabilityMeasure (P.map Z) := h2 ▸ inferInstance
  have key {F : E × B → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ z, F (Y z.1, z.2) ∂(μ ⊗ₘ ρ) = ∫⁻ p, ∫⁻ b, F (p.1, b) ∂(ν p.2) ∂γ := by
    have hG : Measurable fun p : E × E => ∫⁻ b, F (p.1, b) ∂(ν p.2) := by
      have h3 : Measurable fun q : (E × E) × B => F (q.1.1, q.2) := by fun_prop
      exact h3.lintegral_kernel_prod_right' (κ := ν.comap Prod.snd measurable_snd)
    rw [Measure.lintegral_compProd (by fun_prop), ← hγ, Measure.lintegral_compProd hG,
      lintegral_map hG.lintegral_kernel_prod_right' hY]
    refine lintegral_congr fun a => ?_
    rw [Kernel.comap_apply, Kernel.lintegral_comp _ _ _ (by fun_prop)]
  have hae : ∀ᵐ p ∂γ, ∀ᵐ b ∂(ν p.2), Z b = p.2 := by
    have h3 : ∀ᵐ q ∂(P.map Z ⊗ₘ ν), Z q.2 = q.1 := by
      rw [hν]
      exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
        (ae_of_all _ fun b => rfl)
    have h4 := Measure.ae_ae_of_ae_compProd h3
    rw [← h2] at h4
    exact ae_of_ae_map measurable_snd.aemeasurable h4
  refine ⟨μ ⊗ₘ ρ, inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · refine Measure.ext fun s hs => ?_
    have h3 := key (F := fun q => s.indicator 1 q.2) (by
      exact (measurable_one.indicator hs).comp measurable_snd)
    have h4 : Measurable fun e => ν e s := ν.measurable_coe hs
    have h5 : ∫⁻ p, ν p.2 s ∂γ = P s := by
      rw [← lintegral_map (f := fun e => ν e s) h4 measurable_snd]
      change ∫⁻ e, ν e s ∂γ.snd = P s
      rw [h2]
      have h6 := congrArg (fun m : Measure (E × B) => m (Prod.snd ⁻¹' s)) hν
      rw [Measure.compProd_apply (measurable_snd hs),
        Measure.map_apply (by fun_prop) (measurable_snd hs)] at h6
      exact h6
    rw [Measure.snd_apply hs, ← h5, ← lintegral_indicator_one (measurable_snd hs)]
    refine h3.trans (lintegral_congr fun p => ?_)
    exact lintegral_indicator_one hs
  · refine Measure.ext fun s hs => ?_
    have h3 := key (F := fun q => s.indicator 1 (q.1, Z q.2)) (by
      exact (measurable_one.indicator hs).comp (by fun_prop))
    have hm : Measurable fun z : A × B => (Y z.1, Z z.2) := by fun_prop
    rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs), ← lintegral_indicator_one hs]
    refine h3.trans (lintegral_congr_ae ?_)
    filter_upwards [hae] with p hp
    have h4 : ∫⁻ b, s.indicator 1 (p.1, Z b) ∂(ν p.2) =
        ∫⁻ _, s.indicator (1 : E × E → ℝ≥0∞) p ∂(ν p.2) :=
      lintegral_congr_ae (hp.mono fun b hb => by
        change s.indicator 1 (p.1, Z b) = s.indicator (1 : E × E → ℝ≥0∞) p
        rw [hb])
    rw [h4, lintegral_const, measure_univ, mul_one]

end CovarianceLoss.GaussianInterval
