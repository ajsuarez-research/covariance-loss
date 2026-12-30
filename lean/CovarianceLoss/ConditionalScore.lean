import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.CondVar

open scoped Real
open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_score {S : Type*} {m : MeasurableSpace S} {Z : Ω → S} {r : Ω → ℝ}
    {d : S → ℝ} (hZ : Measurable Z) (hr : AEMeasurable r μ)
    (hd : Measurable d) (hp : ∀ z, 0 < d z)
    (hlaw : ∀ᵐ z ∂μ.map Z, (∫ y, y ∂condDistrib r Z μ z) = 0 ∧
      (∫ y, y ^ 2 ∂condDistrib r Z μ z) = d z) :
    MemLp (fun ω ↦ r ω / √(d (Z ω))) 2 μ ∧
    μ[(fun ω ↦ r ω / √(d (Z ω))) | m.comap Z] =ᵐ[μ] 0 ∧
    μ[(fun ω ↦ (r ω / √(d (Z ω))) ^ 2) | m.comap Z] =ᵐ[μ] 1 := by
  let F : S × ℝ → ℝ := fun p ↦ p.2 / √(d p.1)
  let T := fun ω ↦ (Z ω, r ω)
  have hf : StronglyMeasurable F :=
    (measurable_snd.div (hd.comp measurable_fst).sqrt).stronglyMeasurable
  have ht : AEMeasurable T μ := hZ.aemeasurable.prodMk hr
  have hsq : ∀ᵐ z ∂μ.map Z, (∫ y, F (z, y) ^ 2 ∂condDistrib r Z μ z) = 1 := by
    filter_upwards [hlaw] with z hz
    simp only [F, div_pow, Real.sq_sqrt (hp z).le]
    rw [integral_div, hz.2, div_self (hp z).ne']
  have hi : Integrable (F ^ 2) (μ.map T) := by
    unfold T
    rw [← compProd_map_condDistrib hZ.aemeasurable hr,
      Measure.integrable_compProd_iff (hf.pow 2).aestronglyMeasurable]
    constructor
    · filter_upwards [hsq] with z hz
      by_contra hn
      exact one_ne_zero (hz.symm.trans (integral_undef hn))
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [hsq] with z hz
      simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact hz.symm
  have he : MemLp (fun ω ↦ F (T ω)) 2 μ :=
    (memLp_two_iff_integrable_sq ((hf.measurable.comp_aemeasurable ht).aestronglyMeasurable)).2
      ((integrable_map_measure (hf.pow 2).aestronglyMeasurable ht).1 hi)
  refine ⟨he, ?_, ?_⟩
  · refine (condExp_prod_ae_eq_integral_condDistrib hZ hr hf
      (he.integrable (by norm_num))).trans ?_
    filter_upwards [ae_of_ae_map hZ.aemeasurable hlaw] with ω hω
    simp only [F, integral_div, hω.1, zero_div, Pi.zero_apply]
  · exact (condExp_prod_ae_eq_integral_condDistrib hZ hr (hf.pow 2) he.integrable_sq).trans
      (ae_of_ae_map hZ.aemeasurable hsq)

end CovarianceLoss.HilbertCoupling.RandomDesign
