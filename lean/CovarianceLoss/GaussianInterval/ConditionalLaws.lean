import CovarianceLoss.GaussianInterval.Mixture
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

variable {Ω : Type*} [MeasurableSpace Ω] {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem shiftLaw_absolutelyContinuous (R₀ : Measure Ω) (T : Ω → ℝ) (h : ℝ) :
    shiftLaw R₀ T h ≪ R₀ :=
  withDensity_absolutelyContinuous _ _

 
theorem absolutelyContinuous_shiftLaw (R₀ : Measure Ω) {T : Ω → ℝ} (hT : Measurable T) (h : ℝ) :
    R₀ ≪ shiftLaw R₀ T h := by
  refine withDensity_absolutelyContinuous' (Measurable.aemeasurable (by fun_prop))
    (ae_of_all _ fun ω => ?_)
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact Real.exp_pos _

theorem shiftLaw_gaussianReal (h : ℝ) : shiftLaw (gaussianReal 0 1) id h = gaussianReal h 1 := by
  have h1 := map_shiftLaw (R₀ := gaussianReal 0 1) measurable_id Measure.map_id h
  rwa [Measure.map_id] at h1



theorem map_prodMk_shiftLaw {R₀ : Measure Ω} {T : Ω → ℝ} {U : Ω → 𝒰} (hT : Measurable T)
    (hU : Measurable U) {κ : Kernel ℝ 𝒰} [IsSFiniteKernel κ]
    (hκ : R₀.map (fun ω => (T ω, U ω)) = gaussianReal 0 1 ⊗ₘ κ) (h : ℝ) :
    (shiftLaw R₀ T h).map (fun ω => (T ω, U ω)) = gaussianReal h 1 ⊗ₘ κ := by
  have hTU : Measurable fun ω => (T ω, U ω) := hT.prodMk hU
  have hd : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (h * t - h ^ 2 / 2)) := by fun_prop
  have hd' : Measurable fun p : ℝ × 𝒰 => ENNReal.ofReal (Real.exp (h * p.1 - h ^ 2 / 2)) :=
    hd.comp measurable_fst
  have h1 : (shiftLaw R₀ T h).map (fun ω => (T ω, U ω))
      = (R₀.map fun ω => (T ω, U ω)).withDensity
          fun p => ENNReal.ofReal (Real.exp (h * p.1 - h ^ 2 / 2)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hTU, lintegral_shiftLaw R₀ hT h (f := fun ω => f (T ω, U ω)) (hf.comp hTU),
      lintegral_withDensity_eq_lintegral_mul _ hd' hf, lintegral_map (hd'.mul hf) hTU]
    rfl
  rw [h1, hκ, ← Measure.withDensity_compProd hd, ← shiftLaw_gaussianReal h]
  rfl



theorem condDistrib_auxiliary [StandardBorelSpace 𝒰] [Nonempty 𝒰] {R₀ : Measure Ω}
    [IsFiniteMeasure R₀] {T : Ω → ℝ} {U : Ω → 𝒰} (hT : Measurable T) (hU : Measurable U)
    (hlaw : R₀.map T = gaussianReal 0 1) (h : ℝ) [IsFiniteMeasure (shiftLaw R₀ T h)] :
    condDistrib U T (shiftLaw R₀ T h) =ᵐ[gaussianReal h 1] condDistrib U T R₀ := by
  have hκ : R₀.map (fun ω => (T ω, U ω)) = gaussianReal 0 1 ⊗ₘ condDistrib U T R₀ := by
    rw [← hlaw, compProd_map_condDistrib hT.aemeasurable hU.aemeasurable]
  have h1 := map_prodMk_shiftLaw hT hU hκ h
  rw [← map_shiftLaw hT hlaw h] at h1 ⊢
  exact condDistrib_ae_eq_of_measure_eq_compProd hT.aemeasurable hU.aemeasurable h1

 
noncomputable def shiftKernel (R₀ : Measure Ω) [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T) :
    Kernel ℝ Ω where
  toFun := shiftLaw R₀ T
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ h, shiftLaw R₀ T h s = ∫⁻ ω, ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2))
        * s.indicator 1 ω ∂R₀ := fun h => by
      rw [← lintegral_indicator_one hs, lintegral_shiftLaw R₀ hT h (measurable_one.indicator hs)]
    simp_rw [h1]
    have hg : Measurable fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (p.1 * T p.2 - p.1 ^ 2 / 2))
        * s.indicator (1 : Ω → ℝ≥0∞) p.2 :=
      Measurable.mul (by fun_prop) ((measurable_one.indicator hs).comp measurable_snd)
    exact hg.lintegral_prod_right'

 
noncomputable def posteriorKernel {T : Ω → ℝ} (hT : Measurable T) (b : ℝ≥0) : Kernel Ω ℝ where
  toFun ω := gaussianReal (b * T ω) b
  measurable' := measurable_gaussianReal.comp (f := fun ω => (b * T ω, b)) (by fun_prop)

instance {T : Ω → ℝ} (hT : Measurable T) (b : ℝ≥0) : IsMarkovKernel (posteriorKernel hT b) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (gaussianReal (b * T ω) b))⟩

theorem isMarkovKernel_shiftKernel {R₀ : Measure Ω} [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) : IsMarkovKernel (shiftKernel R₀ hT) :=
  ⟨fun h => isProbabilityMeasure_shiftLaw hT hlaw h⟩

 
noncomputable def jointLaw (R₀ : Measure Ω) [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    (v : ℝ≥0) : Measure (ℝ × Ω) :=
  gaussianReal 0 v ⊗ₘ shiftKernel R₀ hT

theorem map_swap_jointLaw {R₀ : Measure Ω} [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) :
    (jointLaw R₀ hT v).map Prod.swap
      = mixedLaw R₀ T (shrink v) ⊗ₘ posteriorKernel hT (shrink v) := by
  have := isMarkovKernel_shiftKernel hT hlaw
  have := isProbabilityMeasure_mixedLaw hT hlaw hv
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hs : Measurable fun p : ℝ × Ω => f p.swap := hf.comp measurable_swap
  rw [lintegral_map hf measurable_swap, jointLaw, Measure.lintegral_compProd hs,
    Measure.lintegral_compProd hf]
  exact lintegral_mixture R₀ hT hv (F := fun ω h => f (ω, h)) hf

 
theorem map_snd_jointLaw {R₀ : Measure Ω} [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) :
    (jointLaw R₀ hT v).map Prod.snd = mixedLaw R₀ T (shrink v) := by
  have := isProbabilityMeasure_mixedLaw hT hlaw hv
  have h1 := congrArg (Measure.map Prod.fst) (map_swap_jointLaw hT hlaw hv)
  rw [Measure.map_map measurable_fst measurable_swap] at h1
  exact h1.trans (Measure.fst_compProd _ _)

 
theorem condDistrib_shift {R₀ : Measure Ω} [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0)
    [IsFiniteMeasure (jointLaw R₀ hT v)] :
    condDistrib Prod.fst Prod.snd (jointLaw R₀ hT v)
      =ᵐ[mixedLaw R₀ T (shrink v)] posteriorKernel hT (shrink v) := by
  have h1 := map_swap_jointLaw hT hlaw hv
  rw [← map_snd_jointLaw hT hlaw hv] at h1 ⊢
  exact condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.aemeasurable
    measurable_fst.aemeasurable h1

end CovarianceLoss.GaussianInterval
