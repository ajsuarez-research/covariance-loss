import CovarianceLoss.PersistentCoverage.Whitening
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.HasCondDistrib












namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.PersistentCoverage
open scoped ENNReal Topology

section Images

variable {Ω 𝒴 F G : Type*} {m₀ : MeasurableSpace Ω} {m𝒴 : MeasurableSpace 𝒴} [MeasurableSpace F]
  [MeasurableSpace G] {μ : Measure Ω} {Y : Ω → 𝒴} {D : Ω → F} {κ κ' : Kernel 𝒴 F}

 
noncomputable def imageKernel (κ : Kernel 𝒴 F) (g : 𝒴 × F → G) : Kernel 𝒴 G :=
  (Kernel.id ×ₖ κ).map g

theorem imageKernel_apply [IsSFiniteKernel κ] {g : 𝒴 × F → G} (hg : Measurable g) (y : 𝒴) :
    imageKernel κ g y = (κ y).map fun x => g (y, x) := by
  have h : Measurable fun x => g (y, x) := hg.comp measurable_prodMk_left
  refine Measure.ext fun s hs => ?_
  rw [imageKernel, Kernel.map_apply' _ hg _ hs, Kernel.id_prod_apply' _ _ (hg hs),
    Measure.map_apply h hs]
  rfl

theorem isMarkovKernel_imageKernel [IsMarkovKernel κ] {g : 𝒴 × F → G} (hg : Measurable g) :
    IsMarkovKernel (imageKernel κ g) :=
  Kernel.IsMarkovKernel.map _ hg

 
theorem hasCondDistrib_image [SFinite μ] [IsSFiniteKernel κ] (h : HasCondDistrib D Y κ μ)
    {g : 𝒴 × F → G} (hg : Measurable g) :
    HasCondDistrib (fun ω => g (Y ω, D ω)) Y (imageKernel κ g) μ := by
  have hD := h.aemeasurable_snd
  have hY := h.aemeasurable_fst
  have h1 : HasCondDistrib (fun ω => (Y ω, D ω)) Y (Kernel.id ×ₖ κ) μ := by
    refine ⟨by fun_prop, ?_⟩
    have h2 : Measurable fun p : 𝒴 × F => (p.1, p) := measurable_fst.prodMk measurable_id
    have h3 : μ.map (fun ω => (Y ω, (Y ω, D ω))) =
        (μ.map fun ω => (Y ω, D ω)).map fun p => (p.1, p) :=
      (AEMeasurable.map_map_of_aemeasurable h2.aemeasurable (hY.prodMk hD)).symm
    rw [h3, h.map_eq]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h4 := Measure.lintegral_compProd (μ := μ.map Y) (κ := κ) (hf.comp h2)
    rw [lintegral_map hf h2, Measure.lintegral_compProd hf]
    refine h4.trans (lintegral_congr fun y => ?_)
    exact (Kernel.lintegral_id_prod (hf.comp measurable_prodMk_left) κ y).symm
  exact h1.comp_left hg

 
theorem ae_eq_of_hasCondDistrib [IsFiniteMeasure μ] [StandardBorelSpace F] [Nonempty F]
    [IsFiniteKernel κ] [IsFiniteKernel κ'] (h : HasCondDistrib D Y κ μ)
    (h' : HasCondDistrib D Y κ' μ) : ∀ᵐ ω ∂μ, κ (Y ω) = κ' (Y ω) := by
  have hD := h.aemeasurable_snd
  have hY := h.aemeasurable_fst
  have h1 := (hasCondDistrib_iff_condDistrib_ae_eq hY hD).1 h
  have h2 := (hasCondDistrib_iff_condDistrib_ae_eq hY hD).1 h'
  exact ae_of_ae_map hY (h1.symm.trans h2)

end Images

section Weak

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

 
theorem tendsto_map_of_tendsto_clm {ρ : ℕ → ProbabilityMeasure F} {ρ₀ : ProbabilityMeasure F}
    (hρ : Tendsto ρ atTop (𝓝 ρ₀)) {A : ℕ → F →L[ℝ] G} {A₀ : F →L[ℝ] G}
    (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => (ρ n).map (A n)) atTop (𝓝 (ρ₀.map A₀)) := by
  have := FiniteDimensional.proper_real F
  have := FiniteDimensional.proper_real G
  have he : Continuous fun p : F × (F →L[ℝ] G) => p.2 p.1 := by fun_prop
  have h1 (ν : ProbabilityMeasure F) (B : F →L[ℝ] G) :
      (ν.prod (diracProba B)).map (fun p => p.2 p.1) = ν.map B := by
    refine Subtype.ext ?_
    change ((ν : Measure F).prod (Measure.dirac B)).map (fun p => p.2 p.1) = (ν : Measure F).map B
    rw [Measure.prod_dirac, Measure.map_map he.measurable (by fun_prop)]
    rfl
  have h2 : Tendsto (fun n => (ρ n).prod (diracProba (A n))) atTop (𝓝 (ρ₀.prod (diracProba A₀))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (ρ₀, diracProba A₀)).comp
      (hρ.prodMk_nhds ((continuous_diracProba.tendsto A₀).comp hA))
  have h3 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h2 he
  simpa only [h1] using h3

end Weak

section Whitening

variable {m : Type*} [Fintype m] [DecidableEq m] {S : ℕ → Matrix m m ℝ} {S₀ : Matrix m m ℝ}



theorem tendsto_whitening (hS : ∀ n, (S n).PosSemidef) (h0 : S₀.PosDef)
    (h : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n => whitening (S n)) atTop (𝓝 (whitening S₀)) := by
  have h1 : ∀ᶠ n in atTop, (S n).PosDef := by
    have h2 : Tendsto (fun n => (S n).det) atTop (𝓝 S₀.det) :=
      ((continuous_id.matrix_det).tendsto S₀).comp h
    filter_upwards [h2.eventually_ne h0.det_pos.ne'] with n hn
    exact (hS n).posDef_iff_det_ne_zero.2 hn
  exact (continuousWithinAt_whitening h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, h1⟩)



theorem tendsto_map_whitening {ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ m)} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ n, (S n).PosSemidef) (h0 : S₀.PosDef) (h : Tendsto S atTop (𝓝 S₀))
    (hρ : Tendsto ρ atTop (𝓝 (multivariateGaussian 0 (c • S₀)).toProbabilityMeasure)) :
    Tendsto (fun n => (ρ n).map (whitening (S n))) atTop
      (𝓝 (multivariateGaussian 0 (c • (1 : Matrix m m ℝ))).toProbabilityMeasure) := by
  have h1 : (multivariateGaussian 0 (c • S₀)).map (whitening S₀) =
      multivariateGaussian 0 (c • (1 : Matrix m m ℝ)) := by
    rw [multivariateGaussian_map_whitening (h0.posSemidef.smul hc), ← normalizedCovariance_self h0,
      normalizedCovariance, normalizedCovariance, Matrix.mul_smul, Matrix.smul_mul]
  have h2 := tendsto_map_of_tendsto_clm hρ (tendsto_whitening hS h0 h)
  rw [← Measure.toProbabilityMeasure_map] at h2
  simpa only [h1] using h2

end Whitening

end CovarianceLoss.MetropolisSequences
