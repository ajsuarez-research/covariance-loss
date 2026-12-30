import CovarianceLoss.FixedKernel.StableLimit
import CovarianceLoss.GeneralGains.ConditionalLaws
import Mathlib.Probability.Distributions.Gaussian.Multivariate












namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section Definition

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [TopologicalSpace F]
  [MeasurableSpace F] {D : ℕ → Ω → F} {N : Kernel Ω F}



def VectorStableLimit (μ : Measure Ω) (D : ℕ → Ω → F) (N : Kernel Ω F) : Prop :=
  ∀ Z : Ω → ℝ, Measurable Z → ∀ B : ℝ, (∀ ω, |Z ω| ≤ B) →
    ∀ φ : BoundedContinuousFunction F ℝ,
      Tendsto (fun n => ∫ ω, Z ω * φ (D n ω) ∂μ) atTop (𝓝 (∫ ω, Z ω * ∫ x, φ x ∂N ω ∂μ))

 
theorem vectorStableLimit_iff {D : ℕ → Ω → ℝ} {N : Kernel Ω ℝ} :
    VectorStableLimit μ D N ↔ FixedKernel.StableLimit μ D N := Iff.rfl



theorem VectorStableLimit.tendsto_cond [OpensMeasurableSpace F] [IsFiniteMeasure μ]
    [IsMarkovKernel N] (h : VectorStableLimit μ D N) (hD : ∀ n, Measurable (D n)) {H : Set Ω}
    (hH : MeasurableSet H) [IsProbabilityMeasure μ[|H]] :
    Tendsto (fun n => ((μ[|H]).map (D n)).toProbabilityMeasure) atTop
      (𝓝 (N ∘ₘ μ[|H]).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
  have h1 := h (H.indicator 1) (measurable_one.indicator hH) 1 (fun ω => by
    by_cases hω : ω ∈ H <;> simp [hω]) φ
  have h2 (V : Ω → ℝ) : ∫ ω, V ω ∂μ[|H] = (μ H)⁻¹.toReal * ∫ ω, H.indicator 1 ω * V ω ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← integral_indicator hH]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ H <;> simp [hω]
  have h3 : ∫ x, φ x ∂((N ∘ₘ μ[|H]).toProbabilityMeasure : Measure F) =
      ∫ ω, ∫ x, φ x ∂N ω ∂μ[|H] :=
    DirectPosterior.integral_mixture (.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (ae_of_all _ φ.norm_coe_le_norm))
  rw [h3, h2]
  refine (h1.const_mul _).congr fun n => ?_
  rw [← h2]
  exact (integral_map (hD n).aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm

end Definition

section FromConditional

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]





theorem vectorStableLimit_of_condLaw {ℱ : Filtration ℕ m₀} (hℱ : ⨆ n, ℱ n = m₀) {𝒴 : ℕ → Type*}
    [m𝒴 : ∀ n, MeasurableSpace (𝒴 n)] {Y : ∀ n, Ω → 𝒴 n} (hY : ∀ n, Measurable (Y n))
    (hYℱ : ∀ n, (m𝒴 n).comap (Y n) = ℱ n) {D : ℕ → Ω → F} (hD : ∀ n, Measurable (D n))
    {κ : ∀ n, Kernel (𝒴 n) F} [∀ n, IsMarkovKernel (κ n)]
    (h : ∀ n, HasCondDistrib (D n) (Y n) (κ n) μ) {N : Kernel Ω F} [IsMarkovKernel N]
    (hN : ∀ᵐ ω ∂μ, Tendsto (fun n => (κ n (Y n ω)).toProbabilityMeasure) atTop
      (𝓝 (N ω).toProbabilityMeasure)) : VectorStableLimit μ D N := by
  intro Z hZ B hB φ
  have h1 := ae_tendsto_condExp_of_condLaw hY hD h (N := fun ω => (N ω).toProbabilityMeasure) hN φ
  simp only [hYℱ] at h1
  refine tendsto_integral_mul_of_condExp (ℱ := ℱ) (C := ‖φ‖) (D := B)
    (fun n => (φ.continuous.measurable.comp (hD n)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun ω => φ.norm_coe_le_norm _) h1 ?_ (ae_of_all _ hB)
  rw [hℱ]
  exact hZ.aestronglyMeasurable

end FromConditional

section Gaussian

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

 
noncomputable def gaussianKernel {S : Ω → Matrix ι ι ℝ} (hS : Measurable S) :
    Kernel Ω (EuclideanSpace ℝ ι) where
  toFun ω := multivariateGaussian 0 (S ω)
  measurable' := by
    have h1 : Measurable fun ω => ((0 : EuclideanSpace ℝ ι), S ω) := measurable_const.prodMk hS
    have h2 := (measurable_multivariateGaussian (ι := ι)).comp h1
    exact h2

theorem gaussianKernel_apply {S : Ω → Matrix ι ι ℝ} (hS : Measurable S) (ω : Ω) :
    gaussianKernel hS ω = multivariateGaussian 0 (S ω) := rfl

instance {S : Ω → Matrix ι ι ℝ} (hS : Measurable S) : IsMarkovKernel (gaussianKernel hS) :=
  ⟨fun ω => by rw [gaussianKernel_apply]; infer_instance⟩

end Gaussian

end CovarianceLoss.GeneralGains
