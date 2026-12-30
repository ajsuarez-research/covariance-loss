import CovarianceLoss.FeatureCovariance

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem featureCovariance_affine {X Y : Ω → H} (hx : Measurable X) (hi : MemLp X 2 μ)
    (c : H) (t : ℝ) (h : ∀ᵐ ω ∂μ, Y ω = c + t • (X ω - c)) :
    featureCovariance μ Y = t ^ 2 • featureCovariance μ X := by
  let L := t • ContinuousLinearMap.id ℝ H
  let d := c - t • c
  have hl : Measurable L := L.continuous.measurable
  have hd : Measurable (fun z : H ↦ d + z) := measurable_const.add measurable_id
  have he : μ.map Y = ((μ.map X).map L).map (fun z ↦ d + z) := by
    rw [Measure.map_map hd hl, Measure.map_map (hd.comp hl) hx]
    apply Measure.map_congr
    filter_upwards [h] with ω hω
    change Y ω = c - t • c + t • X ω
    rw [hω, smul_sub]
    abel
  have hm : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hx.aemeasurable).2 hi
  have ha : L.adjoint = L := by simp [L]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change ⟪featureCovariance μ Y u, v⟫ = ⟪t ^ 2 • featureCovariance μ X u, v⟫
  rw [real_inner_smul_left, featureCovariance, he, covarianceBilin_map_const_add,
    continuousLinearMapOfBilin_apply, covarianceBilin_map hm, ha, featureCovariance,
    continuousLinearMapOfBilin_apply]
  change covarianceBilin (μ.map X) (t • u) (t • v) = _
  rw [map_smul, map_smul]
  change t • t • covarianceBilin (μ.map X) u v = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

end CovarianceLoss.HilbertCoupling
