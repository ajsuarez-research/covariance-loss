import CovarianceLoss.GaussianInterval.CellDensityLimits
import CovarianceLoss.Intervention.GridSharpness










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Intervention CovarianceLoss.HilbertCoupling
open scoped Topology

variable {Q₀ P : Measure ℝ} {q₀ ψ : ℝ → ℝ}



theorem absolutelyContinuous_volume_of_smoothRatio (h : SmoothRatio Q₀ P q₀ ψ) : P ≪ volume := by
  rw [h.law, h.base]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)








theorem ae_tendsto_dyadic_density_of_smoothRatio [IsProbabilityMeasure Q₀]
    (h : SmoothRatio Q₀ P q₀ ψ) : ∀ᵐ x ∂P, 0 < q₀ x ∧
    Tendsto (fun j => 2 ^ j * ∫ y in dyadicCell j x, |q₀ y - q₀ x|) atTop (𝓝 0) ∧
    Tendsto (fun j => 2 ^ j * Q₀.real (dyadicCell j x)) atTop (𝓝 (q₀ x)) ∧
    Tendsto (fun j => ∫ s in (0 : ℝ)..1,
      |rescaledDensity q₀ (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ s - 1|) atTop (𝓝 0) ∧
    Tendsto (fun j => Var[fun y => (y - dyadicIndex j x * (2 ^ j)⁻¹) / (2 ^ j)⁻¹;
      Q₀[|dyadicCell j x]]) atTop (𝓝 (1 / 12)) := by
  filter_upwards [(absolutelyContinuous_volume_of_smoothRatio h).ae_le
    (ae_tendsto_dyadic_density h.measurable h.pos h.base)] with x hx
  exact ⟨h.pos x, hx⟩

end CovarianceLoss.GaussianInterval
