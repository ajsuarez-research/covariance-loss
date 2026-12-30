import Mathlib.Probability.Distributions.Gaussian.Basic

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ν : Measure E} [IsGaussian ν]

theorem scaled_dual (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂ν) = 0)
    (c : ℝ) (L : StrongDual ℝ E) :
    charFunDual (ν.map (fun x ↦ c • x)) L =
      Complex.exp (-(c : ℂ) ^ 2 * (Var[L; ν] : ℂ) / 2) := by
  let T : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have he : L.comp T = c • L := by
    ext x
    change L (c • x) = c • L x
    exact map_smul _ _ _
  change charFunDual (ν.map T) L = _
  rw [charFunDual_map, he, IsGaussian.charFunDual_eq, integral_complex_ofReal, hz]
  have hv : Var[(⇑(c • L)); ν] = c ^ 2 * Var[L; ν] := variance_smul c L ν
  rw [hv]
  push_cast
  congr 1
  ring

theorem quotient_scaled (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂ν) = 0)
    {c b : ℝ} (hv : c ^ 2 + b ^ 2 = 1) (L : StrongDual ℝ E) :
    charFunDual (ν.map (fun x ↦ c • x)) L =
      charFunDual ν L / charFunDual (ν.map (fun x ↦ b • x)) L := by
  rw [scaled_dual hz, scaled_dual hz, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    hz, ← Complex.exp_sub]
  have he : (c : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  rw [show (c : ℂ) ^ 2 = 1 - (b : ℂ) ^ 2 from eq_sub_of_add_eq he]
  push_cast
  congr 1
  ring

theorem scaled_ne_zero (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂ν) = 0)
    (b : ℝ) (L : StrongDual ℝ E) :
    charFunDual (ν.map (fun x ↦ b • x)) L ≠ 0 := by
  rw [scaled_dual hz]
  exact Complex.exp_ne_zero _

end CovarianceLoss.HilbertCoupling.QuantileProcess
