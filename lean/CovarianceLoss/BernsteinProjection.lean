import CovarianceLoss.GaussianPathLimit
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal NNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

theorem bernstein_expansion (m : ℕ) (x : Path) :
    bernsteinApproximation m x =
      ∑ j : Fin (m + 1), x (bernstein.z j) • bernstein m j := by
  ext s
  simp [bernsteinApproximation.apply, mul_comm]

theorem bernstein_dual (L : StrongDual ℝ Path) (m : ℕ) (x : Path) :
    L (bernsteinApproximation m x) =
      ∑ j : Fin (m + 1), L (bernstein m j) • x (bernstein.z j) := by
  rw [bernstein_expansion, map_sum]
  simp [mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Path}

theorem bernstein_projection
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) P)
    (L : StrongDual ℝ Path) (m : ℕ) :
    HasGaussianLaw (fun ω ↦ L (bernsteinApproximation m (U ω))) P := by
  let T : Fin (m + 1) → unitInterval := bernstein.z
  let c : Fin (m + 1) → ℝ := fun j ↦ L (bernstein m j)
  have h := ((hg.comp_right T).smul c).hasGaussianLaw_sum (I := Finset.univ)
  have he : (fun ω ↦ L (bernsteinApproximation m (U ω))) =
      ∑ j : Fin (m + 1), fun ω ↦ c j • U ω (T j) := by
    funext ω
    rw [Finset.sum_apply]
    exact bernstein_dual L m (U ω)
  rw [he]
  exact h

theorem bernstein_centered
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) P)
    (hz : ∀ t, (∫ ω, U ω t ∂P) = 0)
    (L : StrongDual ℝ Path) (m : ℕ) :
    (∫ ω, L (bernsteinApproximation m (U ω)) ∂P) = 0 := by
  simp only [bernstein_dual]
  rw [integral_finsetSum]
  · simp only [integral_smul, hz, smul_zero, Finset.sum_const_zero]
  · exact fun j _ ↦ (hg.hasGaussianLaw_eval (bernstein.z j)).integrable.const_mul _

theorem bernstein_limit [IsProbabilityMeasure P]
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) P)
    (L : StrongDual ℝ Path) :
    TendstoInDistribution (fun m ω ↦ L (bernsteinApproximation m (U ω))) atTop
      (L ∘ U) (fun _ ↦ P) P := by
  have hm (m : ℕ) := (bernstein_projection hg L m).aemeasurable
  refine TendstoInMeasure.tendstoInDistribution ?_ hm
  refine tendstoInMeasure_of_tendsto_ae (fun m ↦ (hm m).aestronglyMeasurable) ?_
  filter_upwards with ω
  exact (L.continuous.tendsto (U ω)).comp (bernsteinApproximation_uniform (U ω))

theorem aemeasurable_path
    (hm : ∀ t, AEMeasurable (fun ω ↦ U ω t) P) :
    AEMeasurable U P := by
  have ha (m : ℕ) : AEMeasurable (fun ω ↦ bernsteinApproximation m (U ω)) P := by
    simp only [bernstein_expansion]
    exact Finset.aemeasurable_fun_sum _ fun j _ ↦ (hm (bernstein.z j)).smul aemeasurable_const
  exact aemeasurable_of_tendsto_metrizable_ae atTop ha
    (Eventually.of_forall fun ω ↦ bernsteinApproximation_uniform (U ω))

end CovarianceLoss.HilbertCoupling.QuantileProcess
