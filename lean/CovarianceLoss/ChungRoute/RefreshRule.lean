import CovarianceLoss.ChungRoute.OffsetGain
import CovarianceLoss.PersistentCoverage.RefreshFamily















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.PersistentSmoother CovarianceLoss.CovarianceOrder
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped Topology NNReal ENNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
  [MeasurableSpace E] [MeasurableSingletonClass E]



theorem refresh_sampling_limit_of_chung (ha : 0 < a) (hc : 1 / 2 < c) (q₀ p : openSimplex E)
    (f : E → ℝ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n * ∑ x, f x *
        (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) x -
          (p : EuclideanSpace ℝ E) x)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (gaussianReal 0
        (c ^ 2 / (2 * c - 1) * Var[f; vecLaw (p : EuclideanSpace ℝ E)]).toNNReal) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have hf : Measurable f := measurable_of_countable f
  have h2 := ChungLimit.tendstoInDistribution_sampleMean_of_chung
    (P := vecLaw (p : EuclideanSpace ℝ E)) (refreshSteps h0 h1 ha)
    (vecLaw (q₀ : EuclideanSpace ℝ E)) ha.le hc (by linarith) (refreshSteps_apply h0 h1 ha) hf hB
  have hv : c ^ 2 * Var[f; vecLaw (p : EuclideanSpace ℝ E)] / (2 * c - 1) =
      c ^ 2 / (2 * c - 1) * Var[f; vecLaw (p : EuclideanSpace ℝ E)] := by ring
  simp only [sampleMean_refresh, hv] at h2
  exact h2

end CovarianceLoss.PersistentCoverage
