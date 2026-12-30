import CovarianceLoss.ScalarHorizon
import CovarianceLoss.AffineCovariance
import CovarianceLoss.ConditionalGaussian

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {p : Measure E} [IsProbabilityMeasure p]

omit [StandardBorelSpace E] [Nonempty E] in
theorem horizon_gaussian_moments (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 p) {r : ℝ} (hr : 1 ≤ r) :
    let t := 1 - r⁻¹
    let Ψ := fun y ↦ Real.sqrt t • Φ y
    MemLp Ψ 2 p ∧ featureCovariance p Ψ = t • featureCovariance p Φ ∧
      featureVariance p Ψ = t * featureVariance p Φ ∧
      ∀ u : H, featureVariance p (fun y ↦ ⟪u, Ψ y⟫) =
        t * featureVariance p (fun y ↦ ⟪u, Φ y⟫) := by
  intro t Ψ
  have h0 : 0 ≤ t := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)
  have hΨ : MemLp Ψ 2 p := hi.const_smul _
  have he : featureCovariance p Ψ = t • featureCovariance p Φ := by
    have h := featureCovariance_affine (Y := Ψ) hΦ.measurable hi (0 : H) (Real.sqrt t)
      (ae_of_all _ fun y ↦ by simp [Ψ])
    rwa [Real.sq_sqrt h0] at h
  refine ⟨hΨ, he, ?_, ?_⟩
  · obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
    let : Countable ι := countable_orthonormal b.orthonormal
    apply (featureCovariance_trace b hΨ).unique
    rw [he]
    simp only [smul_apply, real_inner_smul_left]
    exact (featureCovariance_trace b hi).mul_left t
  · intro u
    rw [← featureCovariance_diagonal hΨ, ← featureCovariance_diagonal hi, he,
      smul_apply, real_inner_smul_left]

omit [StandardBorelSpace E] [Nonempty E] in
theorem horizon_target_second (hp : MemLp Φ 2 p) {G : ProbabilityMeasure H}
    (hg : MemLp id 2 (G : Measure H)) (hc : (∫ z, z ∂(G : Measure H)) = 0)
    {t : ℝ} (hG : featureCovariance (G : Measure H) id = t • featureCovariance p Φ) :
    (∫ z, ‖z‖ ^ 2 ∂(G : Measure H)) = t * featureVariance p Φ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable ι := countable_orthonormal b.orthonormal
  have h := featureCovariance_trace b hg
  rw [hG] at h
  simp only [smul_apply, real_inner_smul_left] at h
  simpa [featureVariance, hc] using h.unique ((featureCovariance_trace b hp).mul_left t)

end CovarianceLoss.GaussianInterval.HarmonicRule
