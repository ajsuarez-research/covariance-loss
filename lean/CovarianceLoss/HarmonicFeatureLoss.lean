import CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath

namespace CovarianceLoss.GaussianInterval

theorem stronglyMeasurable_kernelLoss
    {𝒳 E H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (q : Kernel 𝒳 E)
    [IsMarkovKernel q] (r : Kernel (𝒳 × E) E) [IsMarkovKernel r] :
    StronglyMeasurable fun z => kernelLoss (q z) (r.sectR z) Φ := by
  have h1 : StronglyMeasurable fun p : 𝒳 × E => featureVariance (r p) Φ :=
    ((hΦ.norm.pow 2).integral_kernel (κ := r)).sub ((hΦ.integral_kernel (κ := r)).norm.pow 2)
  exact h1.integral_kernel_prod_right' (κ := q)

namespace HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

noncomputable def stepDeficit (Φ : E → H) (n k : ℕ) (z : History (Fin n → E) E k) :=
  kernelLoss (R.future n k z) ((R.futureSmoothing n k).sectR z) Φ

theorem stronglyMeasurable_stepDeficit (hΦ : StronglyMeasurable Φ) (n k : ℕ) :
    StronglyMeasurable (R.stepDeficit Φ n k) :=
  stronglyMeasurable_kernelLoss hΦ (R.future n k) (R.futureSmoothing n k)




noncomputable def featureLoss (Φ : E → H) (n : ℕ) (x : Fin n → E) : ℝ :=
  pathLoss (continuation (R.future n) x)
    (fun k y ↦ R.stepDeficit Φ n k (withStart x k y)) (a + n) n

end HarmonicRule

end CovarianceLoss.GaussianInterval
