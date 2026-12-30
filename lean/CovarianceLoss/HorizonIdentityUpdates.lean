import CovarianceLoss.HorizonDirichlet

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology H] in
theorem horizon_identity_deficit (n i : ℕ) (Φ : E → H) (hΦ : StronglyMeasurable Φ)
    (h : ∀ (z : Fin (n + i) → E) y, R.smoothing (n + i) (z, y) = Measure.dirac y)
    (z : History (Fin n → E) E i) :
    kernelDeficit (R.future n i z) ((R.futureSmoothing n i).sectR z) Φ = 0 := by
  have he : (fun y ↦ ∫ w, Φ w ∂(R.futureSmoothing n i).sectR z y) = Φ := by
    funext y
    rw [Kernel.sectR_apply, futureSmoothing, Kernel.comap_apply, h,
      integral_dirac' Φ _ hΦ]
  rw [kernelDeficit, he, sub_self]

include ha in
theorem horizon_identity_comparison (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) (hk : 0 < k)
    (h : ∀ i < k, ∀ (z : Fin (n + i) → E) y, R.smoothing (n + i) (z, y) = Measure.dirac y) :
    let P := continuation (R.future n) x
    let C := featureCovariance (stickLaw (a + n) (by positivity) (R.opinion n x))
      (fun p ↦ ∫ y, Φ y ∂(p : Measure E))
    let Γ := fun t ↦ featureCovariance P (fun y ↦ ∫ z, Φ z ∂R.horizonMeasure n k t x y)
    Γ (Real.sqrt ((a + n + k) / k)) = C ∧
    Γ (Real.sqrt ((1 - (n : ℝ) / (n + k))⁻¹)) = ((n + k : ℝ) / (a + n + k)) • C := by
  intro P C Γ
  obtain ⟨A, _, hA⟩ := R.horizon_dirichlet_comparison ha n x hΦ hi
  obtain ⟨_, h₀, he, hz⟩ := hA k hk
  have hC : Γ (Real.sqrt ((a + n + k) / k)) = C := he.mpr (hz fun i hi' ↦
    Eventually.of_forall fun z ↦ R.horizon_identity_deficit n i Φ hΦ (h i hi') z)
  exact ⟨hC, h₀.trans (congrArg (((n + k : ℝ) / (a + n + k)) • ·) hC)⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
