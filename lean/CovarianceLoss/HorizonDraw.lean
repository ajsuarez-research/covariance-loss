import CovarianceLoss.AffineCovariance
import CovarianceLoss.HorizonCovariance
import CovarianceLoss.HorizonRescaling

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

include ha in
theorem horizonMeasure_covariance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hb : t * k ≤ a + n + k) :
    let P := continuation (R.future n) x
    let X := fun z ↦ ∫ y, Φ y ∂R.future n k z
    featureCovariance P (fun y ↦ ∫ z, Φ z ∂R.horizonMeasure n k t x y) =
      t ^ 2 • featureCovariance (P.map (withStart x k)) X := by
  intro P X
  have hX : StronglyMeasurable X := hΦ.integral_kernel
  have hX₂ : MemLp X 2 (P.map (withStart x k)) :=
    (mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi).1
  have hm := measurable_withStart (E := E) x k
  have hY := (memLp_map_measure_iff hX.aestronglyMeasurable hm.aemeasurable).1 hX₂
  have hi' : MemLp Φ 2 (R.future n k ∘ₘ P.map (withStart x k)) := by
    unfold P
    rwa [R.continuation_forecast_mixture ha]
  have hj := Measure.ae_integrable_of_integrable_comp (hi'.integrable (by norm_num))
  have he : featureCovariance (P.map (withStart x k)) X =
      featureCovariance P (X ∘ withStart x k) := by
    unfold featureCovariance
    rw [Measure.map_map hX.measurable hm]
  rw [he]
  apply featureCovariance_affine (hX.measurable.comp hm) hY (∫ z, Φ z ∂R.opinion n x) t
  filter_upwards [ae_of_ae_map hm.aemeasurable hj] with y hy
  exact (R.horizonMeasure_integral ha n k ht hb x y (hi.integrable (by norm_num)) hy).2

include ha in
theorem horizon_draws (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let D := fun i z ↦ kernelDeficit (R.future n i z) ((R.futureSmoothing n i).sectR z) Φ
    let C := featureCovariance (R.opinion n x) Φ
    let v := featureVariance (R.opinion n x) Φ
    ∃ A : ℕ → H →L[ℝ] H, (∀ i, (A i).IsPositive ∧ TraceNormLE (A i) v) ∧
      (∀ i u w, Integrable (fun z ↦ ⟪D i z u, w⟫) (P i) ∧
        ⟪A i u, w⟫ = ∫ z, ⟪D i z u, w⟫ ∂P i) ∧
      ∀ k : ℕ, 0 < k →
        let F := ∑ i ∈ Finset.range k, ((a + n + i + 1) * (a + n + i + 2))⁻¹ • A i
        let Γ := fun t ↦ featureCovariance (continuation (R.future n) x)
          (fun y ↦ ∫ z, Φ z ∂R.horizonMeasure n k t x y)
        let T := (a + n + 1)⁻¹ • C - ((a + n + k + 1) / k) • F
        F.IsPositive ∧ TraceNormLE F (v / (a + n + 1) - v / (a + n + k + 1)) ∧
        Γ (Real.sqrt ((a + n + k) / k)) = T ∧
        Γ (Real.sqrt ((1 - (n : ℝ) / (n + k))⁻¹)) = ((n + k : ℝ) / (a + n + k)) • T := by
  intro P D C v
  obtain ⟨A, hA, hD, h⟩ := R.horizon_covariance ha n x hΦ hi
  refine ⟨A, hA, hD, ?_⟩
  intro k hk F Γ T
  obtain ⟨hp, ht, _, hu, hw⟩ := h k hk
  obtain ⟨he, hg, hj⟩ := horizon_factors ha n k hk
  refine ⟨hp, ht, ?_, ?_⟩
  · unfold Γ
    rw [R.horizonMeasure_covariance ha n x hΦ hi k (Real.sqrt_nonneg _) hj,
      Real.sq_sqrt (by positivity)]
    exact hu
  · unfold Γ
    rw [he, R.horizonMeasure_covariance ha n x hΦ hi k (Real.sqrt_nonneg _) hg,
      Real.sq_sqrt (by positivity)]
    exact hw

end CovarianceLoss.GaussianInterval.HarmonicRule
