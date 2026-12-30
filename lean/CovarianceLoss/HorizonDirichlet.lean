import CovarianceLoss.HorizonDraw
import CovarianceLoss.TotalCovariance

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
theorem horizon_total_covariance (n : ℕ) (x : Fin n → E)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let P := (continuation (R.future n) x).map (withStart x k)
    let Q := R.future n k
    let X := fun z ↦ ∫ y, Φ y ∂Q z
    let Γ := featureCovariance P X
    let A := featureCovariance (R.opinion n x) Φ - Γ
    MemLp X 2 P ∧ TraceNormLE Γ (featureVariance P X) ∧ A.IsPositive ∧
      TraceNormLE A (∫ z, featureVariance (Q z) Φ ∂P) ∧
      ∀ u v, Integrable (fun z ↦ ⟪featureCovariance (Q z) Φ u, v⟫) P ∧
        ⟪A u, v⟫ = ∫ z, ⟪featureCovariance (Q z) Φ u, v⟫ ∂P :=
  mixture_featureCovariance (R.continuation_forecast_mixture ha n x k) hi

include ha in
theorem horizon_dirichlet_comparison (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let P := continuation (R.future n) x
    let D := fun i z ↦ kernelDeficit (R.future n i z) ((R.futureSmoothing n i).sectR z) Φ
    let C := featureCovariance (stickLaw (a + n) (by positivity) (R.opinion n x))
      (fun p ↦ ∫ y, Φ y ∂(p : Measure E))
    ∃ A : ℕ → H →L[ℝ] H,
      (∀ i u w, ⟪A i u, w⟫ = ∫ z, ⟪D i z u, w⟫ ∂P.map (withStart x i)) ∧
      ∀ k : ℕ, 0 < k →
        let F := ∑ i ∈ Finset.range k, ((a + n + i + 1) * (a + n + i + 2))⁻¹ • A i
        let Γ := fun t ↦ featureCovariance P (fun y ↦ ∫ z, Φ z ∂R.horizonMeasure n k t x y)
        let G := Γ (Real.sqrt ((a + n + k) / k))
        G = C - ((a + n + k + 1) / k) • F ∧
        Γ (Real.sqrt ((1 - (n : ℝ) / (n + k))⁻¹)) = ((n + k : ℝ) / (a + n + k)) • G ∧
        (G = C ↔ F = 0) ∧
        ((∀ i < k, ∀ᵐ z ∂P.map (withStart x i), D i z = 0) → F = 0) := by
  intro P D C
  obtain ⟨A, _, hD, h⟩ := R.horizon_draws ha n x hΦ hi
  have hc : C = (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ := by
    simpa only [C, evaluation_apply] using featureCovariance_beta
      (s := a + n) (by positivity) (stickLaw_beta _ (R.opinion n x)) hΦ hi
  refine ⟨A, fun i u w ↦ (hD i u w).2, ?_⟩
  intro k hk F Γ G
  obtain ⟨_, _, hu, hw⟩ := h k hk
  have he : G = C - ((a + n + k + 1) / k) • F :=
    hu.trans (congrArg (fun Z ↦ Z - ((a + n + k + 1) / k) • F) hc.symm)
  refine ⟨he, hw.trans (congrArg (((n + k : ℝ) / (a + n + k)) • ·) hu.symm), ?_, ?_⟩
  · rw [he, sub_eq_self, smul_eq_zero]
    exact or_iff_right (by positivity)
  · intro hz
    apply Finset.sum_eq_zero
    intro i hi'
    suffices A i = 0 by rw [this, smul_zero]
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    change ⟪A i u, v⟫ = ⟪(0 : H), v⟫
    rw [(hD i u v).2, inner_zero_left]
    apply integral_eq_zero_of_ae
    filter_upwards [hz i (Finset.mem_range.mp hi')] with z hZ
    change ⟪D i z u, v⟫ = 0
    simp [hZ]

end CovarianceLoss.GaussianInterval.HarmonicRule
