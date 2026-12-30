import CovarianceLoss.HorizonIdentity
import CovarianceLoss.HorizonOperators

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
theorem horizon_covariance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let X := fun i z ↦ ∫ y, Φ y ∂R.future n i z
    let D := fun i z ↦ kernelDeficit (R.future n i z) ((R.futureSmoothing n i).sectR z) Φ
    let C := featureCovariance (R.opinion n x) Φ
    let v := featureVariance (R.opinion n x) Φ
    ∃ A : ℕ → H →L[ℝ] H, (∀ i, (A i).IsPositive ∧ TraceNormLE (A i) v) ∧
      (∀ i u w, Integrable (fun z ↦ ⟪D i z u, w⟫) (P i) ∧
        ⟪A i u, w⟫ = ∫ z, ⟪D i z u, w⟫ ∂P i) ∧
      ∀ k : ℕ, 0 < k →
        let F := ∑ i ∈ Finset.range k, ((a + n + i + 1) * (a + n + i + 2))⁻¹ • A i
        let Γ := featureCovariance (P k) (X k)
        let T := (a + n + 1)⁻¹ • C - ((a + n + k + 1) / k) • F
        F.IsPositive ∧ TraceNormLE F (v / (a + n + 1) - v / (a + n + k + 1)) ∧
        TraceNormLE Γ (featureVariance (P k) (X k)) ∧
        ((a + n + k) / k) • Γ = T ∧
        ((n + k : ℝ) / k) • Γ = ((n + k : ℝ) / (a + n + k)) • T := by
  intro P X D C v
  choose A hp hb he hd using fun i ↦ R.continuation_expected_deficit ha n x i hΦ hi
  refine ⟨A, fun i ↦ ⟨hp i, hb i⟩, he, ?_⟩
  intro k hk F Γ T
  obtain ⟨hF, ht, hf⟩ := prefix_deficit_bounds (show 0 < a + n by positivity) hp hb k
  have hΓ := featureCovariance_positive (P k) (X k)
  have hX : MemLp (X k) 2 (P k) :=
    (mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi).1
  refine ⟨hF, ht, traceNormLE_of_positive hΓ (fun _ _ b ↦ featureCovariance_trace b hX), ?_⟩
  have hu (u : H) : (a + n + k) / (a + n + k + 1) * ⟪Γ u, u⟫ =
      ⟪C u, u⟫ / (a + n + 1) - ⟪C u, u⟫ / (a + n + k + 1) - ⟪F u, u⟫ := by
    unfold F
    rw [hf]
    simp_rw [hd]
    exact R.continuation_horizon_diagonal ha n x hΦ hi k u
  have hr := finite_covariance_factors (featureCovariance_positive _ _) hΓ hF ha n k hk hu
  rw [Nat.cast_add] at hr
  exact hr

end CovarianceLoss.GaussianInterval.HarmonicRule
