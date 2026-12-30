import CovarianceLoss.MeanCovariance
import CovarianceLoss.ExpectedDeficit

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Q : Kernel Ω E} [IsMarkovKernel Q] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

theorem mixture_covariance_diagonal (hm : Q ∘ₘ μ = q) (hi : MemLp Φ 2 q) (u : H) :
    let X := fun z ↦ ∫ y, Φ y ∂Q z
    Integrable (fun z ↦ ⟪featureCovariance (Q z) Φ u, u⟫) μ ∧
    (∫ z, ⟪featureCovariance (Q z) Φ u, u⟫ ∂μ) =
      ⟪featureCovariance q Φ u, u⟫ - ⟪featureCovariance μ X u, u⟫ := by
  intro X
  have hi' : MemLp Φ 2 (Q ∘ₘ μ) := by rwa [hm]
  have he : (fun z ↦ ⟪featureCovariance (Q z) Φ u, u⟫) =ᵐ[μ]
      fun z ↦ featureVariance (Q z) (fun y ↦ ⟪u, Φ y⟫) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hi'.integrable (by norm_num)),
      Measure.ae_integrable_of_integrable_comp hi'.norm.integrable_sq] with z hz h₂
    exact featureCovariance_diagonal ((memLp_two_iff_integrable_sq_norm hz.1).2 h₂) u
  have hd := mixture_featureVariance hm (hi.const_inner (𝕜 := ℝ) u)
  refine ⟨hd.2.1.congr he.symm, ?_⟩
  unfold X
  rw [integral_congr_ae he, featureCovariance_diagonal hi, featureCovariance_mean_diagonal hm hi]
  exact hd.2.2.2

theorem mixture_covariance_inner (hm : Q ∘ₘ μ = q) (hi : MemLp Φ 2 q) (u v : H) :
    let X := fun z ↦ ∫ y, Φ y ∂Q z
    Integrable (fun z ↦ ⟪featureCovariance (Q z) Φ u, v⟫) μ ∧
    ⟪(featureCovariance q Φ - featureCovariance μ X) u, v⟫ =
      ∫ z, ⟪featureCovariance (Q z) Φ u, v⟫ ∂μ := by
  intro X
  let D := fun z ↦ featureCovariance (Q z) Φ
  have hp : ∀ᵐ z ∂μ, (D z).IsPositive := Eventually.of_forall fun z ↦ featureCovariance_positive _ _
  have hd := mixture_covariance_diagonal hm hi
  have h (w : H) := (hd w).1
  refine ⟨integrable_polarized hp h u v, ?_⟩
  change ⟪featureCovariance q Φ u - featureCovariance μ X u, v⟫ = _
  simp_rw [real_polarize _ (featureCovariance_positive (Q _) Φ) u v]
  have hsub : Integrable (fun z ↦ ⟪featureCovariance (Q z) Φ (u + v), u + v⟫ -
      ⟪featureCovariance (Q z) Φ u, u⟫) μ := (h (u + v)).sub (h u)
  rw [integral_div, integral_sub hsub (h v), integral_sub (h _) (h _),
    (hd _).2, (hd _).2, (hd _).2, inner_sub_left,
    real_polarize _ (featureCovariance_positive q Φ) u v,
    real_polarize _ (featureCovariance_positive μ X) u v]
  unfold X
  ring

theorem mixture_featureCovariance (hm : Q ∘ₘ μ = q) (hi : MemLp Φ 2 q) :
    let X := fun z ↦ ∫ y, Φ y ∂Q z
    let Γ := featureCovariance μ X
    let A := featureCovariance q Φ - Γ
    MemLp X 2 μ ∧ TraceNormLE Γ (featureVariance μ X) ∧ A.IsPositive ∧
      TraceNormLE A (∫ z, featureVariance (Q z) Φ ∂μ) ∧
      ∀ u v, Integrable (fun z ↦ ⟪featureCovariance (Q z) Φ u, v⟫) μ ∧
        ⟪A u, v⟫ = ∫ z, ⟪featureCovariance (Q z) Φ u, v⟫ ∂μ := by
  intro X Γ A
  obtain ⟨hX, _, _, hv⟩ := mixture_featureVariance hm hi
  have he := mixture_covariance_inner hm hi
  have hp : A.IsPositive := weak_integral_positive
    (D := fun z ↦ featureCovariance (Q z) Φ)
    (P := μ) (Eventually.of_forall fun z ↦ featureCovariance_positive _ _)
    (fun u v ↦ (he u v).2)
  refine ⟨hX, traceNormLE_of_positive (featureCovariance_positive _ _)
    (fun _ _ b ↦ featureCovariance_trace b hX), hp, ?_, he⟩
  rw [hv]
  apply traceNormLE_of_positive hp
  intro s _ b
  change HasSum (fun i ↦ ⟪featureCovariance q Φ (b i) - Γ (b i), b i⟫) _
  simp_rw [inner_sub_left]
  exact (featureCovariance_trace b hi).sub (featureCovariance_trace b hX)

end CovarianceLoss.HilbertCoupling
