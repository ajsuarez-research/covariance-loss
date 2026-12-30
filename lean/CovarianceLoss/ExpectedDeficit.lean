import CovarianceLoss.CovarianceTail

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Ω → H →L[ℝ] H}

theorem weak_integral_positive {A : H →L[ℝ] H} (h : ∀ᵐ z ∂P, (D z).IsPositive)
    (he : ∀ u v, ⟪A u, v⟫ = ∫ z, ⟪D z u, v⟫ ∂P) : A.IsPositive := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪A u, v⟫ = ⟪u, A v⟫
    rw [real_inner_comm (A v) u, he, he]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    exact (hz.1 u v).trans (real_inner_comm _ _)
  · change 0 ≤ ⟪A u, u⟫
    rw [he]
    exact integral_nonneg_of_ae (h.mono fun z hz ↦ hz.2 u)

theorem integrable_polarized (h : ∀ᵐ z ∂P, (D z).IsPositive)
    (hi : ∀ u, Integrable (fun z ↦ ⟪D z u, u⟫) P) (u v : H) :
    Integrable (fun z ↦ ⟪D z u, v⟫) P := by
  refine ((((hi (u + v)).sub (hi u)).sub (hi v)).div_const 2).congr ?_
  filter_upwards [h] with z hz
  exact (real_polarize _ hz u v).symm

variable {E : Type*} [MeasurableSpace E] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {q : Measure E} [IsProbabilityMeasure q]
  {Φ : E → H} [IsProbabilityMeasure P] {Q : Kernel Ω E} [IsMarkovKernel Q]
  {R : Ω → Kernel E E} [∀ ω, IsMarkovKernel (R ω)]

theorem positive_expected_deficit (hm : Q ∘ₘ P = q) (hinv : ∀ z, R z ∘ₘ Q z = Q z)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (hd : ∀ u : H, Integrable (fun z ↦ kernelLoss (Q z) (R z) (fun y ↦ ⟪u, Φ y⟫)) P) :
    let D := fun z ↦ kernelDeficit (Q z) (R z) Φ
    ∃ A : H →L[ℝ] H, A.IsPositive ∧ TraceNormLE A (featureVariance q Φ) ∧
      (∀ u v, Integrable (fun z ↦ ⟪D z u, v⟫) P ∧ ⟪A u, v⟫ = ∫ z, ⟪D z u, v⟫ ∂P) ∧
      ∀ u, ⟪A u, u⟫ = ∫ z, kernelLoss (Q z) (R z) (fun y ↦ ⟪u, Φ y⟫) ∂P := by
  intro D
  have hi' : MemLp Φ 2 (Q ∘ₘ P) := by rwa [hm]
  have hr : ∀ᵐ z ∂P, MemLp Φ 2 (Q z) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi'.norm.integrable_sq] with z hz
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hz
  have hpos : ∀ᵐ z ∂P, (D z).IsPositive :=
    hr.mono fun z hz ↦ kernelDeficit_positive (hinv z) hz
  have heq (u : H) : (fun z ↦ ⟪D z u, u⟫) =ᵐ[P]
      fun z ↦ kernelLoss (Q z) (R z) (fun y ↦ ⟪u, Φ y⟫) :=
    hr.mono fun z hz ↦ kernelDeficit_diagonal (hinv z) hz u
  have hiD := integrable_polarized hpos fun u ↦ (hd u).congr (heq u).symm
  obtain ⟨A, he, ht⟩ := expected_kernelDeficit (R := R) hm (Eventually.of_forall hinv) hΦ hi hiD
  exact ⟨A, weak_integral_positive hpos he, ht, fun u v ↦ ⟨hiD u v, he u v⟩,
    fun u ↦ (he u u).trans (integral_congr_ae (heq u))⟩

end CovarianceLoss.HilbertCoupling
