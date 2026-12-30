import CovarianceLoss.BergerCorollary.BrownianFunctional
import CovarianceLoss.GaussianProjections

















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter LocalizedSampling SpectralCollapse HilbertCoupling
  ExternalLimit
open scoped Topology RealInnerProductSpace NNReal

section Law

variable {Ω H ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
  {S Λ : H →L[ℝ] H} {W : ℝ → Ω → H} {τ κ : ℝ}

omit [SecondCountableTopology H] in
 
theorem norm_algPow_add_one_le
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) : ‖algPow (Λ + 1) s‖ ≤ 1 * s ^ (2 * κ + 1 / 2) := by
  have h := norm_algPow_shift_le hΛ (-1) hs
  rw [neg_smul, one_smul, sub_neg_eq_add, show 2 * κ - 1 / 2 - -1 = 2 * κ + 1 / 2 by ring] at h
  rwa [one_mul]

 
theorem ae_inner_bergerFunctional (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (u : H) :
    ∀ᵐ ω ∂P, ⟪u, bergerFunctional Λ W ω⟫ =
      ∫ s, ⟪endpointWeight (Λ + 1) u s, W s ω⟫ ∂endpointMeasure := by
  have hw := integrable_endpointWeight (show 1 / 2 < 2 * κ + 1 / 2 by linarith [hκ.1])
    (fun s hs => norm_algPow_add_one_le hΛ hs) u
  filter_upwards [(hW.integrable_weighted (stronglyMeasurable_endpointWeight (Λ + 1) u)
    ae_endpointMeasure hw).prod_left_ae, ae_integrable_integrand b hW hτ hκ hΛ] with ω h1 h2
  have h1' : Integrable (fun s => ⟪endpointWeight (Λ + 1) u s, W s ω⟫) endpointMeasure := h1
  unfold endpointMeasure at h1' ⊢
  rw [integral_add_measure h1'.left_of_add_measure h1'.right_of_add_measure, integral_dirac,
    endpointWeight, ite_eq_left rfl]
  have h3 : ∫ s in Set.Ioo (0 : ℝ) 1, ⟪endpointWeight (Λ + 1) u s, W s ω⟫ =
      ∫ s in Set.Ioo (0 : ℝ) 1, -⟪star Λ u, algPow (Λ - 1) s (W s ω)⟫ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [endpointWeight, ite_eq_right hs.2.ne, inner_neg_left, inner_star_apply,
      add_sub_cancel_right]
    rfl
  rw [h3, integral_neg, integral_inner h2, inner_star_apply, bergerFunctional, inner_sub_right,
    sub_eq_add_neg]

omit [SecondCountableTopology H] in
 
theorem integral_sq_bergerFunctional (hW : BrownianMoments P S W)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (u : H) :
    ∫ ω, (∫ s, ⟪endpointWeight (Λ + 1) u s, W s ω⟫ ∂endpointMeasure) ^ 2 ∂P =
      Scheme.limitVariance (Λ + 1) S u := by
  have hρ : 1 / 2 < 2 * κ + 1 / 2 := by linarith [hκ.1]
  have hA : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow (Λ + 1) s‖ ≤ 1 * s ^ (2 * κ + 1 / 2) :=
    fun s hs => norm_algPow_add_one_le hΛ hs
  rw [hW.integral_sq (stronglyMeasurable_endpointWeight _ u) ae_endpointMeasure
    (integrable_endpointWeight hρ hA u), Scheme.limitVariance, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [integral_tail_endpointWeight hρ hA u hr]
  rfl

variable [MeasurableSpace H] [BorelSpace H]



theorem map_inner_bergerFunctional (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (u : H) :
    P.map (fun ω => ⟪u, bergerFunctional Λ W ω⟫) =
      gaussianReal 0 (Scheme.limitVariance (Λ + 1) S u).toNNReal := by
  have h1 := map_integral_weighted hW hG (stronglyMeasurable_endpointWeight (Λ + 1) u)
    ae_endpointMeasure (integrable_endpointWeight (show 1 / 2 < 2 * κ + 1 / 2 by linarith [hκ.1])
      (fun s hs => norm_algPow_add_one_le hΛ hs) u)
  rw [Measure.map_congr (ae_inner_bergerFunctional b hW hτ hκ hΛ u), h1,
    integral_sq_bergerFunctional hW hκ hΛ u]

 
theorem isGaussian_bergerFunctional (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) :
    ∃ N : ProbabilityMeasure H, (N : Measure H) = P.map (bergerFunctional Λ W) ∧
      IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
        ∀ u, ⟪featureCovariance (N : Measure H) id u, u⟫ = Scheme.limitVariance (Λ + 1) S u := by
  have hm := (stronglyMeasurable_bergerFunctional hW Λ).measurable
  have hP : IsProbabilityMeasure (P.map (bergerFunctional Λ W)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨⟨P.map (bergerFunctional Λ W), hP⟩, rfl, ?_⟩
  have h0 (u : H) : 0 ≤ Scheme.limitVariance (Λ + 1) S u := by
    rw [← integral_sq_bergerFunctional hW hκ hΛ u]
    exact integral_nonneg fun ω => sq_nonneg _
  have h1 (u : H) : (P.map (bergerFunctional Λ W)).map (fun x => ⟪u, x⟫) =
      gaussianReal 0 (Scheme.limitVariance (Λ + 1) S u).toNNReal := by
    rw [Measure.map_map (by fun_prop) hm]
    exact map_inner_bergerFunctional b hW hG hτ hκ hΛ u
  obtain ⟨h2, h3, h4⟩ := centered_of_inner_gaussian
    (G := (⟨P.map (bergerFunctional Λ W), hP⟩ : ProbabilityMeasure H)) h1
  refine ⟨h2, h3, fun u => ?_⟩
  rw [h4, Real.coe_toNNReal _ (h0 u)]

end Law

section Scalar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : H →L[ℝ] H} {c : ℝ}

 
theorem algPow_smul_one {s : ℝ} (hs : 0 < s) :
    algPow (c • (1 : H →L[ℝ] H)) s = s ^ c • 1 := by
  have h := algPow_sub_smul_one (0 : H →L[ℝ] H) (-c) hs
  have e : algPow (0 : H →L[ℝ] H) s = 1 := by
    rw [algPow, smul_zero, NormedSpace.exp_zero]
  rwa [zero_sub, neg_smul, neg_neg, neg_neg, e] at h

 
theorem limitVariance_smul_one (hc : 1 / 2 < c) (u : H) :
    Scheme.limitVariance (c • (1 : H →L[ℝ] H)) S u = ⟪u, S u⟫ / (2 * c - 1) := by
  have h1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, covarianceIntegrand (c • (1 : H →L[ℝ] H)) S u s =
      ⟪u, S u⟫ * s ^ (2 * c - 2) := by
    intro s hs
    have e1 : c • (1 : H →L[ℝ] H) - 1 = (c - 1) • 1 := by rw [sub_smul, one_smul]
    have e2 : star (s ^ (c - 1) • (1 : H →L[ℝ] H)) u = s ^ (c - 1) • u := by
      rw [star_smul, star_one, star_trivial]
      rfl
    have e3 : s ^ (c - 1) * s ^ (c - 1) = s ^ (2 * c - 2) := by
      rw [← Real.rpow_add hs.1]
      congr 1
      ring
    rw [covarianceIntegrand, e1, algPow_smul_one hs.1, sandwichForm, e2, map_smul,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, e3, mul_comm]
  rw [Scheme.limitVariance, setIntegral_congr_fun measurableSet_Ioc h1, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
    show 2 * c - 2 + 1 = 2 * c - 1 by ring, mul_one_div]

end Scalar

end CovarianceLoss.BergerCorollary
