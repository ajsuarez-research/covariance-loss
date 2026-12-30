import CovarianceLoss.LocalizedSampling.BergerLimit
import CovarianceLoss.LocalizedSampling.GaussianPath













namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Function Set Matrix SpectralCollapse ExternalLimit
  CovarianceOrder
open scoped Topology RealInnerProductSpace

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

section Measurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A Γ : H →L[ℝ] H} {W : ℝ → Ω' → H}

omit [IsProbabilityMeasure P] in
 
theorem stronglyMeasurable_bergerLimit (hW : BrownianMoments P Γ W) :
    StronglyMeasurable (bergerLimit A W) := by
  have h1 : StronglyMeasurable fun z : Ω' × ℝ => algPow (A - 1 - 1) z.2 (W z.2 z.1) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (((stronglyMeasurable_algPow (A - 1 - 1)).comp_measurable measurable_snd).prodMk
        (hW.measurable.comp_measurable measurable_swap))
  exact (hW.measurable.comp_measurable measurable_prodMk_left).sub
    ((A - 1).continuous.comp_stronglyMeasurable h1.integral_prod_right')

end Measurability

variable {m : Type*} [Fintype m] [DecidableEq m] {A Γ V : Matrix m m ℝ}
  {W : ℝ → Ω' → EuclideanSpace ℝ m}

 
theorem map_inner_bergerLimit
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hG : IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => W s) P)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (u : EuclideanSpace ℝ m) :
    P.map (fun ω => ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫) =
      gaussianReal 0 (u.ofLp ⬝ᵥ V *ᵥ u.ofLp).toNNReal := by
  obtain ⟨ρ', hρ', hAρ⟩ := exists_half_lt_re hs
  obtain ⟨C, hC⟩ := exists_norm_algPow_le hAρ
  have h1 := ae_inner_bergerLimit hW hρ' hC u
  have h2 := map_integral_weighted hW hG (stronglyMeasurable_endpointWeight _ u)
    ae_endpointMeasure (integrable_endpointWeight hρ' hC u)
  rw [Measure.map_congr h1, h2, ← (moments_bergerLimit hW hs hV u).2]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω hω
  rw [hω]





theorem map_bergerLimit
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hG : IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => W s) P)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (hΓ : Γ.PosSemidef) :
    P.map (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W) = multivariateGaussian 0 V := by
  have hVpsd : V.PosSemidef := stable_pos _ V Γ (lyapunovShift_spectrum_re hs) hV hΓ
  have hm :=
    (stronglyMeasurable_bergerLimit (A := toEuclideanCLM (n := m) (𝕜 := ℝ) A) hW).measurable
  have hP : IsProbabilityMeasure (P.map (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hnn : 0 ≤ t.ofLp ⬝ᵥ V *ᵥ t.ofLp := by
    have h := hVpsd.dotProduct_mulVec_nonneg t.ofLp
    rwa [star_trivial] at h
  have hmi : Measurable fun ω => ⟪t, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫ :=
    (innerSL ℝ t).continuous.measurable.comp hm
  have h1 : charFun (P.map fun ω => ⟪t, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫) 1 =
      charFun (P.map (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W)) t := by
    rw [charFun_apply_real, charFun_apply, integral_map hmi.aemeasurable (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [Complex.ofReal_one, one_mul, real_inner_comm]
  rw [← h1, map_inner_bergerLimit hW hG hs hV t, charFun_multivariateGaussian hVpsd,
    charFun_gaussianReal, Real.coe_toNNReal _ hnn]
  simp

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a}



theorem tendstoInDistribution_bergerLimit
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosSemidef)
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hG : IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => W s) P) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.shiftedState (n + 1) ω) atTop
      (bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W) (fun _ => μ) P := by
  obtain ⟨V, hV, -⟩ := stable_unique (lyapunovShift A) Γ (lyapunovShift_spectrum_re hA)
  have h := tendstoInDistribution_state C ha hA hlim hV hΓ
  have hm :=
    (stronglyMeasurable_bergerLimit (A := toEuclideanCLM (n := m) (𝕜 := ℝ) A) hW).measurable
  refine TendstoInDistribution.of_tendsto_charFun h.forall_aemeasurable hm.aemeasurable fun t => ?_
  have h1 := h.tendsto_charFun t
  rw [Measure.map_id] at h1
  rw [map_bergerLimit hW hG hA hV hΓ]
  exact h1

end Scheme

end CovarianceLoss.LocalizedSampling
