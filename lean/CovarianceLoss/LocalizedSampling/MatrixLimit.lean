import CovarianceLoss.ExternalLimit.MatrixLimit
import CovarianceLoss.LocalizedSampling.Coordinates
import Probability.Spectral














namespace CovarianceLoss.LocalizedSampling

open Filter MeasureTheory ProbabilityTheory SpectralCollapse ExternalLimit CovarianceOrder Matrix
open scoped Topology RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
 
theorem exists_half_lt_re {A : Matrix m m ℝ} [DecidableEq m]
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∃ ρ' : ℝ, 1 / 2 < ρ' ∧ ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re := by
  simpa [one_div] using Agreement.Probability.exists_lt_re_spectrum hs

section Variance

open scoped Matrix.Norms.Frobenius
open Set (Ioi)

noncomputable local instance : ContinuousENorm (Matrix m m ℝ) :=
  (fun (Y : Type _) [NormedAddCommGroup Y] => (inferInstance : ContinuousENorm Y)) (Matrix m m ℝ)

local instance : TopologicalSpace.PseudoMetrizableSpace (Matrix m m ℝ) :=
  (fun (Y : Type _) [NormedAddCommGroup Y] =>
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace Y)) (Matrix m m ℝ)

 
theorem integrableOn_lyapunov (B Q : Matrix m m ℝ)
    (hs : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) :
    IntegrableOn (fun t : ℝ =>
      NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-Bᵀ))) (Ioi 0) := by
  obtain ⟨K, b, hK, hb, hE⟩ := exp_decay B hs
  have hF (t : ℝ) : NormedSpace.exp (t • (-Bᵀ)) = (NormedSpace.exp (t • (-B)))ᵀ := by
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
  have hC (M : Matrix m m ℝ) : Continuous fun t : ℝ => NormedSpace.exp (t • M) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const M t).continuousAt
  refine ((integrableOn_exp_mul_Ioi (show 2 * b < 0 by linarith) 0).integrable.const_mul
    (K * K * ‖Q‖)).mono' (((hC _).mul continuous_const).mul (hC _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he : ‖NormedSpace.exp (t • (-B))‖ ≤ K * Real.exp (b * t) := hE t (le_of_lt ht)
  rw [hF, show 2 * b * t = b * t + b * t by ring, Real.exp_add]
  calc ‖NormedSpace.exp (t • (-B)) * Q * (NormedSpace.exp (t • (-B)))ᵀ‖
      ≤ ‖NormedSpace.exp (t • (-B))‖ * ‖Q‖ * ‖(NormedSpace.exp (t • (-B)))ᵀ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ K * Real.exp (b * t) * ‖Q‖ * (K * Real.exp (b * t)) := by
        rw [Matrix.frobenius_norm_transpose]
        gcongr
    _ = _ := by ring

 
theorem quadForm_lyapunov {B Q V : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) (hV : B * V + V * Bᵀ = Q)
    (w : m → ℝ) :
    w ⬝ᵥ V *ᵥ w = ∫ t in Ioi (0 : ℝ),
      w ⬝ᵥ (NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-Bᵀ))) *ᵥ w := by
  set φ : Matrix m m ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => w ⬝ᵥ M *ᵥ w
      map_add' := fun M M' => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] } with hφ
  have h := (LinearMap.toContinuousLinearMap φ).integral_comp_comm (integrableOn_lyapunov B Q hs)
  have h2 : V = _ := stable_integral B V Q hs hV
  calc w ⬝ᵥ V *ᵥ w = φ V := rfl
    _ = _ := by
        nth_rw 1 [h2]
        exact h.symm

end Variance

 
theorem toEuclideanCLM_exp (M : Matrix m m ℝ) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (toEuclideanCLM (n := m) (𝕜 := ℝ) M) := by
  have h := toEuclideanCLM_algPow M (Real.exp 1)
  simpa only [algPow, Real.log_exp, one_smul] using h

 
theorem limitVariance_eq {A Γ V : Matrix m m ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (u : EuclideanSpace ℝ m) :
    Scheme.limitVariance (toEuclideanCLM (n := m) (𝕜 := ℝ) A) (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
      u = u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
  rw [Scheme.limitVariance, integral_sandwichForm_eq,
    quadForm_lyapunov (lyapunovShift_spectrum_re hA) hV]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have e1 : t • -(toEuclideanCLM (n := m) (𝕜 := ℝ) A -
      (2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)) =
        toEuclideanCLM (n := m) (𝕜 := ℝ) (t • (-lyapunovShift A)) := by
    rw [map_smul, map_neg, lyapunovShift, map_sub, map_smul, map_one]
  have e2 : (NormedSpace.exp (t • (-lyapunovShift A)))ᵀ =
      NormedSpace.exp (t • (-(lyapunovShift A)ᵀ)) := by
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
  change sandwichForm _ _ _ = _
  rw [e1, ← toEuclideanCLM_exp, sandwichForm_eq_inner, ← toEuclideanCLM_transpose, ← map_mul,
    ← map_mul, inner_toEuclideanCLM, e2]

 
theorem posDef_of_lyapunov {B V Γ : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) (hV : B * V + V * Bᵀ = Γ)
    (hΓ : Γ.PosDef) : V.PosDef := by
  have hpsd : V.PosSemidef := stable_pos B V Γ hs hV hΓ.posSemidef
  have hVt : Vᵀ = V := by
    have h := hpsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  refine posDef_iff_posSemidef_and_mulVec_injective.2 ⟨hpsd, fun x y hxy => ?_⟩
  have h0 : V *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
  by_contra hne
  have h1 : 0 < (x - y) ⬝ᵥ Γ *ᵥ (x - y) := by
    have h := hΓ.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rwa [star_trivial] at h
  rw [← hV, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_zero, zero_add,
    dotProduct_mulVec, ← mulVec_transpose, hVt, h0, zero_dotProduct] at h1
  exact lt_irrefl _ h1

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ V : Matrix m m ℝ}

 
theorem tendsto_law_inner_of_spectrum
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A)))
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => (μ.map fun ω => √n * ⟪u, S.state n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (u.ofLp ⬝ᵥ V *ᵥ u.ofLp).toNNReal).toProbabilityMeasure) := by
  obtain ⟨ρ', hρ', hAρ⟩ := exists_half_lt_re hA
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hAρ
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG
  have h := tendsto_law_inner_of_conj C ha hTT' hT'T (by simpa using hρ')
    (coercive_coordinates hco hTT' hin) hlim u
  rwa [limitVariance_eq hA hV] at h






theorem tendstoInDistribution_state
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A)))
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (hΓ : Γ.PosSemidef) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.state n ω) atTop id
      (fun _ => μ) (multivariateGaussian 0 V) := by
  have hVpsd : V.PosSemidef := stable_pos _ V Γ (lyapunovShift_spectrum_re hA) hV hΓ
  have hnn (u : EuclideanSpace ℝ m) : 0 ≤ u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
    have h := hVpsd.dotProduct_mulVec_nonneg u.ofLp
    rwa [star_trivial] at h
  have hm (n : ℕ) : Measurable fun ω => √(n : ℝ) • S.state n ω :=
    (((S.stronglyMeasurable_state n).mono (ℱ.le n)).const_smul (√(n : ℝ))).measurable
  have hmi (t : EuclideanSpace ℝ m) (n : ℕ) : Measurable fun ω => √(n : ℝ) * ⟪t, S.state n ω⟫ :=
    ((stronglyMeasurable_const.inner
      ((S.stronglyMeasurable_state n).mono (ℱ.le n))).const_mul _).measurable
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
    fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (tendsto_law_inner_of_spectrum C ha hA hlim hV t) 1
  simp only [Measure.coe_toProbabilityMeasure] at h1
  have h2 : charFun (gaussianReal 0 (t.ofLp ⬝ᵥ V *ᵥ t.ofLp).toNNReal) 1 =
      charFun ((multivariateGaussian 0 V).map id) t := by
    rw [Measure.map_id, charFun_multivariateGaussian hVpsd, charFun_gaussianReal,
      Real.coe_toNNReal _ (hnn t)]
    simp
  rw [← h2]
  refine h1.congr fun n => ?_
  rw [charFun_apply_real, charFun_apply, integral_map (hmi t n).aemeasurable (by fun_prop),
    integral_map (hm n).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Complex.ofReal_one, one_mul, real_inner_smul_left, real_inner_comm]

end Scheme

end CovarianceLoss.LocalizedSampling
