import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CovarianceLoss.LyapunovIntegral
import CovarianceLoss.ExternalLimit.Conjugation














namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal MatrixOrder

universe u

section Coordinates

variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}

theorem toEuclideanCLM_transpose (A : Matrix m m ℝ) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) Aᵀ = star (toEuclideanCLM (n := m) (𝕜 := ℝ) A) := by
  rw [← map_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

 
theorem det_ne_zero_of_lyapunov {X : Matrix m m ℝ} (hXt : Xᵀ = X)
    (hX : A * X + X * Aᵀ - X = 1) : X.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : v ⬝ᵥ ((A * X + X * Aᵀ - X) *ᵥ v) = 0 := by
    rw [sub_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hXv, mulVec_zero, zero_add,
      sub_zero, dotProduct_mulVec, ← mulVec_transpose, hXt, hXv, zero_dotProduct]
  rw [hX, one_mulVec] at h1
  exact hv (dotProduct_self_eq_zero.1 h1)




theorem exists_coercive_coordinates
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∃ (ρ' : ℝ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m), 1 / 2 < ρ' ∧ T * T' = 1 ∧
      T' * T = 1 ∧
        ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, (T' * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T) x⟫ := by
  have hs := lyapunovShift_spectrum_re hA
  obtain ⟨X, hX, -⟩ := stable_unique (lyapunovShift A) 1 hs
  have hX' : A * X + X * Aᵀ - X = 1 := by
    rw [← lyapunovShift_mul_add_mul_transpose]
    exact hX
  have hpsd : X.PosSemidef := stable_pos (lyapunovShift A) X 1 hs hX PosSemidef.one
  have hXt : Xᵀ = X := by
    have h := hpsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hdet := det_ne_zero_of_lyapunov hXt hX'
  obtain ⟨C, hC⟩ : ∃ C, C = CFC.sqrt X := ⟨_, rfl⟩
  have hCC : C * C = X := by
    rw [hC]
    exact CFC.sqrt_mul_sqrt_self X hpsd.nonneg
  have hCs : star C = C := by
    rw [hC]
    exact (CFC.sqrt_nonneg X).isSelfAdjoint
  have hCdet : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hdet
    rw [← hCC, det_mul, h0, mul_zero]
  have hTT' : toEuclideanCLM (n := m) (𝕜 := ℝ) C * toEuclideanCLM (n := m) (𝕜 := ℝ) C⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hCdet, map_one]
  have hT'T : toEuclideanCLM (n := m) (𝕜 := ℝ) C⁻¹ * toEuclideanCLM (n := m) (𝕜 := ℝ) C = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hCdet, map_one]
  have hXop : toEuclideanCLM (n := m) (𝕜 := ℝ) X =
      toEuclideanCLM (n := m) (𝕜 := ℝ) C * star (toEuclideanCLM (n := m) (𝕜 := ℝ) C) := by
    rw [← map_star, hCs, ← map_mul, hCC]
  have hL : toEuclideanCLM (n := m) (𝕜 := ℝ) A * toEuclideanCLM (n := m) (𝕜 := ℝ) X +
      toEuclideanCLM (n := m) (𝕜 := ℝ) X * star (toEuclideanCLM (n := m) (𝕜 := ℝ) A) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) X = 1 := by
    rw [← toEuclideanCLM_transpose, ← map_mul, ← map_mul, ← map_add, ← map_sub, hX', map_one]
  refine ⟨1 / 2 + 1 / (2 * (‖toEuclideanCLM (n := m) (𝕜 := ℝ) C‖ ^ 2 + 1)), _, _, ?_, hTT', hT'T,
    fun x => coercive_conj hT'T hXop hL x⟩
  have h : 0 < 1 / (2 * (‖toEuclideanCLM (n := m) (𝕜 := ℝ) C‖ ^ 2 + 1)) := by positivity
  linarith

end Coordinates

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {m : Type*} [Fintype m] [DecidableEq m]
  (R : GainRecursion P (EuclideanSpace ℝ m)) {A Sg V : Matrix m m ℝ}

 
theorem tendsto_law_inner_path_of_spectrum
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A)))
    (hSg : ∀ w : EuclideanSpace ℝ m, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = w.ofLp ⬝ᵥ Sg *ᵥ w.ofLp)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * Sg * Aᵀ)
    (u : EuclideanSpace ℝ m) (hu : 0 ≤ u.ofLp ⬝ᵥ V *ᵥ u.ofLp) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => √(n : ℝ) * ⟪u, R.path n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (u.ofLp ⬝ᵥ V *ᵥ u.ofLp).toNNReal).toProbabilityMeasure) := by
  obtain ⟨ρ', T, T', hρ', hTT', -, hco⟩ := exists_coercive_coordinates hA
  have hSg' : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P =
      ⟪w, toEuclideanCLM (n := m) (𝕜 := ℝ) Sg w⟫ := fun w => by
    rw [hSg, inner_toEuclideanCLM]
  have hVop : toEuclideanCLM (n := m) (𝕜 := ℝ) A * toEuclideanCLM (n := m) (𝕜 := ℝ) V +
      toEuclideanCLM (n := m) (𝕜 := ℝ) V * star (toEuclideanCLM (n := m) (𝕜 := ℝ) A) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) V =
      toEuclideanCLM (n := m) (𝕜 := ℝ) A * toEuclideanCLM (n := m) (𝕜 := ℝ) Sg *
        star (toEuclideanCLM (n := m) (𝕜 := ℝ) A) := by
    rw [← toEuclideanCLM_transpose, ← map_mul, ← map_mul, ← map_add, ← map_sub, ← map_mul,
      ← map_mul, ← lyapunovShift_mul_add_mul_transpose, hV]
  have h := tendsto_law_inner_path_of_conj R u hρ' hTT' hco hlim hSg' hVop
    (by rwa [inner_toEuclideanCLM])
  rwa [inner_toEuclideanCLM] at h




theorem tendstoInDistribution_sqrt_smul_path
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A)))
    (hSg : ∀ w : EuclideanSpace ℝ m, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = w.ofLp ⬝ᵥ Sg *ᵥ w.ofLp)
    (hpsd : Sg.PosSemidef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * Sg * Aᵀ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √(n : ℝ) • R.path n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P) (multivariateGaussian 0 V) := by
  have hVpsd : V.PosSemidef := by
    refine stable_pos (lyapunovShift A) V _ (lyapunovShift_spectrum_re hA) hV ?_
    have h := hpsd.mul_mul_conjTranspose_same A
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hnn : ∀ u : EuclideanSpace ℝ m, 0 ≤ u.ofLp ⬝ᵥ V *ᵥ u.ofLp := fun u => by
    have h := hVpsd.dotProduct_mulVec_nonneg u.ofLp
    rwa [star_trivial] at h
  have hm : ∀ n : ℕ, Measurable fun ω => √(n : ℝ) • R.path n ω := fun n =>
    ((R.stronglyMeasurable_path n).const_smul (√(n : ℝ))).measurable
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
    fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (tendsto_law_inner_path_of_spectrum R hA hlim hSg hV t (hnn t)) 1
  simp only [Measure.coe_toProbabilityMeasure] at h1
  have h2 : charFun (gaussianReal 0 (t.ofLp ⬝ᵥ V *ᵥ t.ofLp).toNNReal) 1 =
      charFun ((multivariateGaussian 0 V).map id) t := by
    rw [Measure.map_id, charFun_multivariateGaussian hVpsd, charFun_gaussianReal,
      Real.coe_toNNReal _ (hnn t)]
    simp
  rw [← h2]
  refine h1.congr fun n => ?_
  rw [charFun_apply_real, charFun_apply,
    integral_map (measurable_scaled_inner_path R t n).aemeasurable (by fun_prop),
    integral_map (hm n).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Complex.ofReal_one, one_mul, real_inner_smul_left, real_inner_comm]

end CovarianceLoss.ExternalLimit
