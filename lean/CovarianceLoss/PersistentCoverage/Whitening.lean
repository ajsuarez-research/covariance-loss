import CovarianceLoss.PersistentCoverage.ContrastSpace
import CovarianceLoss.PersistentCoverage.GaussianComparison
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal

variable {m : Type*} [Fintype m] [DecidableEq m] {S G V : Matrix m m ℝ}

 
noncomputable def whitening (G : Matrix m m ℝ) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt G⁻¹)

 
theorem norm_whitening_sq (hG : G.PosDef) (z : EuclideanSpace ℝ m) :
    ‖whitening G z‖ ^ 2 = z.ofLp ⬝ᵥ (G⁻¹ *ᵥ z.ofLp) :=
  norm_sqrt_sq hG.inv.posSemidef z

 
noncomputable def normalizedCovariance (G V : Matrix m m ℝ) : Matrix m m ℝ :=
  CFC.sqrt G⁻¹ * V * CFC.sqrt G⁻¹

theorem transpose_sqrt (G : Matrix m m ℝ) : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
  have h1 : star (CFC.sqrt G) = CFC.sqrt G := (CFC.sqrt_nonneg G).isSelfAdjoint
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1

 
theorem multivariateGaussian_map (hS : S.PosSemidef) (M : Matrix m m ℝ) :
    (multivariateGaussian 0 S).map (toEuclideanCLM (n := m) (𝕜 := ℝ) M) =
      multivariateGaussian 0 (M * S * Mᵀ) := by
  have hM : (M * S * Mᵀ).PosSemidef := by
    have h1 := hS.mul_mul_conjTranspose_same M
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have h2 (x t : EuclideanSpace ℝ m) : ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) M x, t⟫ =
      ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) Mᵀ t⟫ := by
    rw [real_inner_comm, inner_toEuclideanCLM, inner_toEuclideanCLM, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct_comm]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hM, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp only [h2]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  have h3 : (toEuclideanCLM (n := m) (𝕜 := ℝ) Mᵀ t).ofLp ⬝ᵥ
      (S *ᵥ (toEuclideanCLM (n := m) (𝕜 := ℝ) Mᵀ t).ofLp) = t.ofLp ⬝ᵥ ((M * S * Mᵀ) *ᵥ t.ofLp) := by
    rw [ofLp_toEuclideanCLM, dotProduct_transpose_mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [h3, inner_zero_right, inner_zero_right]

 
theorem multivariateGaussian_map_whitening (hV : V.PosSemidef) :
    (multivariateGaussian 0 V).map (whitening G) =
      multivariateGaussian 0 (normalizedCovariance G V) := by
  rw [whitening, multivariateGaussian_map hV, transpose_sqrt, normalizedCovariance]

theorem sqrt_inv_mul_sqrt_inv_mul (hG : G.PosDef) : CFC.sqrt G⁻¹ * (CFC.sqrt G⁻¹ * G) = 1 := by
  rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self G⁻¹ hG.inv.posSemidef.nonneg,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det G).1 hG.isUnit)]

 
theorem normalizedCovariance_self (hG : G.PosDef) : normalizedCovariance G G = 1 :=
  mul_eq_one_comm.1 (sqrt_inv_mul_sqrt_inv_mul hG)

 
theorem normalizedCovariance_sub_one (hG : G.PosDef) :
    normalizedCovariance G V - 1 = CFC.sqrt G⁻¹ * (V - G) * CFC.sqrt G⁻¹ := by
  rw [← normalizedCovariance_self hG, normalizedCovariance, normalizedCovariance, Matrix.mul_sub,
    Matrix.sub_mul]

theorem posSemidef_normalizedCovariance (hV : V.PosSemidef) (G : Matrix m m ℝ) :
    (normalizedCovariance G V).PosSemidef := by
  have h1 := hV.mul_mul_conjTranspose_same (CFC.sqrt G⁻¹)
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_sqrt] at h1

 
theorem posSemidef_normalizedCovariance_sub_one (hG : G.PosDef) (h : (V - G).PosSemidef) :
    (normalizedCovariance G V - 1).PosSemidef := by
  rw [normalizedCovariance_sub_one hG]
  exact posSemidef_normalizedCovariance h G

 
theorem normalizedCovariance_eq_one_iff (hG : G.PosDef) :
    normalizedCovariance G V = 1 ↔ V = G := by
  refine ⟨fun h => ?_, fun h => by rw [h, normalizedCovariance_self hG]⟩
  have h1 := sqrt_inv_mul_sqrt_inv_mul hG
  have h2 : IsUnit (CFC.sqrt G⁻¹) := IsUnit.of_mul_eq_one _ h1
  have h3 : CFC.sqrt G⁻¹ * V * CFC.sqrt G⁻¹ = CFC.sqrt G⁻¹ * G * CFC.sqrt G⁻¹ :=
    h.trans (normalizedCovariance_self hG).symm
  exact h2.mul_left_cancel (h2.mul_right_cancel h3)

open scoped Matrix.Norms.L2Operator in
 
theorem continuousWithinAt_whitening (hG : G.PosDef) :
    ContinuousWithinAt (whitening (m := m)) {M | M.PosDef} G := by
  have hdet : G.det ≠ 0 := ((isUnit_iff_isUnit_det G).1 hG.isUnit).ne_zero
  have h1 : ContinuousAt (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) G := by
    refine continuousAt_matrix_inv G ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have h2 : ContinuousWithinAt (CFC.sqrt : Matrix m m ℝ → Matrix m m ℝ) {a | 0 ≤ a} G⁻¹ :=
    CFC.continuousOn_sqrt _ hG.inv.posSemidef.nonneg
  have h3 : ContinuousWithinAt (fun M : Matrix m m ℝ => CFC.sqrt M⁻¹) {M | M.PosDef} G :=
    h2.comp h1.continuousWithinAt fun M hM => (Matrix.PosDef.inv hM).posSemidef.nonneg
  have h4 : Continuous fun M : Matrix m m ℝ => toEuclideanCLM (n := m) (𝕜 := ℝ) M :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact h4.continuousAt.comp_continuousWithinAt h3

 
theorem tendstoInMeasure_whitening {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {M : ℕ → Ω → Matrix m m ℝ} (hG : G.PosDef) (hpd : ∀ᶠ n in atTop, ∀ ω, (M n ω).PosDef)
    (h : ∀ i j, TendstoInMeasure μ (fun n ω => M n ω i j) atTop fun _ => G i j) :
    TendstoInMeasure μ (fun n ω => whitening (M n ω)) atTop fun _ => whitening G := by
  intro ε hε
  have h1 := continuousWithinAt_whitening hG (Metric.eball_mem_nhds _ hε)
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨δ, hδ, hball⟩ := (Metric.mem_nhds_iff (α := m → m → ℝ)).1 hO
  have h2 : Tendsto (fun n => ∑ ij : m × m, μ {ω | δ ≤ ‖M n ω ij.1 ij.2 - G ij.1 ij.2‖}) atTop
      (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun (ij : m × m) _ =>
      tendstoInMeasure_iff_norm.1 (h ij.1 ij.2) δ hδ
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hpd] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
  have h4 : M n ω ∈ O := by
    refine hball ?_
    change dist (α := m → m → ℝ) (M n ω) G < δ
    refine (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_
    rw [dist_eq_norm]
    exact hcon (i, j)
  have h5 : edist (whitening (M n ω)) (whitening G) < ε := hOs ⟨h4, hn ω⟩
  exact absurd hω (not_le.2 h5)

end CovarianceLoss.PersistentCoverage
