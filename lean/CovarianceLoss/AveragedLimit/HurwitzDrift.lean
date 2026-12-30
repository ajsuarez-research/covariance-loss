import CovarianceLoss.AveragedLimit.AveragingTheorem
import CovarianceLoss.ExternalLimit.MatrixLimit
import CovarianceLoss.PersistentCoverage.ContrastSpace
import CovarianceLoss.PersistentCoverage.Whitening















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.FabianLimit
open scoped Topology RealInnerProductSpace

section Coordinates

variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}



theorem exists_smul_spectrum (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ spectrum ℂ ((r • A).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re := by
  set S := (Matrix.finite_spectrum (A.map Complex.ofRealHom)).toFinset with hSdef
  have hS : ∀ z ∈ S, 0 < z.re := fun z hz => hA z ((Set.Finite.mem_toFinset _).1 hz)
  have h0 : ∀ z ∈ S, 0 ≤ (z.re)⁻¹ := fun z hz => (inv_pos.2 (hS z hz)).le
  set r : ℝ := ∑ z ∈ S, (z.re)⁻¹ + 1 with hrdef
  have hr : 0 < r := by linarith [sum_nonneg h0]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨r, hr, fun w hw => ?_⟩
  have e : (r • A).map Complex.ofRealHom = Units.mk0 (r : ℂ) hr' • A.map Complex.ofRealHom := by
    ext i j
    simp [Units.smul_def]
  rw [e, spectrum.unit_smul_eq_smul] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hzS : z ∈ S := (Set.Finite.mem_toFinset _).2 hz
  have h1 : (Units.mk0 (r : ℂ) hr' • z).re = r * z.re := by simp [Units.smul_def]
  have h2 := single_le_sum h0 hzS
  have h3 := hS z hzS
  have h4 : (z.re)⁻¹ * z.re = 1 := inv_mul_cancel₀ h3.ne'
  have h5 : (z.re)⁻¹ * z.re ≤ r * z.re := mul_le_mul_of_nonneg_right (by linarith) h3.le
  change (2 : ℝ)⁻¹ < (Units.mk0 (r : ℂ) hr' • z).re
  rw [h1]
  linarith

theorem det_ne_zero_of_hurwitz (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    A.det ≠ 0 := by
  obtain ⟨r, -, hr⟩ := exists_smul_spectrum hA
  have h1 := PersistentCoverage.det_ne_zero_of_gain_stable hr
  rw [det_smul] at h1
  exact right_ne_zero_of_mul h1



theorem exists_coercive_coordinates_of_hurwitz
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    ∃ (b : ℝ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m), 0 < b ∧ T * T' = 1 ∧
      T' * T = 1 ∧ ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, (T' * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T) x⟫ := by
  obtain ⟨r, hr, hs⟩ := exists_smul_spectrum hA
  obtain ⟨ρ, T, T', hρ, h1, h2, h3⟩ := ExternalLimit.exists_coercive_coordinates hs
  refine ⟨ρ / r, T, T', div_pos (by linarith) hr, h1, h2, fun x => ?_⟩
  have h4 := h3 x
  have e : (T' * toEuclideanCLM (n := m) (𝕜 := ℝ) (r • A) * T) x =
      r • (T' * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T) x := by
    rw [map_smul]
    change T' (r • toEuclideanCLM (n := m) (𝕜 := ℝ) A (T x)) = _
    rw [map_smul]
    rfl
  rw [e, real_inner_smul_right] at h4
  rw [div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith

end Coordinates

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : Type*} [Fintype m]
  [DecidableEq m] {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {A S : Matrix m m ℝ} {b : EuclideanSpace ℝ m}
  {x ξ : ℕ → Ω → EuclideanSpace ℝ m} {s : ℝ}

theorem toEuclideanCLM_mul_inv (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) A * toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ = 1 := by
  rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_hurwitz hA)),
    map_one]

theorem toEuclideanCLM_inv_mul (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ * toEuclideanCLM (n := m) (𝕜 := ℝ) A = 1 := by
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_hurwitz hA)),
    map_one]



theorem tendstoInDistribution_id_of_hasLaw {E Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {Z : Ω' → E} {L : Measure E} [IsProbabilityMeasure L]
    (h : TendstoInDistribution X atTop Z (fun _ => μ) P') (hZ : HasLaw Z L P') :
    TendstoInDistribution X atTop id (fun _ => μ) L where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have h1 : (L.map id).toProbabilityMeasure = (P'.map Z).toProbabilityMeasure := by
      rw [Measure.toProbabilityMeasure_inj, Measure.map_id, hZ.map_eq]
    rw [h1]
    exact h.tendsto

 
theorem hasLaw_neg_map (hS : S.PosSemidef) (M : Matrix m m ℝ) {Ω' : Type*}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ m}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    HasLaw (fun ω' => -toEuclideanCLM (n := m) (𝕜 := ℝ) M (Z ω'))
      (multivariateGaussian 0 (M * S * Mᵀ)) P' := by
  have h1 : (multivariateGaussian 0 S).map (toEuclideanCLM (n := m) (𝕜 := ℝ) (-M)) =
      multivariateGaussian 0 (M * S * Mᵀ) := by
    rw [PersistentCoverage.multivariateGaussian_map hS, transpose_neg, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.neg_mul, neg_neg]
  have h2 : HasLaw (toEuclideanCLM (n := m) (𝕜 := ℝ) (-M)) (multivariateGaussian 0 (M * S * Mᵀ))
      (multivariateGaussian 0 S) := ⟨by fun_prop, h1⟩
  refine (h2.comp hZ).congr (.of_forall fun ω' => ?_)
  simp

variable [IsProbabilityMeasure μ]



theorem AveragingConditions.tendsto_integral_of_hurwitz
    (h : AveragingConditions μ 𝒢 γ (toEuclideanCLM (n := m) (𝕜 := ℝ) A) b x ξ s)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) :
    Tendsto (fun n : ℕ => ∫ ω,
      ‖√(n : ℝ) • (average x n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ b) +
        (√(n : ℝ))⁻¹ • ∑ k ∈ range n, toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ (ξ k ω)‖ ^ 2 ∂μ) atTop
      (𝓝 0) := by
  obtain ⟨κ, T, T', hκ, hTT', hT'T, hco⟩ := exists_coercive_coordinates_of_hurwitz hA
  exact h.tendsto_integral hκ hTT' hT'T hco (toEuclideanCLM_mul_inv hA) (toEuclideanCLM_inv_mul hA)



theorem AveragingConditions.tendstoInDistribution_of_hurwitz
    (h : AveragingConditions μ 𝒢 γ (toEuclideanCLM (n := m) (𝕜 := ℝ) A) b x ξ s)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) (hS : S.PosSemidef)
    (hZ : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω) atTop id
      (fun _ => μ) (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (average x n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ b)) atTop id
      (fun _ => μ) (multivariateGaussian 0 (A⁻¹ * S * A⁻¹ᵀ)) := by
  obtain ⟨κ, T, T', hκ, hTT', hT'T, hco⟩ := exists_coercive_coordinates_of_hurwitz hA
  exact tendstoInDistribution_id_of_hasLaw (h.tendstoInDistribution hκ hTT' hT'T hco
    (toEuclideanCLM_mul_inv hA) (toEuclideanCLM_inv_mul hA) hZ)
    (hasLaw_neg_map hS A⁻¹ (HasLaw.id (μ := multivariateGaussian 0 S)))

end CovarianceLoss.AveragedLimit
