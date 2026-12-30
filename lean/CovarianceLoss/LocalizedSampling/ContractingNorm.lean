import CovarianceLoss.ExternalLimit.MatrixLimit
















namespace CovarianceLoss.LocalizedSampling

open Matrix Filter CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace MatrixOrder

variable {m : Type*} [Fintype m] [DecidableEq m] {A G : Matrix m m ℝ}

 
noncomputable def gNorm (G : Matrix m m ℝ) (x : m → ℝ) : ℝ := √(x ⬝ᵥ G *ᵥ x)

omit [DecidableEq m] in
theorem gNorm_sq (hG : G.PosDef) (x : m → ℝ) : gNorm G x ^ 2 = x ⬝ᵥ G *ᵥ x := by
  have h := hG.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  exact Real.sq_sqrt h

 
theorem shifted_transpose_spectrum_re {ρ' : ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re) :
    ∀ z ∈ spectrum ℂ ((Aᵀ - ρ' • (1 : Matrix m m ℝ)).map Complex.ofRealHom), 0 < z.re := by
  intro z hz
  have hshift : algebraMap ℂ (Matrix m m ℂ) (ρ' : ℂ) +
      (Aᵀ - ρ' • (1 : Matrix m m ℝ)).map Complex.ofRealHom = (A.map Complex.ofRealHom)ᵀ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, h]
  have hzA : z + (ρ' : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    have h := (spectrum.add_mem_add_iff (R := ℂ)
      (a := (Aᵀ - ρ' • (1 : Matrix m m ℝ)).map Complex.ofRealHom) (r := z) (s := (ρ' : ℂ))).mpr hz
    rwa [hshift, Matrix.spectrum_transpose] at h
  have h := hA _ hzA
  rw [Complex.add_re, Complex.ofReal_re] at h
  linarith



theorem exists_lyapunov_norm {ρ' : ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re) :
    ∃ G : Matrix m m ℝ, G.PosDef ∧ ∀ x, ρ' * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ G *ᵥ (A *ᵥ x) := by
  have hs := shifted_transpose_spectrum_re hA
  obtain ⟨G, hG, -⟩ := stable_unique (Aᵀ - ρ' • (1 : Matrix m m ℝ)) 1 hs
  have hpsd : G.PosSemidef := stable_pos _ G 1 hs hG PosSemidef.one
  have hGt : Gᵀ = G := by
    have h := hpsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have key (x : m → ℝ) : 2 * (x ⬝ᵥ G *ᵥ (A *ᵥ x)) - 2 * ρ' * (x ⬝ᵥ G *ᵥ x) = x ⬝ᵥ x := by
    have h1 := congrArg (fun M : Matrix m m ℝ => x ⬝ᵥ M *ᵥ x) hG
    have h2 : x ⬝ᵥ (Aᵀ * G) *ᵥ x = x ⬝ᵥ G *ᵥ (A *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec,
        ← mulVec_transpose, hGt, dotProduct_comm]
    have h3 : x ⬝ᵥ (G * A) *ᵥ x = x ⬝ᵥ G *ᵥ (A *ᵥ x) := by rw [← mulVec_mulVec]
    simp only [transpose_sub, transpose_transpose, transpose_smul, transpose_one, sub_mul, mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, add_mulVec, sub_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, h2, h3, one_mulVec] at h1
    linarith
  refine ⟨G, ?_, fun x => ?_⟩
  · refine posDef_iff_posSemidef_and_mulVec_injective.2 ⟨hpsd, fun x y hxy => ?_⟩
    have h0 : G *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
    have h1 := key (x - y)
    have h2 : (x - y) ⬝ᵥ G *ᵥ (A *ᵥ (x - y)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hGt, h0, zero_dotProduct]
    rw [h2, h0, dotProduct_zero, mul_zero, mul_zero, sub_zero] at h1
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1.symm)
  · have h1 := key x
    have h2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith



theorem exists_sqrt_coordinates (hG : G.PosDef) :
    ∃ T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m, T * T' = 1 ∧ T' * T = 1 ∧
      (∀ x, ‖T x‖ = gNorm G x.ofLp) ∧ ∀ x y, ⟪T x, T y⟫ = x.ofLp ⬝ᵥ G *ᵥ y.ofLp := by
  have hpsd := hG.posSemidef
  obtain ⟨C, hC⟩ : ∃ C, C = CFC.sqrt G := ⟨_, rfl⟩
  have hCC : C * C = G := by
    rw [hC]
    exact CFC.sqrt_mul_sqrt_self G hpsd.nonneg
  have hCs : star C = C := by
    rw [hC]
    exact (CFC.sqrt_nonneg G).isSelfAdjoint
  have hCdet : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    refine hG.det_pos.ne' ?_
    rw [← hCC, det_mul, h0, mul_zero]
  have hin (x y : EuclideanSpace ℝ m) : ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) C x,
      toEuclideanCLM (n := m) (𝕜 := ℝ) C y⟫ = x.ofLp ⬝ᵥ G *ᵥ y.ofLp := by
    rw [← inner_star_apply, ← map_star, hCs, real_inner_comm]
    have h : toEuclideanCLM (n := m) (𝕜 := ℝ) C (toEuclideanCLM (n := m) (𝕜 := ℝ) C x) =
        toEuclideanCLM (n := m) (𝕜 := ℝ) G x := by
      rw [← hCC, map_mul]
      rfl
    rw [h, inner_toEuclideanCLM]
    have hGt : Gᵀ = G := by
      have h := hpsd.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt, dotProduct_comm]
  refine ⟨toEuclideanCLM (n := m) (𝕜 := ℝ) C, toEuclideanCLM (n := m) (𝕜 := ℝ) C⁻¹, ?_, ?_,
    fun x => ?_, hin⟩
  · rw [← map_mul, Matrix.mul_nonsing_inv _ hCdet, map_one]
  · rw [← map_mul, Matrix.nonsing_inv_mul _ hCdet, map_one]
  · rw [gNorm, ← hin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem tendsto_step (a : ℝ) : Tendsto (fun k : ℕ => (a + k + 1)⁻¹) atTop (𝓝 0) := by
  refine Tendsto.inv_tendsto_atTop ?_
  exact tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)



theorem exists_step_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {ρ ρ' ε : ℝ} (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hε : 0 < ρ' - ε - ρ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ρ * (a + k + 1)⁻¹ ≤ 1 ∧ ∀ A' : H →L[ℝ] H,
      ‖A' - A‖ ≤ ε → ‖1 - (a + k + 1)⁻¹ • A'‖ ≤ 1 - ρ * (a + k + 1)⁻¹ := by
  have h1 : ∀ᶠ k : ℕ in atTop, (a + k + 1)⁻¹ * (‖A‖ + ε) ^ 2 ≤ 2 * (ρ' - ε - ρ) := by
    have h := (tendsto_step a).mul_const ((‖A‖ + ε) ^ 2)
    rw [zero_mul] at h
    exact h.eventually_le_const (by linarith)
  have h2 : ∀ᶠ k : ℕ in atTop, ρ * (a + k + 1)⁻¹ ≤ 1 := by
    have h := (tendsto_step a).const_mul ρ
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max k₀ 1, le_max_right _ _, fun k hk0 => ?_⟩
  obtain ⟨h3, h4⟩ := hk k ((le_max_left _ _).trans hk0)
  refine ⟨h4, fun A' hA' => ?_⟩
  refine norm_one_sub_smul_le (coercive_of_norm_sub_le hA hA') ?_ (by positivity) h3 h4
  calc ‖A'‖ = ‖A + (A' - A)‖ := by rw [add_sub_cancel]
    _ ≤ ‖A‖ + ‖A' - A‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ε := by linarith



theorem coercive_coordinates {ρ' : ℝ} (hG : ∀ x, ρ' * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ G *ᵥ (A *ᵥ x))
    {T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} (hTT' : T * T' = 1)
    (hin : ∀ x y, ⟪T x, T y⟫ = x.ofLp ⬝ᵥ G *ᵥ y.ofLp) (y : EuclideanSpace ℝ m) :
    ρ' * ‖y‖ ^ 2 ≤ ⟪y, (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T') y⟫ := by
  obtain ⟨x, hx⟩ : ∃ x, x = T' y := ⟨_, rfl⟩
  have hy : T x = y := by
    rw [hx]
    exact apply_apply_of_mul_eq_one hTT' y
  have h1 : (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T') y =
      T (toEuclideanCLM (n := m) (𝕜 := ℝ) A x) := by
    rw [hx]
    rfl
  rw [h1, ← hy, ← real_inner_self_eq_norm_sq, hin, hin, ofLp_toEuclideanCLM]
  exact hG x.ofLp






theorem exists_contracting_norm {ρ ρ' : ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re) (hρ : ρ < ρ') {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ (G : Matrix m m ℝ) (ε : ℝ) (k₀ : ℕ), G.PosDef ∧
      (∀ x, ρ' * gNorm G x ^ 2 ≤ x ⬝ᵥ G *ᵥ (A *ᵥ x)) ∧ 0 < ε ∧ ρ < ρ' - ε ∧ 1 ≤ k₀ ∧
        ∀ k : ℕ, k₀ ≤ k → ∀ A' : Matrix m m ℝ,
          (∀ x, gNorm G ((A' - A) *ᵥ x) ≤ ε * gNorm G x) →
            ∀ x, gNorm G (x - (a + k + 1)⁻¹ • A' *ᵥ x) ≤
              (1 - ρ * (a + k + 1)⁻¹) * gNorm G x := by
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hA
  obtain ⟨T, T', hTT', hT'T, hT, hin⟩ := exists_sqrt_coordinates hG
  have hε : 0 < (ρ' - ρ) / 2 := by linarith
  obtain ⟨k₀, hk1, hk⟩ := exists_step_contraction (ρ := ρ) (ε := (ρ' - ρ) / 2)
    (coercive_coordinates hco hTT' hin) (by linarith) ha
  refine ⟨G, (ρ' - ρ) / 2, k₀, hG, fun x => ?_, hε, by linarith, hk1, fun k hk0 A' hA' x => ?_⟩
  · rw [gNorm_sq hG]
    exact hco x
  have h1 : ‖T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T' -
      T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T'‖ ≤ (ρ' - ρ) / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun y => ?_
    have h2 : (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T' -
        T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T') y =
          T (toEuclideanCLM (n := m) (𝕜 := ℝ) (A' - A) (T' y)) := by
      rw [← sub_mul, ← mul_sub, ← map_sub]
      rfl
    have h3 : gNorm G (T' y).ofLp = ‖y‖ := by
      rw [← hT, apply_apply_of_mul_eq_one hTT']
    rw [h2, hT, ofLp_toEuclideanCLM, ← h3]
    exact hA' _
  obtain ⟨-, h4⟩ := hk k hk0
  have h5 := (1 - (a + k + 1)⁻¹ •
    (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T')).le_opNorm (T (WithLp.toLp 2 x))
  have h6 : (1 - (a + k + 1)⁻¹ • (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T'))
      (T (WithLp.toLp 2 x)) = T (WithLp.toLp 2 (x - (a + k + 1)⁻¹ • A' *ᵥ x)) := by
    have h7 : (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T') (T (WithLp.toLp 2 x)) =
        T (WithLp.toLp 2 (A' *ᵥ x)) := by
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) A' (T' (T (WithLp.toLp 2 x)))) = _
      rw [apply_apply_of_mul_eq_one hT'T, toEuclideanCLM_toLp]
    change T (WithLp.toLp 2 x) - (a + k + 1)⁻¹ •
      (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A' * T') (T (WithLp.toLp 2 x)) = _
    rw [h7, WithLp.toLp_sub, WithLp.toLp_smul, map_sub, map_smul]
  rw [h6, hT, hT] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right (h4 _ h1) (Real.sqrt_nonneg _))

end CovarianceLoss.LocalizedSampling
