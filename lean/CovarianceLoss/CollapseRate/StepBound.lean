import CovarianceLoss.CollapseRate.PaperStep








namespace CovarianceLoss.CollapseRate

open MeasureTheory Filter Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.ExternalLimit CovarianceLoss.LocalizedSampling
open scoped RealInnerProductSpace Topology

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ} (S : PersistentSmoother E)
  {p : openSimplex E}

 
theorem exists_constants {M e ρ c₀ : ℝ} (hM : 1 ≤ M) (hρ0 : 0 ≤ ρ) (hρ : ρ < e) (hc₀ : 0 < c₀) :
    ∃ s d : ℝ, 0 < s ∧ s < 1 ∧ 0 < d ∧ d ≤ 1 ∧ ∀ δ g : ℝ, 0 ≤ δ → δ ≤ d → 0 ≤ g → g ≤ d →
      2 * M ^ 2 * δ + 4 * M ^ 3 * g ≤ 1 ∧
      (1 + (2 * M ^ 2 * δ + 4 * M ^ 3 * g)) * s ≤ (1 + s) / 2 ∧
      9 * M ^ 3 * d ≤ s * (1 - s) * c₀ / 4 ∧
      ρ + 4 * M ^ 2 * d + 16 * M ^ 5 * δ + 16 * M ^ 6 * g ≤ s * e := by
  have he0 : 0 < e := hρ0.trans_lt hρ
  have hM0 : 0 < M := one_pos.trans_le hM
  obtain ⟨s, hs0, hs1, hse⟩ : ∃ s, 0 < s ∧ s < 1 ∧ (ρ + e) / 2 = s * e := by
    refine ⟨(ρ + e) / 2 / e, by positivity, ?_, by field_simp⟩
    rw [div_lt_one he0]
    linarith
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  obtain ⟨τ, hτ0, t1, t2, t3⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ (1 - s) / 2 ∧ τ ≤ (e - ρ) / 2 ∧
      τ ≤ s * (1 - s) * c₀ / 4 := by
    refine ⟨min (min ((1 - s) / 2) ((e - ρ) / 2)) (s * (1 - s) * c₀ / 4),
      lt_min (lt_min (by linarith) (by linarith)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM
  have hd : M ^ 6 * (τ / (48 * M ^ 6)) = τ / 48 := by field_simp
  refine ⟨s, τ / (48 * M ^ 6), hs0, hs1, by positivity, ?_, fun δ g hδ0 hδ hg0 hg => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have key (k : ℕ) (hk : k ≤ 6) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ τ / (48 * M ^ 6)) :
      M ^ k * x ≤ τ / 48 := by
    rw [← hd]
    exact mul_le_mul (pow_le_pow_right₀ hM hk) hx hx0 (by positivity)
  have hd0 : 0 ≤ τ / (48 * M ^ 6) := by positivity
  have a1 := key 2 (by norm_num) hδ0 hδ
  have a2 := key 3 (by norm_num) hg0 hg
  have a3 := key 3 (by norm_num) hd0 le_rfl
  have a4 := key 2 (by norm_num) hd0 le_rfl
  have a5 := key 5 (by norm_num) hδ0 hδ
  have a6 := key 6 le_rfl hg0 hg
  have b1 : 2 * M ^ 2 * δ + 4 * M ^ 3 * g ≤ τ / 8 := by linarith
  have b0 : 0 ≤ 2 * M ^ 2 * δ + 4 * M ^ 3 * g := by positivity
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  have b2 := mul_le_of_le_one_right b0 hs1.le
  linarith

 
theorem exists_step (ha : 0 < a) (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (h0 : (tangentGain (S.kernel p) U).det ≠ 0)
    (hs : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), z.re < 2⁻¹)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < (Fintype.card m : ℝ) / 2 - (tangentGain (S.kernel p) U).trace) :
    ∃ (W : Matrix m m ℝ) (s c : ℝ), W.PosDef ∧ 0 < s ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ q : openSimplex E,
        ∫ y, weight W s (a + n + 1) (nextState U S p q (a + n + 1) y)
          ∂(vecLaw (p : EuclideanSpace ℝ E)) ≤
        Real.exp (-ρ * (a + n + 1)⁻¹) *
          weight W s (a + n) (tangentCoord U ((q : EuclideanSpace ℝ E) - p)) +
            Real.exp (-c * (a + n + 1)) := by
  have := nonempty_of_openSimplex p
  have hΓ := posDef_innovation S p hU hP h0
  obtain ⟨W, hW, hWΓ, htr⟩ := exists_weight hs hΓ
  obtain ⟨c₁, hc₁, h1⟩ := exists_pos_le_inner hΓ
  obtain ⟨c₂, hc₂, h2⟩ := exists_pos_le_inner hW
  obtain ⟨T, hT⟩ : ∃ T, T = toEuclideanCLM (n := m) (𝕜 := ℝ) W := ⟨_, rfl⟩
  obtain ⟨M, hM1, hTM, hAM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ‖T‖ ≤ M ∧ ∀ q, ‖drift U S q‖ ≤ M :=
    ⟨max 1 (max ‖T‖ √(Fintype.card E)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), fun q =>
      (norm_toEuclideanCLM_tangentGain_le (S.rowStochastic q) hU hP).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨s, d, hs0, hs1, hd0, hd1, hconst⟩ :=
    exists_constants hM1 hρ0 hρ (show 0 < c₁ * c₂ ^ 2 by positivity)
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_drift_near (U := U) S hcont hd0
  have hδ0 : 0 < min d δ₀ := lt_min hd0 hδ₀
  have hN : Tendsto (fun n : ℕ => a + (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      tendsto_natCast_atTop_atTop)
  refine ⟨W, s, s * c₂ * min d δ₀ ^ 2 / 8, hW, hs0, by positivity, ?_⟩
  filter_upwards [hN.eventually_ge_atTop d⁻¹, hN.eventually_ge_atTop (8 * M / min d δ₀)]
    with n hn1 hn2 q
  have hN0 : 0 < a + (n : ℝ) + 1 := by positivity
  have hθn : ‖tangentCoord U ((q : EuclideanSpace ℝ E) - p)‖ = ‖(q : EuclideanSpace ℝ E) - p‖ :=
    norm_tangentCoord hP (sum_sub_openSimplex q p)
  by_cases hq : ‖tangentCoord U ((q : EuclideanSpace ℝ E) - p)‖ ≤ min d δ₀
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hinn (y : E) : drift U S p (noise U p y) = innovation U S p p y :=
      toEuclideanCLM_tangentGain_noise S p hP p y
    have hsq (x : EuclideanSpace ℝ m) :
        ∫ y, ⟪T x, drift U S p (noise U p y)⟫ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) =
          ⟪T x, toEuclideanCLM (n := m) (𝕜 := ℝ) (Uᵀ * (S.kernel p)ᵀ *
            probabilityCovariance (p : EuclideanSpace ℝ E) * S.kernel p * U) (T x)⟫ := by
      simp only [hinn]
      rw [integral_inner_innovation_sq S p hU hP p (T x), inner_toEuclideanCLM]
    obtain ⟨e1, e2, e3, e4⟩ := hconst (min d δ₀) (a + n + 1)⁻¹ hδ0.le (min_le_left _ _)
      (inv_pos.2 hN0).le (inv_le_of_inv_le₀ hd0 hn1)
    have h := one_step (P := vecLaw (p : EuclideanSpace ℝ E)) (S := T) (A := drift U S p)
      (A' := drift U S q) (ζ := noise U p) (θ := tangentCoord U ((q : EuclideanSpace ℝ E) - p))
      (M := M) (η := d) (c₀ := c₁ * c₂ ^ 2)
      (e := (Fintype.card m : ℝ) / 2 - (tangentGain (S.kernel p) U).trace) (s := s)
      (δ := min d δ₀) (N := a + n) (ρ := ρ)
      (fun x y => by rw [hT]; exact inner_symm_of_posDef hW x y)
      (fun x => by rw [hT]; exact le_trans (by positivity) (h2 x)) hM1 hTM (hAM p) (hAM q)
      (hnear q (by rw [← hθn]; exact hq.trans (min_le_right _ _))) (norm_noise_le hP p)
      (integral_inner_noise p)
      (fun x => ⟨ContinuousLinearMap.adjoint (drift U S q) x, fun y =>
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm⟩)
      (fun x => by
        rw [hsq x, hT]
        exact weight_identity hW hWΓ x)
      (fun x => by
        rw [hsq x]
        have h3 : c₂ * ‖x‖ ≤ ‖T x‖ := by
          rcases (norm_nonneg x).eq_or_lt with hx | hx
          · rw [← hx, mul_zero]
            exact norm_nonneg _
          have h4 := (h2 x).trans (real_inner_le_norm x _)
          rw [← hT] at h4
          refine le_of_mul_le_mul_left ?_ hx
          linarith
        have h5 := pow_le_pow_left₀ (by positivity) h3 2
        calc c₁ * c₂ ^ 2 * ‖x‖ ^ 2 = c₁ * (c₂ * ‖x‖) ^ 2 := by ring
          _ ≤ c₁ * ‖T x‖ ^ 2 := mul_le_mul_of_nonneg_left h5 hc₁.le
          _ ≤ _ := h1 (T x))
      (by
        simp only [hinn]
        rw [hT, integral_innovation_form S hU hP p p W, htr])
      hs0 hs1 hq ((min_le_left _ _).trans hd1) (by positivity) e1 e2 e3 e4
    rw [hT] at h
    exact h
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    have hb (y : E) : weight W s (a + n + 1) (nextState U S p q (a + n + 1) y) ≤
        Real.exp (-(s * c₂ * min d δ₀ ^ 2 / 8) * (a + n + 1)) :=
      far_weight_le h2 hc₂ hs0 hδ0 (not_le.1 hq) (norm_drift_sub_le S hP (hAM q) y) hN0
        (by rwa [div_le_iff₀' hδ0] at hn2)
    refine (integral_mono Integrable.of_finite (integrable_const _) hb).trans (le_of_eq ?_)
    simp

end CovarianceLoss.CollapseRate
