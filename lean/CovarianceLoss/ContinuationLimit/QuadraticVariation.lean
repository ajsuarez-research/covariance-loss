import CovarianceLoss.ContinuationLimit.StartPath













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise

universe u

section Weighted

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

 
theorem norm_tsum_smul_sub_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {c : ℝ} (hc : HasSum w c)
    {g : ℕ → V} {Γ : V} {ε : ℝ} (hg : ∀ j, ‖g j - Γ‖ ≤ ε) :
    ‖∑' j, w j • g j - Γ‖ ≤ c * ε + |c - 1| * ‖Γ‖ := by
  have hb (j : ℕ) : ‖w j • (g j - Γ)‖ ≤ w j * ε := by
    rw [norm_smul, Real.norm_of_nonneg (hw j)]
    exact mul_le_mul_of_nonneg_left (hg j) (hw j)
  have h1 : Summable fun j => w j • (g j - Γ) :=
    Summable.of_norm_bounded (hc.summable.mul_right ε) hb
  have h2 : ‖∑' j, w j • (g j - Γ)‖ ≤ c * ε := tsum_of_norm_bounded (hc.mul_right ε) hb
  have h3 : HasSum (fun j => w j • Γ) (c • Γ) := hc.smul_const Γ
  have h4 : ∑' j, w j • g j = ∑' j, w j • (g j - Γ) + c • Γ := by
    rw [← h3.tsum_eq, ← h1.tsum_add h3.summable]
    refine tsum_congr fun j => ?_
    rw [smul_sub, sub_add_cancel]
  have h5 : ∑' j, w j • g j - Γ = ∑' j, w j • (g j - Γ) + (c - 1) • Γ := by
    rw [h4, sub_smul, one_smul, add_sub_assoc]
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add h2 ?_)
  rw [norm_smul, Real.norm_eq_abs]

end Weighted

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) {a b : ℝ}
  {ι : Type*} [Fintype ι]

section Bound

omit [Fintype ι] in
theorem transpose_continuationCov (K : Matrix E E ℝ) (q : openSimplex E) (W : Matrix E ι ℝ) :
    (continuationCov K (q : EuclideanSpace ℝ E) W)ᵀ =
      continuationCov K (q : EuclideanSpace ℝ E) W := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (continuationCov_posSemidef K q W).isHermitian.eq

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem quadratic_continuationCov_mem (q : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) :
    0 ≤ t.ofLp ⬝ᵥ (continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W *ᵥ t.ofLp) ∧
      t.ofLp ⬝ᵥ (continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W *ᵥ t.ofLp) ≤
        (‖t‖ * ‖tangentCoord W‖) ^ 2 := by
  have h1 := smoothedVariance_rule S one_pos q W t 0 Fin.elim0
  have h2 := smoothedVariance_mem (S.rule one_pos q) (f := fun y => ⟪t, coordFeature W y⟫)
    (measurable_of_countable _) (abs_inner_le_of_norm_le (norm_coordFeature_le W) t)
    0 Fin.elim0
  rw [h1] at h2
  exact h2

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem dotProduct_mulVec_add_single [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (i k : ι) :
    (Pi.single i (1 : ℝ) + Pi.single k 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single k 1)) =
      M i i + M k k + 2 * M i k := by
  have h1 : M k i = M i k := congrFun (congrFun hM i) k
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one, single_one_dotProduct,
    col_apply, h1]
  ring

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem dotProduct_mulVec_sub_single [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (i k : ι) :
    (Pi.single i (1 : ℝ) - Pi.single k 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 - Pi.single k 1)) =
      M i i + M k k - 2 * M i k := by
  have h1 : M k i = M i k := congrFun (congrFun hM i) k
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single_one, single_one_dotProduct,
    col_apply, h1]
  ring



theorem norm_continuationCov_le [DecidableEq ι] (q : openSimplex E) (W : Matrix E ι ℝ) :
    ‖continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W‖ ≤ ‖tangentCoord W‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W := ⟨_, rfl⟩
  have hs : Mᵀ = M := by
    rw [hM]
    exact transpose_continuationCov _ q W
  have hq := fun t : EuclideanSpace ℝ ι => quadratic_continuationCov_mem S q W t
  rw [← hM] at hq ⊢
  have hd (i : ι) : M i i ≤ ‖tangentCoord W‖ ^ 2 := by
    have h1 := (hq (EuclideanSpace.single i 1)).2
    rw [PiLp.norm_single, norm_one, one_mul] at h1
    simpa using h1
  refine (Matrix.norm_le_iff (sq_nonneg _)).2 fun i k => ?_
  have h1 := (hq (WithLp.toLp 2 (Pi.single i 1 + Pi.single k 1))).1
  have h2 := (hq (WithLp.toLp 2 (Pi.single i 1 - Pi.single k 1))).1
  rw [dotProduct_mulVec_add_single hs] at h1
  rw [dotProduct_mulVec_sub_single hs] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hd i, hd k]

end Bound

section Variation

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem condExp_inner_increment_sq (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) (l j : ℕ) :
    (startLaw S hb u)[fun y => ⟪t, √l • tangentCoord W (startPath S hb u (j + 1) y -
        startPath S hb u j y)⟫ ^ 2 | futureFiltration E (Fin.elim0 : Fin 0 → E) j]
      =ᵐ[startLaw S hb u] fun y => l * ((b + j + 1) ^ 2)⁻¹ * (t.ofLp ⬝ᵥ (continuationCov
        (S.kernel (S.state hb u j (samplePrefix j y))) (startPath S hb u j y) W *ᵥ t.ofLp)) := by
  have : Nonempty E := nonempty_of_openSimplex u
  have hf : Measurable fun y => ⟪t, coordFeature W y⟫ := measurable_of_countable _
  have hB := abs_inner_le_of_norm_le (norm_coordFeature_le W) t
  have hX (k : ℕ) (y : ℕ → E) : pathMean ((S.rule hb u).future 0)
      (fun y => ⟪t, coordFeature W y⟫) Fin.elim0 k y =
        ⟪t, tangentCoord W (startPath S hb u k y)⟫ := by
    rw [startPath, ← state_elim0_append S hb u k (samplePrefix k y), ← integral_coordFeature_vecLaw]
    exact integral_inner Integrable.of_finite t
  have hp := (harmonicSteps_start S hb u).harmonicPath hb.le hf hB Fin.elim0
  have h1 := hp.stepVariance_ae_eq l j
  have h2 : (fun y : ℕ → E => ⟪t, √l • tangentCoord W (startPath S hb u (j + 1) y -
      startPath S hb u j y)⟫ ^ 2) = fun y => (√l * (pathMean ((S.rule hb u).future 0)
        (fun y => ⟪t, coordFeature W y⟫) Fin.elim0 (j + 1) y - ∫ y, ⟪t, coordFeature W y⟫
          ∂((S.rule hb u).future 0 0 (start Fin.elim0))) - √l * (pathMean ((S.rule hb u).future 0)
        (fun y => ⟪t, coordFeature W y⟫) Fin.elim0 j y - ∫ y, ⟪t, coordFeature W y⟫
          ∂((S.rule hb u).future 0 0 (start Fin.elim0)))) ^ 2 := by
    funext y
    rw [hX, hX, inner_smul_right, map_sub, inner_sub_right]
    ring
  rw [h2]
  refine h1.trans (ae_of_all _ fun y => ?_)
  simp only
  rw [pathVariance_eq (harmonicSteps_start S hb u) hf hB Fin.elim0 j y]
  congr 1
  have h3 := smoothedVariance_rule S hb u W t (0 + j) (Fin.append Fin.elim0 (samplePrefix j y))
  rw [state_elim0_append] at h3
  exact h3

 
theorem norm_startPath_succ_sub_le (hb : 0 < b) (u : openSimplex E) (j : ℕ) (y : ℕ → E) :
    ‖startPath S hb u (j + 1) y - startPath S hb u j y‖ ≤ 2 / (b + j + 1) := by
  have h1 := norm_pathVector_step_le (harmonicSteps_start S hb u) hb.le
    (Φ := fun z : E => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete (B := 1)
    (fun z => by simp) Fin.elim0 j y
  simpa only [pathVector_start, mul_one] using h1

variable [DecidableEq ι]




theorem condExp_increment_mul (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ) (l j : ℕ)
    (i k : ι) :
    (startLaw S hb u)[fun y =>
        (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) i *
        (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) k |
          futureFiltration E (Fin.elim0 : Fin 0 → E) j]
      =ᵐ[startLaw S hb u] fun y => l * ((b + j + 1) ^ 2)⁻¹ * continuationCov
        (S.kernel (S.state hb u j (samplePrefix j y))) (startPath S hb u j y) W i k := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (ℕ → E) → EuclideanSpace ℝ ι, ξ = fun y =>
    √l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : EuclideanSpace ℝ ι, t = WithLp.toLp 2 (Pi.single i 1 + Pi.single k 1) :=
    ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : EuclideanSpace ℝ ι,
      t' = WithLp.toLp 2 (Pi.single i 1 - Pi.single k 1) := ⟨_, rfl⟩
  have hm : Measurable ξ := by
    rw [hξ]
    exact ((tangentCoord W).continuous.measurable.comp ((measurable_startPath S hb u (j + 1)).sub
      (measurable_startPath S hb u j))).const_smul (√(l : ℝ))
  have hbd (y : ℕ → E) : ‖ξ y‖ ≤ √l * (‖tangentCoord W‖ * (2 / (b + j + 1))) := by
    rw [hξ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left (((tangentCoord W).le_opNorm _).trans ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (norm_startPath_succ_sub_le S hb u j y) (norm_nonneg _)
  have hi (s : EuclideanSpace ℝ ι) : Integrable (fun y => ⟪s, ξ y⟫ ^ 2) (startLaw S hb u) := by
    refine Integrable.of_bound ((measurable_const.inner hm).pow_const 2).aestronglyMeasurable
      ((‖s‖ * (√l * (‖tangentCoord W‖ * (2 / (b + j + 1))))) ^ 2) (ae_of_all _ fun y => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_) 2
    exact mul_le_mul_of_nonneg_left (hbd y) (norm_nonneg _)
  have h1 (y : ℕ → E) : ξ y i * ξ y k = (4 : ℝ)⁻¹ * (⟪t, ξ y⟫ ^ 2 - ⟪t', ξ y⟫ ^ 2) := by
    have h2 : ⟪t, ξ y⟫ = ξ y i + ξ y k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ht]
      simp [add_dotProduct]
    have h3 : ⟪t', ξ y⟫ = ξ y i - ξ y k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ht']
      simp [sub_dotProduct]
    rw [h2, h3]
    ring
  have h4 : (fun y => (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) i *
      (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) k) =
        (4 : ℝ)⁻¹ • ((fun y => ⟪t, ξ y⟫ ^ 2) - fun y => ⟪t', ξ y⟫ ^ 2) := by
    funext y
    have h5 := h1 y
    simp only [hξ] at h5
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hξ]
    exact h5
  have h6 := condExp_inner_increment_sq S hb u W t l j
  have h7 := condExp_inner_increment_sq S hb u W t' l j
  rw [h4]
  filter_upwards [condExp_smul (μ := startLaw S hb u) (4 : ℝ)⁻¹
      ((fun y => ⟪t, ξ y⟫ ^ 2) - fun y => ⟪t', ξ y⟫ ^ 2)
        (futureFiltration E (Fin.elim0 : Fin 0 → E) j),
    condExp_sub (hi t) (hi t') (futureFiltration E (Fin.elim0 : Fin 0 → E) j), h6, h7]
    with y h8 h9 h10 h11
  rw [h8, Pi.smul_apply, h9, Pi.sub_apply, smul_eq_mul]
  simp only [hξ]
  rw [h10, h11]
  obtain ⟨M, hM⟩ : ∃ M, M = continuationCov (S.kernel (S.state hb u j (samplePrefix j y)))
    (startPath S hb u j y) W := ⟨_, rfl⟩
  have hs : Mᵀ = M := by
    rw [hM]
    exact transpose_continuationCov _ (S.state hb u j (samplePrefix j y)) W
  rw [← hM, ht, ht']
  simp only
  rw [dotProduct_mulVec_add_single hs, dotProduct_mulVec_sub_single hs]
  ring




noncomputable def quadVariation (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ) (l : ℕ)
    (y : ℕ → E) : Matrix ι ι ℝ :=
  ∑' j : ℕ, ((l : ℝ) * ((b + j + 1) ^ 2)⁻¹) • continuationCov
    (S.kernel (S.state hb u j (samplePrefix j y))) (startPath S hb u j y) W

theorem summable_quadVariation (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ) (l : ℕ)
    (y : ℕ → E) :
    Summable fun j : ℕ => ((l : ℝ) * ((b + j + 1) ^ 2)⁻¹) • continuationCov
      (S.kernel (S.state hb u j (samplePrefix j y))) (startPath S hb u j y) W := by
  refine Summable.of_norm_bounded
    (((tsum_inv_sq_bounds hb).1.mul_left (l : ℝ)).mul_right (‖tangentCoord W‖ ^ 2)) fun j => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_continuationCov_le S _ W) (by positivity)



theorem hasSum_condExp_increment (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ) (l : ℕ) :
    ∀ᵐ y ∂(startLaw S hb u), ∀ i k, HasSum (fun j => ((startLaw S hb u)[fun y =>
        (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) i *
        (√l • tangentCoord W (startPath S hb u (j + 1) y - startPath S hb u j y)) k |
          futureFiltration E (Fin.elim0 : Fin 0 → E) j]) y) (quadVariation S hb u W l y i k) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro k
  have h1 := ae_all_iff.2 fun j => condExp_increment_mul S hb u W l j i k
  filter_upwards [h1] with y hy
  have h2 := Pi.hasSum.1 (Pi.hasSum.1 (summable_quadVariation S hb u W l y).hasSum i) k
  exact h2.congr_fun fun j => hy j

omit [DecidableEq ι] in




theorem tendsto_startLaw_quadVariation (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) {u : ℕ → openSimplex E}
    (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => startLaw S (b := a + n) (by positivity) (u n)
      {y | δ < ‖quadVariation S (b := a + n) (by positivity) (u n) W n y -
        continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W‖}) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (continuousAt_continuationCov S hcont W) (δ / 2)
    (half_pos hδ)
  have hsum (n : ℕ) := (tsum_inv_sq_bounds (b := a + n) (by positivity))
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ∑' j : ℕ, ((a + n + j + 1) ^ 2)⁻¹) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_natCast_mul_inv_add a)
      tendsto_const_nhds (fun n => ?_) fun n => ?_
    · exact mul_le_mul_of_nonneg_left (hsum n).2.1 (Nat.cast_nonneg n)
    · refine (mul_le_mul_of_nonneg_left (hsum n).2.2 (Nat.cast_nonneg n)).trans ?_
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (by linarith)
  have h3 : Tendsto (fun n : ℕ => |(n : ℝ) * ∑' j : ℕ, ((a + n + j + 1) ^ 2)⁻¹ - 1| * ‖Γ‖) atTop
      (𝓝 0) := by
    simpa using ((h2.sub_const 1).abs).mul_const ‖Γ‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_startLaw_iSup S ha hu (half_pos hρ)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h3.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  refine measure_mono fun y hy => ?_
  rw [Set.mem_ofPred_eq] at hy ⊢
  by_contra hcon
  have hbdd : BddAbove (Set.range fun j =>
      ‖startPath S (b := a + n) (by positivity) (u n) j y - p‖) := by
    refine ⟨2, ?_⟩
    rintro r ⟨j, rfl⟩
    refine (norm_sub_le _ _).trans ?_
    have h4 := norm_openSimplex_le_one
      (S.state (a := a + n) (by positivity) (u n) j (samplePrefix j y))
    have h5 := norm_openSimplex_le_one p
    exact (add_le_add h4 h5).trans (by norm_num)
  have h6 (j : ℕ) : ‖continuationCov (S.kernel (S.state (a := a + n) (by positivity) (u n) j
      (samplePrefix j y))) (startPath S (b := a + n) (by positivity) (u n) j y) W - Γ‖ ≤ δ / 2 := by
    have h7 := (le_ciSup hbdd j).trans (not_lt.1 hcon)
    have h8 := h1 (x := S.state (a := a + n) (by positivity) (u n) j (samplePrefix j y)) (by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact h7.trans_lt (half_lt_self hρ))
    rw [dist_eq_norm] at h8
    rw [hΓ]
    exact h8.le
  have h9 := norm_tsum_smul_sub_le (fun j => by positivity) ((hsum n).1.hasSum.mul_left (n : ℝ)) h6
  have h10 : (n : ℝ) * ∑' j : ℕ, ((a + n + j + 1) ^ 2)⁻¹ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hsum n).2.2 (Nat.cast_nonneg n)).trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (by linarith)
  have h11 := mul_le_mul_of_nonneg_right h10 (half_pos hδ).le
  rw [← hΓ] at hy
  change δ < ‖∑' j : ℕ, ((n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹) • continuationCov
    (S.kernel (S.state (a := a + n) (by positivity) (u n) j (samplePrefix j y)))
      (startPath S (b := a + n) (by positivity) (u n) j y) W - Γ‖ at hy
  have h12 := h9.trans_lt (add_lt_add_of_le_of_lt (h11.trans_eq (one_mul _)) hn)
  rw [add_halves] at h12
  exact absurd h12 hy.not_gt



theorem norm_tsum_quadVariation_tail_le (ha : 0 < a) (u : openSimplex E) (W : Matrix E ι ℝ) (n : ℕ)
    (y : ℕ → E) :
    ‖∑' k : ℕ, ((n : ℝ) * ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹) • continuationCov
      (S.kernel (S.state (a := a + n) (by positivity) u (n ^ 2 + k) (samplePrefix (n ^ 2 + k) y)))
        (startPath S (b := a + n) (by positivity) u (n ^ 2 + k) y) W‖ ≤
      ‖tangentCoord W‖ ^ 2 / n := by
  have h1 := (mul_integral_norm_sq_startLimit_sub_le S ha u n).2
  have h2 : Summable fun k : ℕ => ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹ := by
    have h3 := (tsum_inv_sq_bounds (b := a + n + (n ^ 2 : ℕ)) (by positivity)).1
    refine h3.congr fun k => ?_
    rw [Nat.cast_add, ← add_assoc]
  have h4 := tsum_of_norm_bounded ((h2.hasSum.mul_left (n : ℝ)).mul_right (‖tangentCoord W‖ ^ 2))
    (f := fun k : ℕ => ((n : ℝ) * ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹) • continuationCov
      (S.kernel (S.state (a := a + n) (by positivity) u (n ^ 2 + k) (samplePrefix (n ^ 2 + k) y)))
        (startPath S (b := a + n) (by positivity) u (n ^ 2 + k) y) W) fun k => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_continuationCov_le S _ W) (by positivity)
  refine h4.trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_eq_mul_inv] at h1
  linarith

end Variation

end CovarianceLoss.ContinuationLimit
