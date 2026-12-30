import CovarianceLoss.ContinuationLimit.ConditionalLimit
import CovarianceLoss.ContinuationLimit.QuadraticVariation
















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise

universe u

section QuadraticForm

variable {ι : Type*} [Fintype ι]

 
theorem abs_quadratic_le (M : Matrix ι ι ℝ) (t : ι → ℝ) :
    |t ⬝ᵥ (M *ᵥ t)| ≤ (∑ i, |t i|) ^ 2 * ‖M‖ := by
  have h1 : t ⬝ᵥ (M *ᵥ t) = ∑ i, ∑ k, t i * (M i k * t k) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [h1, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, mul_assoc, mul_comm |M i k|]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_norm M)
    (abs_nonneg _)) (abs_nonneg _)

end QuadraticForm

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) {a b : ℝ} {ι : Type*} [Fintype ι]

section Row

 
theorem pathMean_contrast (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) (k : ℕ) (y : ℕ → E) :
    pathMean ((S.rule hb u).future 0) (fun y => ⟪t, coordFeature W y⟫) Fin.elim0 k y =
      ⟪t, tangentCoord W (startPath S hb u k y)⟫ := by
  have : Nonempty E := nonempty_of_openSimplex u
  rw [startPath, ← state_elim0_append S hb u k (samplePrefix k y), ← integral_coordFeature_vecLaw]
  exact integral_inner Integrable.of_finite t

theorem integral_contrast_start (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) :
    ∫ y, ⟪t, coordFeature W y⟫ ∂((S.rule hb u).future 0 0 (start Fin.elim0)) =
      ⟪t, tangentCoord W (u : EuclideanSpace ℝ E)⟫ := by
  have : Nonempty E := nonempty_of_openSimplex u
  rw [HarmonicRule.future_zero, ← integral_coordFeature_vecLaw]
  exact integral_inner Integrable.of_finite t

 
noncomputable def rowVariance (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) (l k : ℕ) : (ℕ → E) → ℝ :=
  (startLaw S hb u)[fun y => ⟪t, √l • tangentCoord W (startPath S hb u (k + 1) y -
    startPath S hb u k y)⟫ ^ 2 | futureFiltration E (Fin.elim0 : Fin 0 → E) k]



theorem martingaleRow_start (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) {l : ℕ} (hl : (l : ℝ) ≤ b) (K : ℕ) :
    MartingaleRow (startLaw S hb u) (futureFiltration E (Fin.elim0 : Fin 0 → E))
        (fun k y => √l * ⟪t, tangentCoord W (startPath S hb u k y - u)⟫)
        (rowVariance S hb u W t l) (2 * (‖t‖ * ‖tangentCoord W‖) / √b) K ∧
      ∀ᵐ y ∂(startLaw S hb u),
        ∑ k ∈ Finset.range K, rowVariance S hb u W t l k y ≤ (‖t‖ * ‖tangentCoord W‖) ^ 2 := by
  have : Nonempty E := nonempty_of_openSimplex u
  have hf : Measurable fun y => ⟪t, coordFeature W y⟫ := measurable_of_countable _
  have hB := abs_inner_le_of_norm_le (norm_coordFeature_le W) t
  have hp := (harmonicSteps_start S hb u).harmonicPath hb.le hf hB Fin.elim0
  have h1 : (fun (k : ℕ) (y : ℕ → E) => √(l : ℝ) * (pathMean ((S.rule hb u).future 0)
      (fun y => ⟪t, coordFeature W y⟫) Fin.elim0 k y -
        ∫ y, ⟪t, coordFeature W y⟫ ∂((S.rule hb u).future 0 0 (start Fin.elim0)))) =
      fun k y => √l * ⟪t, tangentCoord W (startPath S hb u k y - u)⟫ := by
    funext k y
    rw [pathMean_contrast, integral_contrast_start, map_sub, inner_sub_right]
  have h2 : HarmonicPath.stepVariance (startLaw S hb u) (futureFiltration E (Fin.elim0 : Fin 0 → E))
      (pathMean ((S.rule hb u).future 0) (fun y => ⟪t, coordFeature W y⟫) Fin.elim0)
        (∫ y, ⟪t, coordFeature W y⟫ ∂((S.rule hb u).future 0 0 (start Fin.elim0))) l =
      rowVariance S hb u W t l := by
    funext k
    rw [HarmonicPath.stepVariance, rowVariance]
    congr 1
    funext y
    rw [pathMean_contrast, pathMean_contrast, inner_smul_right, map_sub, inner_sub_right]
    ring
  have h3 := hp.martingaleRow (by positivity) hb hl K
  have h4 := hp.sum_stepVariance_le hb hl K
  change MartingaleRow (startLaw S hb u) _ _ _ _ _ at h3
  rw [h1] at h3
  exact ⟨h2 ▸ h3, h2 ▸ h4⟩



theorem sum_rowVariance_ae_eq (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) (l K : ℕ) :
    ∀ᵐ y ∂(startLaw S hb u), ∑ k ∈ Finset.range K, rowVariance S hb u W t l k y =
      t.ofLp ⬝ᵥ ((∑ k ∈ Finset.range K, ((l : ℝ) * ((b + k + 1) ^ 2)⁻¹) • continuationCov
        (S.kernel (S.state hb u k (samplePrefix k y))) (startPath S hb u k y) W) *ᵥ t.ofLp) := by
  filter_upwards [ae_all_iff.2 fun k => condExp_inner_increment_sq S hb u W t l k] with y hy
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact hy k



theorem tendsto_sum_rowVariance [DecidableEq ι] (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι)
    {u : ℕ → openSimplex E} (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => startLaw S (b := a + n) (by positivity) (u n)
      {y | ε ≤ |∑ k ∈ Finset.range (n ^ 2),
          rowVariance S (b := a + n) (by positivity) (u n) W t n k y -
        t.ofLp ⬝ᵥ (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)|})
      atTop (𝓝 0) := by
  set κ : ℝ := (∑ i, |t.ofLp i|) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := sq_nonneg _
  have hδ : 0 < ε / (2 * (κ + 1)) := by positivity
  have hκδ : κ * (ε / (2 * (κ + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h1 : Tendsto (fun n : ℕ => κ * (‖tangentCoord W‖ ^ 2 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (‖tangentCoord W‖ ^ 2)).const_mul κ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_startLaw_quadVariation S ha hcont W hu hδ) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε))] with n hn
  refine measure_mono_ae ?_
  filter_upwards [sum_rowVariance_ae_eq S (b := a + n) (by positivity) (u n) W t n (n ^ 2)]
    with y hy h2
  have h3 : ε ≤ |∑ k ∈ Finset.range (n ^ 2),
      rowVariance S (b := a + n) (by positivity) (u n) W t n k y -
        t.ofLp ⬝ᵥ (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)| := h2
  change ε / (2 * (κ + 1)) < ‖quadVariation S (b := a + n) (by positivity) (u n) W n y -
    continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W‖
  by_contra hcon
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Matrix ι ι ℝ, f = fun k : ℕ =>
    ((n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹) • continuationCov
      (S.kernel (S.state (a := a + n) (by positivity) (u n) k (samplePrefix k y)))
        (startPath S (b := a + n) (by positivity) (u n) k y) W := ⟨_, rfl⟩
  have h4 : ∑ k ∈ Finset.range (n ^ 2), f k + ∑' k, f (n ^ 2 + k) =
      quadVariation S (b := a + n) (by positivity) (u n) W n y := by
    have h5 : ∑ k ∈ Finset.range (n ^ 2), f k + ∑' k, f (k + n ^ 2) =
        quadVariation S (b := a + n) (by positivity) (u n) W n y := by
      rw [hf]
      exact (summable_quadVariation S (b := a + n) (by positivity) (u n) W n
        y).sum_add_tsum_nat_add (n ^ 2)
    rw [← h5]
    exact congrArg _ (tsum_congr fun k => congrArg f (add_comm _ _))
  have h6 : ‖∑' k, f (n ^ 2 + k)‖ ≤ ‖tangentCoord W‖ ^ 2 / n := by
    rw [hf]
    exact norm_tsum_quadVariation_tail_le S ha (u n) W n y
  rw [hy, ← dotProduct_sub, ← Matrix.sub_mulVec] at h3
  have h7 := h3.trans (abs_quadratic_le _ _)
  have h8 : ‖∑ k ∈ Finset.range (n ^ 2), f k -
      continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W‖ ≤
        ε / (2 * (κ + 1)) + ‖tangentCoord W‖ ^ 2 / n := by
    have h9 : ∑ k ∈ Finset.range (n ^ 2), f k -
        continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W =
          (quadVariation S (b := a + n) (by positivity) (u n) W n y -
            continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W) - ∑' k, f (n ^ 2 + k) := by
      rw [← h4]
      abel
    rw [h9]
    exact (norm_sub_le _ _).trans (add_le_add (not_lt.1 hcon) h6)
  rw [hf] at h8
  have h10 := h7.trans (mul_le_mul_of_nonneg_left h8 hκ0)
  rw [mul_add] at h10
  linarith

 
theorem tendsto_truncated_contrast [DecidableEq ι] (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι)
    {u : ℕ → openSimplex E} (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => ((startLaw S (b := a + n) (by positivity) (u n)).map fun y =>
        √n * ⟪t, tangentCoord W
          (startPath S (b := a + n) (by positivity) (u n) (n ^ 2) y - u n)⟫).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (t.ofLp ⬝ᵥ (continuationCov (S.kernel p)
        (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)).toNNReal).toProbabilityMeasure) := by
  have hv0 := (quadratic_continuationCov_mem S p W t).1
  have hrow (n : ℕ) := martingaleRow_start S (b := a + n) (by positivity) (u n) W t (l := n)
    (by linarith) (n ^ 2)
  refine tendsto_martingaleRow_gaussianReal (M := (‖t‖ * ‖tangentCoord W‖) ^ 2)
    (K := fun n => n ^ 2) (fun n => (hrow n).1) (fun n => by positivity) ?_ (fun n => (hrow n).2)
    fun ε hε => ?_
  · have h1 : Tendsto (fun n : ℕ => √(a + n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h1
  · rw [Real.coe_toNNReal _ hv0]
    exact tendsto_sum_rowVariance S ha hcont W t hu hε

end Row

section Terminal

 
theorem ae_norm_startLimit_le (hb : 0 < b) (u : openSimplex E) :
    ∀ᵐ y ∂(startLaw S hb u), ‖startLimit S hb u y‖ ≤ 1 :=
  (ae_tendsto_startLimit S hb u).mono fun _ hy =>
    le_of_tendsto' hy.norm fun _ => norm_openSimplex_le_one _



theorem lintegral_abs_contrast_sub_le (ha : 0 < a) (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι)
    (u : openSimplex E) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal |√n * ⟪t, tangentCoord W
          (startLimit S (b := a + n) (by positivity) u y - u)⟫ -
        √n * ⟪t, tangentCoord W (startPath S (b := a + n) (by positivity) u (n ^ 2) y - u)⟫|
          ∂(startLaw S (b := a + n) (by positivity) u) ≤
      ENNReal.ofReal (‖t‖ * ‖tangentCoord W‖ * √(4 / n)) := by
  set μ := startLaw S (b := a + n) (by positivity) u with hμ
  set D : (ℕ → E) → ℝ := fun y => √n * ‖startLimit S (b := a + n) (by positivity) u y -
    startPath S (b := a + n) (by positivity) u (n ^ 2) y‖ with hD
  have hDm : Measurable D := (((measurable_startLimit S _ u).sub
    (measurable_startPath S _ u (n ^ 2))).norm).const_mul _
  have hD2 : MemLp D 2 μ := by
    refine MemLp.of_bound hDm.aestronglyMeasurable (√n * 2) ?_
    filter_upwards [ae_norm_startLimit_le S (b := a + n) (by positivity) u] with y hy
    rw [hD, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _)
    exact (add_le_add hy (norm_openSimplex_le_one _)).trans (by norm_num)
  have h1 : ∫ y, |D y| ∂μ ≤ √(4 / n) := by
    refine integral_abs_le_sqrt hD2 ?_
    have h2 (y : ℕ → E) : D y ^ 2 = n * ‖startLimit S (b := a + n) (by positivity) u y -
        startPath S (b := a + n) (by positivity) u (n ^ 2) y‖ ^ 2 := by
      rw [hD, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [h2]
    rw [integral_const_mul]
    obtain ⟨h3, h4⟩ := mul_integral_norm_sq_startLimit_sub_le S ha u n
    exact h3.trans h4
  have h5 (y : ℕ → E) : |√n * ⟪t, tangentCoord W
        (startLimit S (b := a + n) (by positivity) u y - u)⟫ -
      √n * ⟪t, tangentCoord W (startPath S (b := a + n) (by positivity) u (n ^ 2) y - u)⟫| ≤
        ‖t‖ * ‖tangentCoord W‖ * |D y| := by
    have h7 : |D y| = √n * ‖startLimit S (b := a + n) (by positivity) u y -
        startPath S (b := a + n) (by positivity) u (n ^ 2) y‖ :=
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have h6 := (abs_real_inner_le_norm t (tangentCoord W
      (startLimit S (b := a + n) (by positivity) u y -
        startPath S (b := a + n) (by positivity) u (n ^ 2) y))).trans
      (mul_le_mul_of_nonneg_left ((tangentCoord W).le_opNorm _) (norm_nonneg t))
    rw [h7, ← mul_sub, ← inner_sub_right, ← map_sub, sub_sub_sub_cancel_right, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq (by ring)
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h5 y)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hD2.integrable one_le_two).abs.const_mul _)
    (ae_of_all _ fun y => by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by positivity))

 
theorem tendsto_terminal_contrast [DecidableEq ι] (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι)
    {u : ℕ → openSimplex E} (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => ((startLaw S (b := a + n) (by positivity) (u n)).map fun y =>
        √n * ⟪t, tangentCoord W
          (startLimit S (b := a + n) (by positivity) (u n) y - u n)⟫).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (t.ofLp ⬝ᵥ (continuationCov (S.kernel p)
        (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)).toNNReal).toProbabilityMeasure) := by
  have hm {f : (ℕ → E) → EuclideanSpace ℝ E} (hf : Measurable f) (n : ℕ) (v : EuclideanSpace ℝ E) :
      Measurable fun y => √n * ⟪t, tangentCoord W (f y - v)⟫ :=
    (measurable_const.inner ((tangentCoord W).continuous.measurable.comp
      (hf.sub_const v))).const_mul _
  refine tendsto_map_of_lintegral_abs_sub (fun n => hm (measurable_startLimit S _ (u n)) n _)
    (fun n => hm (measurable_startPath S _ (u n) (n ^ 2)) n _)
    (tendsto_truncated_contrast S ha hcont W t hu) ?_
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖t‖ * ‖tangentCoord W‖ * √(4 / n))) atTop
      (𝓝 0) := by
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat 4)).const_mul (‖t‖ * ‖tangentCoord W‖)
    rw [Real.sqrt_zero, mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => lintegral_abs_contrast_sub_le S ha W t (u n) n




theorem tendstoInDistribution_startLimit_of_rows [DecidableEq ι] (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) {U : Matrix E ι ℝ} (hP : U * Uᵀ = simplexProjector E)
    {u : ℕ → openSimplex E} (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (multivariateGaussian 0
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) ν) :
    TendstoInDistribution (fun (n : ℕ) y =>
        √n • tangentCoord U (startLimit S (b := a + n) (by positivity) (u n) y - u n))
      atTop Z (fun n : ℕ => startLaw S (b := a + n) (by positivity) (u n)) ν := by
  have hm (n : ℕ) : Measurable fun y =>
      √n • tangentCoord U (startLimit S (b := a + n) (by positivity) (u n) y - u n) :=
    ((tangentCoord U).continuous.measurable.comp ((measurable_startLimit S _ (u n)).sub_const
      _)).const_smul (√(n : ℝ))
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) hZ.aemeasurable
    fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (tendsto_terminal_contrast S ha hcont U t hu) 1
  have hv0 := (quadratic_continuationCov_mem S p U t).1
  have h2 : charFun (ν.map Z) t = charFun (gaussianReal 0 (t.ofLp ⬝ᵥ (continuationCov (S.kernel p)
      (p : EuclideanSpace ℝ E) U *ᵥ t.ofLp)).toNNReal) 1 := by
    rw [hZ.map_eq, ← continuationCov_eq_tangent (S.kernel p) p.2.2 hP, charFun_continuationGaussian,
      charFun_gaussianReal, Real.coe_toNNReal _ hv0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h2]
  refine h1.congr fun n => ?_
  rw [charFun_map_eq_charFun_map_inner_one (hm n).aemeasurable]
  simp only [Measure.coe_toProbabilityMeasure, real_inner_comm, real_inner_smul_right]

end Terminal

end CovarianceLoss.ContinuationLimit
