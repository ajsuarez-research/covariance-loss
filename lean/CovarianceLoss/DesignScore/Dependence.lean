import CovarianceLoss.DesignScore.Limit
import CovarianceLoss.GaussianLocationCoverage
import Probability.Gaussian





















namespace CovarianceLoss.DesignScore

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open Agreement.Probability (samplePrefix measurable_samplePrefix)
open CovarianceLoss.DesignScore.ScoreFamily (withCovariate measurable_withCovariate)
open CovarianceLoss.GaussianInterval (equalTailed stdCDF normalQuantile)
open CovarianceLoss.GaussianInterval.GaussianLocation (translated_quantile sample_mean_law)
open scoped ENNReal NNReal RealInnerProductSpace Ring Topology

universe u

section NormalFamily

 
theorem hasDerivAt_log_gaussianPDFReal (t y : ℝ) :
    HasDerivAt (fun s => Real.log (gaussianPDFReal s 1 y)) (y - t) t := by
  have h0 (s : ℝ) : Real.log (gaussianPDFReal s 1 y) =
      Real.log (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ + -(y - s) ^ 2 / (2 * (1 : ℝ≥0)) := by
    rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  simp only [h0]
  have h1 := (((hasDerivAt_id t).const_sub y).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
  refine (h1.const_add (Real.log (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹)).congr_deriv ?_
  simp

theorem withDensity_gaussianPDFReal (t : ℝ) :
    (volume.withDensity fun y => ENNReal.ofReal (gaussianPDFReal t 1 y)) = gaussianReal t 1 :=
  (gaussianReal_of_var_ne_zero t one_ne_zero).symm

theorem memLp_sub_gaussianReal (t : ℝ) : MemLp (fun y => y - t) 2 (gaussianReal t 1) :=
  (memLp_id_gaussianReal 2).sub (memLp_const t)

theorem integral_sub_sq_gaussianReal (t : ℝ) : ∫ y, (y - t) ^ 2 ∂(gaussianReal t 1) = 1 := by
  have h1 := variance_fun_id_gaussianReal (μ := t) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h1
  simpa using h1

theorem measurable_gaussianPDFReal_pair :
    Measurable fun q : ℝ × ℝ => gaussianPDFReal q.1 1 q.2 := by
  simp only [gaussianPDFReal]
  fun_prop

theorem integral_sub_gaussianReal (t : ℝ) : ∫ y, (y - t) ∂(gaussianReal t 1) = 0 := by
  have h1 : Integrable (fun y : ℝ => y) (gaussianReal t 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_sub h1 (integrable_const t), integral_id_gaussianReal]
  simp

 
noncomputable def normalFamily : ScoreFamily ℝ :=
  ScoreFamily.ofDensity volume (fun q => gaussianPDFReal q.1 1 q.2) (fun q => q.2 - q.1)
    measurable_gaussianPDFReal_pair (fun t => lintegral_gaussianPDFReal_eq_one t one_ne_zero)
    hasDerivAt_log_gaussianPDFReal
    (fun t => by
      rw [withDensity_gaussianPDFReal]
      exact integral_sub_gaussianReal t)
    (fun t => by
      rw [withDensity_gaussianPDFReal]
      exact (memLp_sub_gaussianReal t).integrable_sq)
    (fun t => by
      rw [withDensity_gaussianPDFReal, integral_sub_sq_gaussianReal]
      exact one_pos)

theorem normalFamily_law (t : ℝ) : normalFamily.law t = gaussianReal t 1 := by
  rw [← withDensity_gaussianPDFReal]
  exact Kernel.withDensity_apply _ measurable_gaussianPDFReal_pair.ennreal_ofReal t

theorem normalFamily_score (t y : ℝ) : normalFamily.score (t, y) = y - t := rfl

theorem normalFamily_weight (t : ℝ) : normalFamily.weight t = 1 := by
  rw [ScoreFamily.weight, normalFamily_law]
  exact integral_sub_sq_gaussianReal t

end NormalFamily

section Scalar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem smul_one_add_smul_one (c d : ℝ) :
    c • (1 : H →L[ℝ] H) + d • (1 : H →L[ℝ] H) = (c + d) • (1 : H →L[ℝ] H) :=
  (add_smul c d _).symm

theorem smul_one_sub_smul_one (c d : ℝ) :
    c • (1 : H →L[ℝ] H) - d • (1 : H →L[ℝ] H) = (c - d) • (1 : H →L[ℝ] H) :=
  (sub_smul c d _).symm

 
noncomputable def smulOne (c : ℝ) (hc : c ≠ 0) : (H →L[ℝ] H)ˣ where
  val := c • 1
  inv := c⁻¹ • 1
  val_inv := by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]
  inv_val := by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc, one_smul]

theorem inverse_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : H →L[ℝ] H))⁻¹ʳ = c⁻¹ • (1 : H →L[ℝ] H) :=
  Ring.inverse_unit (smulOne c hc)

theorem isPositive_smul_one {c : ℝ} (hc : 0 ≤ c) : (c • (1 : H →L[ℝ] H)).IsPositive :=
  ContinuousLinearMap.IsPositive.smul_of_nonneg ContinuousLinearMap.isPositive_one hc

theorem isUnit_smul_one {c : ℝ} (hc : c ≠ 0) : IsUnit (c • (1 : H →L[ℝ] H)) := ⟨smulOne c hc, rfl⟩

end Scalar

section Line

 
noncomputable def point (s : ℝ) : Vec (Fin 1) := EuclideanSpace.single 0 s

theorem point_apply (s : ℝ) : point s 0 = s := by simp [point]

theorem inner_point (s : ℝ) (x : Vec (Fin 1)) : ⟪point s, x⟫ = s * x 0 := by
  rw [point, EuclideanSpace.inner_single_left]
  simp

theorem point_coord (x : Vec (Fin 1)) : point (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0, point_apply]

theorem outer_point (s : ℝ) : outer (point s) = s ^ 2 • (1 : Mat (Fin 1)) := by
  ext x i
  change (⟪point s, x⟫ • point s) i = (s ^ 2 • x) i
  rw [Subsingleton.elim i 0, inner_point, PiLp.smul_apply, PiLp.smul_apply, point_apply]
  simp only [smul_eq_mul]
  ring

end Line

section Residual

variable {ι : Type} [Fintype ι] (b : Vec ι) (A : Mat ι) (P : Measure (Vec ι))
  [IsProbabilityMeasure P]

 
noncomputable def residual (k : ℕ) (ω : ℕ → Vec ι × ℝ) : ℝ :=
  (ω k).2 - ⟪normalFamily.coef b A k ω, (ω k).1⟫



theorem residual_law (k : ℕ) :
    HasLaw (residual b A k) (gaussianReal 0 1) (normalFamily.resampling b A P) ∧
      IndepFun (withCovariate k) (residual b A k) (normalFamily.resampling b A P) := by
  let c : Vec ι × ℝ := (0, 0)
  let t : (Fin k → Vec ι × ℝ) × Vec ι → ℝ := fun z =>
    ⟪normalFamily.coef b A k (extendBy c k z.1), z.2⟫
  have ht : Measurable t := by
    have h1 : Measurable fun z : (Fin k → Vec ι × ℝ) × Vec ι =>
        normalFamily.coef b A k (extendBy c k z.1) :=
      (normalFamily.measurable_coef b A k).comp ((measurable_extendBy c k).comp measurable_fst)
    exact h1.inner measurable_snd
  have he (ω : ℕ → Vec ι × ℝ) : t (withCovariate k ω) = ⟪normalFamily.coef b A k ω, (ω k).1⟫ :=
    congrArg (fun β => ⟪β, (ω k).1⟫) (normalFamily.coef_design b A c k ω)
  have h1 := normalFamily.hasCondDistrib_outcome b A P k measurable_id ht he
  have hU : AEMeasurable (withCovariate k) (normalFamily.resampling b A P) :=
    (measurable_withCovariate k).aemeasurable
  have hZ : AEMeasurable (residual b A k) (normalFamily.resampling b A P) := by
    unfold residual
    fun_prop
  have h2 := condDistrib_function h1 (g := fun q => q.2 - t q.1) (by fun_prop)
  have h3 : (fun ω => (ω k).2 - t (withCovariate k ω)) = residual b A k :=
    funext fun ω => by rw [he]; rfl
  have h4 : HasCondDistrib (residual b A k) (withCovariate k)
      (Kernel.const _ (gaussianReal 0 1)) (normalFamily.resampling b A P) := by
    refine (hasCondDistrib_iff_condDistrib_ae_eq hU hZ).2 ?_
    simp only [id_eq, h3] at h2
    filter_upwards [h2] with z hz
    rw [hz, Kernel.comap_apply, normalFamily_law, gaussianReal_map_sub_const, sub_self,
      Kernel.const_apply]
  have h5 := h4.hasLaw_of_const
  exact ⟨h5, (indepFun_iff_hasCondDistrib_const_of_hasLaw hU h5).2 h4⟩

end Residual

section FixedCovariate

 
theorem secondMomentPosDef_dirac {s : ℝ} (hs : s ≠ 0) :
    SecondMomentPosDef (Measure.dirac (point s)) where
  integrable := integrable_dirac (by finiteness)
  posDef u hu := by
    have h1 : u 0 ≠ 0 := fun h => hu (by rw [← point_coord u, h]; simp [point])
    rw [integral_dirac, inner_outer, ← sq, real_inner_comm, inner_point]
    positivity

 
theorem ae_covariate (b : Vec (Fin 1)) (A : Mat (Fin 1)) (s : ℝ) :
    ∀ᵐ ω ∂(normalFamily.resampling b A (Measure.dirac (point s))), ∀ k, (ω k).1 = point s := by
  refine ae_all_iff.2 fun k => ?_
  have h1 := (normalFamily.hasLaw_covariate b A (Measure.dirac (point s)) k).1
  refine ae_of_ae_map (f := fun ω : ℕ → Vec (Fin 1) × ℝ => (ω k).1) (p := fun x => x = point s)
    h1.aemeasurable ?_
  rw [h1.map_eq, ae_dirac_eq]
  exact rfl

 
theorem info_point (a s : ℝ) (b : Vec (Fin 1)) (N : ℕ) {ω : ℕ → Vec (Fin 1) × ℝ}
    (h : ∀ k, (ω k).1 = point s) :
    normalFamily.info b (a • (1 : Mat (Fin 1))) N ω = (a + N * s ^ 2) • (1 : Mat (Fin 1)) := by
  induction N with
  | zero => simp [ScoreFamily.info_zero]
  | succ N ih =>
    have h1 : rankOne ℝ (point s) (point s) = s ^ 2 • (1 : Mat (Fin 1)) := outer_point s
    have h2 : a + (N + 1 : ℕ) * s ^ 2 = a + N * s ^ 2 + s ^ 2 := by
      push_cast
      ring
    rw [ScoreFamily.info_succ, ih, h N, normalFamily_weight, one_smul, h1, h2]
    exact smul_one_add_smul_one _ _

variable {a : ℝ} (ha : 0 < a) (s : ℝ)

include ha

theorem add_mul_sq_pos (N : ℕ) : 0 < a + N * s ^ 2 := by positivity



theorem integral_inverse_info_point (b : Vec (Fin 1)) (N : ℕ) :
    ∫ ω, (normalFamily.info b (a • (1 : Mat (Fin 1))) N ω)⁻¹ʳ
      ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point s))) =
        (a + N * s ^ 2)⁻¹ • (1 : Mat (Fin 1)) := by
  have h1 : ∀ᵐ ω ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point s))),
      (normalFamily.info b (a • (1 : Mat (Fin 1))) N ω)⁻¹ʳ =
        (a + N * s ^ 2)⁻¹ • (1 : Mat (Fin 1)) := by
    filter_upwards [ae_covariate b (a • 1) s] with ω hω
    rw [info_point a s b N hω, inverse_smul_one (add_mul_sq_pos ha s N).ne']
  rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]

 
theorem integral_outer_sub_point (b : Vec (Fin 1)) (N : ℕ) :
    ∫ ω, outer (normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω - b)
      ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point s))) =
        (a⁻¹ - (a + N * s ^ 2)⁻¹) • (1 : Mat (Fin 1)) := by
  rw [normalFamily.integral_outer_sub_start b _ (isPositive_smul_one ha.le)
    (isUnit_smul_one ha.ne') N, integral_inverse_info_point ha s b N, inverse_smul_one ha.ne']
  exact smul_one_sub_smul_one _ _

 
noncomputable def residualFactor (a s : ℝ) (N : ℕ) : ℝ :=
  √(1 + (a + N * s ^ 2)⁻¹ * s ^ 2) * (a + (N + 1 : ℕ) * s ^ 2)⁻¹ * s

theorem residualFactor_sq (N : ℕ) :
    residualFactor a s N ^ 2 = (a + N * s ^ 2)⁻¹ - (a + (N + 1 : ℕ) * s ^ 2)⁻¹ := by
  have h1 := add_mul_sq_pos ha s N
  have h2 := add_mul_sq_pos ha s (N + 1)
  have h3 : a + (N + 1 : ℕ) * s ^ 2 = a + N * s ^ 2 + s ^ 2 := by
    push_cast
    ring
  rw [residualFactor, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [h3] at h2 ⊢
  field_simp
  ring

 
theorem coef_point_succ (b : Vec (Fin 1)) (N : ℕ) {ω : ℕ → Vec (Fin 1) × ℝ}
    (h : ∀ k, (ω k).1 = point s) :
    normalFamily.coef b (a • (1 : Mat (Fin 1))) (N + 1) ω 0 =
      normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω 0 +
        residualFactor a s N * residual b (a • (1 : Mat (Fin 1))) N ω := by
  have h1 : normalFamily.scale b (normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω)
      (normalFamily.info b (a • (1 : Mat (Fin 1))) N ω) (point s) =
        √(1 + (a + N * s ^ 2)⁻¹ * s ^ 2) := by
    rw [ScoreFamily.scale, info_point a s b N h, inverse_smul_one (add_mul_sq_pos ha s N).ne',
      normalFamily_weight, normalFamily_weight, inner_point]
    change √(1 / 1 * (1 + 1 * (s * ((a + N * s ^ 2)⁻¹ * point s 0)))) = _
    rw [point_apply]
    congr 1
    ring
  rw [ScoreFamily.coef_succ, h N, h1, info_point a s b (N + 1) h,
    inverse_smul_one (add_mul_sq_pos ha s (N + 1)).ne', normalFamily_score, residual, h N,
    residualFactor]
  change normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω 0 + √(1 + (a + N * s ^ 2)⁻¹ * s ^ 2) *
    ((a + (N + 1 : ℕ) * s ^ 2)⁻¹ *
      (((ω N).2 - ⟪normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω, point s⟫) * point s 0)) = _
  rw [point_apply]
  ring

theorem inv_sub_inv_nonneg (N : ℕ) : 0 ≤ a⁻¹ - (a + N * s ^ 2)⁻¹ :=
  sub_nonneg.2 (inv_anti₀ ha (le_add_of_nonneg_right (by positivity)))




theorem hasLaw_coef_point (b : Vec (Fin 1)) (N : ℕ) :
    HasLaw (fun ω => normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω 0)
      (gaussianReal (b 0) (a⁻¹ - (a + N * s ^ 2)⁻¹).toNNReal)
      (normalFamily.resampling b (a • 1) (Measure.dirac (point s))) := by
  induction N with
  | zero =>
    have h1 : (a⁻¹ - (a + (0 : ℕ) * s ^ 2)⁻¹).toNNReal = 0 := by simp
    rw [h1, gaussianReal_zero_var]
    change HasLaw (fun _ : ℕ → Vec (Fin 1) × ℝ => b 0) (Measure.dirac (b 0)) _
    exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | succ N ih =>
    set μ := normalFamily.resampling b (a • (1 : Mat (Fin 1))) (Measure.dirac (point s)) with hμ
    have h1 := residual_law b (a • (1 : Mat (Fin 1))) (Measure.dirac (point s)) N
    have h2 : HasLaw (fun ω => residualFactor a s N * residual b (a • (1 : Mat (Fin 1))) N ω)
        (gaussianReal 0 (residualFactor a s N ^ 2).toNNReal) μ := by
      have h3 := gaussianReal_const_mul h1.1 (residualFactor a s N)
      rw [mul_zero, mul_one] at h3
      convert h3 using 2
      ext
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      rfl
    have h4 : IndepFun (fun ω => normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω 0)
        (fun ω => residualFactor a s N * residual b (a • (1 : Mat (Fin 1))) N ω) μ := by
      let c : Vec (Fin 1) × ℝ := (0, 0)
      have h5 : Measurable fun z : (Fin N → Vec (Fin 1) × ℝ) × Vec (Fin 1) =>
          normalFamily.coef b (a • (1 : Mat (Fin 1))) N (extendBy c N z.1) 0 := by
        have h6 : Measurable fun z : (Fin N → Vec (Fin 1) × ℝ) × Vec (Fin 1) =>
            normalFamily.coef b (a • (1 : Mat (Fin 1))) N (extendBy c N z.1) :=
          (normalFamily.measurable_coef b _ N).comp
            ((measurable_extendBy c N).comp measurable_fst)
        fun_prop
      have h7 := h1.2.comp h5 (measurable_const_mul (residualFactor a s N))
      refine h7.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl)
      exact congrArg (fun β : Vec (Fin 1) => β 0) (normalFamily.coef_design b _ c N ω)
    have h8 := gaussianReal_add_gaussianReal_of_indepFun h4 ih h2
    refine ⟨by fun_prop, ?_⟩
    have h9 : (fun ω => normalFamily.coef b (a • (1 : Mat (Fin 1))) (N + 1) ω 0) =ᵐ[μ]
        (fun ω => normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω 0) +
          fun ω => residualFactor a s N * residual b (a • (1 : Mat (Fin 1))) N ω := by
      filter_upwards [ae_covariate b (a • 1) s] with ω hω
      exact coef_point_succ ha s b N hω
    rw [Measure.map_congr h9, h8, add_zero, residualFactor_sq ha,
      ← Real.toNNReal_add (inv_sub_inv_nonneg ha s N) (by rw [← residualFactor_sq ha]; positivity)]
    congr 2
    ring

 
theorem map_posterior_point (hs : s ≠ 0) (b : Vec (Fin 1)) :
    (normalFamily.posterior b (a • (1 : Mat (Fin 1))) (Measure.dirac (point s))).map
      (fun β => β 0) = gaussianReal (b 0) a⁻¹.toNNReal := by
  have h0 : (normalFamily.posterior b (a • (1 : Mat (Fin 1))) (Measure.dirac (point s))).map
      (fun β => β 0) = (normalFamily.resampling b (a • (1 : Mat (Fin 1)))
        (Measure.dirac (point s))).map fun ω => normalFamily.limit b (a • 1) ω 0 :=
    Measure.map_map (by fun_prop) (normalFamily.measurable_limit b _)
  rw [h0]
  refine Agreement.Probability.map_eq_gaussianReal_of_tendsto (fun N => ?_) ?_ ?_ ?_
    fun N => (hasLaw_coef_point ha s b N).map_eq
  · fun_prop
  · fun_prop
  · filter_upwards [normalFamily.ae_tendsto_coef b (Measure.dirac (point s))
      (isPositive_smul_one ha.le) (isUnit_smul_one ha.ne')] with ω hω
    have h2 : Continuous fun β : Vec (Fin 1) => β 0 := by fun_prop
    exact (h2.tendsto _).comp hω
  · have h1 : 0 < s ^ 2 := by positivity
    have h3 : Tendsto (fun N : ℕ => (a + N * s ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const h1)).inv_tendsto_atTop
    refine (continuous_real_toNNReal.tendsto _).comp ?_
    simpa using h3.const_sub a⁻¹

end FixedCovariate

section DesignLaw



theorem ScoreFamily.integral_inverse_info_one {ι E : Type u} [Fintype ι] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (R : ScoreFamily E) (b : Vec ι) (A : Mat ι)
    (P : Measure (Vec ι)) [IsProbabilityMeasure P] :
    ∫ ω, (R.info b A 1 ω)⁻¹ʳ ∂(R.resampling b A P) =
      ∫ x, (A + R.weight ⟪b, x⟫ • rankOne ℝ x x)⁻¹ʳ ∂P := by
  have h1 : Measurable fun x : Vec ι => (A + R.weight ⟪b, x⟫ • rankOne ℝ x x)⁻¹ʳ := by
    have h2 : Measurable fun x : Vec ι => R.weight ⟪b, x⟫ • rankOne ℝ x x :=
      (R.measurable_weight.comp (by fun_prop)).smul continuous_rankOne_self.measurable
    exact (measurable_inverse (R := Mat ι)).comp (h2.const_add A)
  exact (R.hasLaw_covariate b A P 0).1.integral_comp h1.aestronglyMeasurable

theorem smul_one_injective {c d : ℝ} (h : c • (1 : Mat (Fin 1)) = d • (1 : Mat (Fin 1))) :
    c = d := by
  have h1 : c * point 1 0 = d * point 1 0 :=
    congrArg (fun T : Mat (Fin 1) => T (point 1) 0) h
  simpa only [point_apply, mul_one] using h1







theorem variation_left_depends_on_design {a s t : ℝ} (ha : 0 < a) (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : s ^ 2 ≠ t ^ 2) (b : Vec (Fin 1)) {N : ℕ} (hN : N ≠ 0) :
    SecondMomentPosDef (Measure.dirac (point s)) ∧ SecondMomentPosDef (Measure.dirac (point t)) ∧
      ∫ ω, (normalFamily.info b (a • (1 : Mat (Fin 1))) N ω)⁻¹ʳ
          ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point s))) ≠
        ∫ ω, (normalFamily.info b (a • (1 : Mat (Fin 1))) N ω)⁻¹ʳ
          ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point t))) ∧
      ∫ ω, outer (normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω - b)
          ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point s))) ≠
        ∫ ω, outer (normalFamily.coef b (a • (1 : Mat (Fin 1))) N ω - b)
          ∂(normalFamily.resampling b (a • 1) (Measure.dirac (point t))) ∧
      covarianceBilin (normalFamily.posterior b (a • 1) (Measure.dirac (point s))) =
        covarianceBilin (normalFamily.posterior b (a • 1) (Measure.dirac (point t))) := by
  have h1 : (a + N * s ^ 2)⁻¹ ≠ (a + N * t ^ 2)⁻¹ := fun h => hst
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) (add_left_cancel (inv_injective h)))
  refine ⟨secondMomentPosDef_dirac hs, secondMomentPosDef_dirac ht, ?_, ?_,
    (normalFamily.moments_posterior_eq b (isPositive_smul_one ha.le) (isUnit_smul_one ha.ne')
      (secondMomentPosDef_dirac hs) (secondMomentPosDef_dirac ht)).2⟩
  · rw [integral_inverse_info_point ha, integral_inverse_info_point ha]
    exact fun h => h1 (smul_one_injective h)
  · rw [integral_outer_sub_point ha, integral_outer_sub_point ha]
    exact fun h => h1 (sub_right_injective (smul_one_injective h))

end DesignLaw

section SamplingLaw



theorem startInfo_ones (b : Vec (Fin 1)) (n : ℕ) :
    normalFamily.startInfo b (fun _ : Fin n => point 1) 0 = (n : ℝ) • (1 : Mat (Fin 1)) := by
  have h1 : rankOne ℝ (point 1) (point 1) = (1 : Mat (Fin 1)) := by
    have h2 := outer_point 1
    rwa [one_pow, one_smul] at h2
  rw [ScoreFamily.startInfo]
  simp only [normalFamily_weight, one_smul, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show Matrix.diagonal (0 : Fin 1 → ℝ) = 0 from Matrix.diagonal_zero, map_zero, add_zero]
  exact (Nat.cast_smul_eq_nsmul ℝ n _).symm



theorem sum_score_mean {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∑ j, normalFamily.score (⟪point ((n : ℝ)⁻¹ * ∑ i, y i), point 1⟫, y j) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [normalFamily_score, inner_point, point_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_inv_cancel_left₀ hn', sub_self]



noncomputable def simulatedLaw (n : ℕ) (s : ℝ) (N : ℕ) (t : ℝ) : Measure ℝ :=
  (normalFamily.resampling (point t) (normalFamily.startInfo (point t) (fun _ : Fin n => point 1) 0)
    (Measure.dirac (point s))).map fun ω => normalFamily.coef (point t)
      (normalFamily.startInfo (point t) (fun _ : Fin n => point 1) 0) N ω 0

 
noncomputable def limitLaw (n : ℕ) (s t : ℝ) : Measure ℝ :=
  (normalFamily.posterior (point t) (normalFamily.startInfo (point t) (fun _ : Fin n => point 1) 0)
    (Measure.dirac (point s))).map fun β => β 0

theorem simulatedLaw_eq {n : ℕ} (hn : 0 < n) (s : ℝ) (N : ℕ) (t : ℝ) :
    simulatedLaw n s N t = gaussianReal t ((n : ℝ)⁻¹ - (n + N * s ^ 2)⁻¹).toNNReal := by
  rw [simulatedLaw, startInfo_ones, (hasLaw_coef_point (Nat.cast_pos.2 hn) s (point t) N).map_eq,
    point_apply]

theorem limitLaw_eq {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    limitLaw n s t = gaussianReal t (n : ℝ)⁻¹.toNNReal := by
  rw [limitLaw, startInfo_ones, map_posterior_point (Nat.cast_pos.2 hn) s hs, point_apply]





noncomputable def coverage (K : ℝ → Measure ℝ) (n : ℕ) (θ : ℝ) (v : ℝ≥0) (α : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n => gaussianReal θ v).real
    {y | θ ∈ equalTailed (K ((n : ℝ)⁻¹ * ∑ i, y i)) α}

theorem coverage_eq {K : ℝ → Measure ℝ} {w : ℝ≥0} (hw : 0 < w) (hK : ∀ t, K t = gaussianReal t w)
    {n : ℕ} (hn : 0 < n) (θ : ℝ) {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    coverage K n θ v α = 2 * stdCDF (normalQuantile (1 - α / 2) * √(n * w / v)) - 1 := by
  have hp : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hq : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hp.2, sub_lt_self _ hp.1⟩
  set z := normalQuantile (1 - α / 2) with hz'
  have hz : 0 < z := (GaussianInterval.gaussianReal_Icc_normalQuantile hα).2
  have hr : 0 ≤ √w * z := mul_nonneg (Real.sqrt_nonneg _) hz.le
  have hz2 : normalQuantile (α / 2) = -z := by
    rw [hz', GaussianInterval.normalQuantile_one_sub hp.1 hp.2, neg_neg]
  have he : {y : Fin n → ℝ | θ ∈ equalTailed (K ((n : ℝ)⁻¹ * ∑ i, y i)) α} =
      (fun y : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, y i) ⁻¹' Set.Icc (θ - √w * z) (θ + √w * z) := by
    ext y
    rw [Set.mem_ofPred, equalTailed, hK, translated_quantile _ hw hp, translated_quantile _ hw hq,
      hz2, ← hz', Set.mem_Icc, Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hvar : (v / n : ℝ≥0) ≠ 0 := by positivity
  have hm := GaussianInterval.gaussianReal_real_Icc_centered θ hvar hr
  rw [← sample_mean_law hn θ v, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Icc, NNReal.coe_div, NNReal.coe_natCast] at hm
  rw [coverage, he, Measure.real, hm]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hv' : (0 : ℝ) < v := hv
  have heq : √w * z / √((v : ℝ) / n) = z * √(n * w / v) := by
    rw [show (n : ℝ) * w / v = w / (v / n) by field_simp, Real.sqrt_div (NNReal.coe_nonneg w)]
    ring
  rw [heq]




theorem coverage_simulatedLaw {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) {N : ℕ} (hN : N ≠ 0) (θ : ℝ)
    {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    coverage (simulatedLaw n s N) n θ v α = 2 * stdCDF (normalQuantile (1 - α / 2) *
      √(N * s ^ 2 / ((n + N * s ^ 2) * v))) - 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hs' : 0 < s ^ 2 := by positivity
  have hv' : (0 : ℝ) < v := hv
  have h1 : (n : ℝ)⁻¹ - (n + N * s ^ 2)⁻¹ = N * s ^ 2 / (n * (n + N * s ^ 2)) := by
    field_simp
    ring
  have h2 : 0 < (n : ℝ)⁻¹ - (n + N * s ^ 2)⁻¹ := by
    rw [h1]
    positivity
  rw [coverage_eq (Real.toNNReal_pos.2 h2) (simulatedLaw_eq hn s N) hn θ hv hα,
    Real.coe_toNNReal _ h2.le, h1]
  congr 5
  field_simp



theorem coverage_limitLaw {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    coverage (limitLaw n s) n θ v α = 2 * stdCDF (normalQuantile (1 - α / 2) / √v) - 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn'
  rw [coverage_eq (Real.toNNReal_pos.2 h1) (limitLaw_eq hn hs) hn θ hv hα,
    Real.coe_toNNReal _ h1.le, mul_inv_cancel₀ hn'.ne', Real.sqrt_div zero_le_one, Real.sqrt_one,
    mul_one_div]










theorem coverage_depends_on_sampling_law {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ t, (limitLaw n s t).map (fun r => r - t) = gaussianReal 0 (n : ℝ)⁻¹.toNNReal) ∧
      coverage (limitLaw n s) n θ 1 α = 1 - α ∧
        ∀ v : ℝ≥0, 1 < v → coverage (limitLaw n s) n θ v α < 1 - α := by
  have hz := (GaussianInterval.gaussianReal_Icc_normalQuantile hα).2
  have hF : stdCDF (normalQuantile (1 - α / 2)) = 1 - α / 2 :=
    GaussianInterval.stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])
  refine ⟨fun t => ?_, ?_, fun v hv => ?_⟩
  · rw [limitLaw_eq hn hs, gaussianReal_map_sub_const, sub_self]
  · rw [coverage_limitLaw hn hs θ one_pos hα, NNReal.coe_one, Real.sqrt_one, div_one, hF]
    ring
  · rw [coverage_limitLaw hn hs θ (zero_lt_one.trans hv) hα]
    have h1 : (1 : ℝ) < √v := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hv
    have h2 := GaussianInterval.strictMono_stdCDF (div_lt_self hz h1)
    linarith

end SamplingLaw

end CovarianceLoss.DesignScore
