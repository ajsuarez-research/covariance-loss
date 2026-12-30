import CovarianceLoss.TraceNorm
import CovarianceLoss.MeanSquareLimit

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def traceENorm (A : H →L[ℝ] H) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (u : Fin d → H) (v : Fin d → H) (_ : Orthonormal ℝ u) (_ : Orthonormal ℝ v),
    ENNReal.ofReal (∑ i, ‖⟪A (u i), v i⟫‖)

theorem traceENorm_le_iff {A : H →L[ℝ] H} {C : ℝ} (hc : 0 ≤ C) :
    traceENorm A ≤ ENNReal.ofReal C ↔ TraceNormLE A C := by
  simp only [traceENorm, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hc, TraceNormLE]

theorem traceENorm_lsc : LowerSemicontinuous (traceENorm (H := H)) := by
  unfold traceENorm
  refine lowerSemicontinuous_iSup fun d ↦ lowerSemicontinuous_iSup fun u ↦
    lowerSemicontinuous_iSup fun v ↦ lowerSemicontinuous_iSup fun _ ↦
    lowerSemicontinuous_iSup fun _ ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

theorem traceNormLE_rankOne (x y : H) : TraceNormLE (rankOne ℝ x y) (‖x‖ * ‖y‖) := by
  intro d u v hu hv
  simp only [rankOne_apply, real_inner_smul_left, norm_mul]
  simp_rw [fun i ↦ real_inner_comm (u i) y, fun i ↦ real_inner_comm (v i) x]
  rw [mul_comm ‖x‖ ‖y‖]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have bound (f : Fin d → H) (hf : Orthonormal ℝ f) (z : H) :
      √(∑ i, ‖⟪f i, z⟫‖ ^ 2) ≤ ‖z‖ :=
    (Real.sqrt_le_sqrt (hf.sum_inner_products_le z)).trans (Real.sqrt_sq (norm_nonneg _)).le
  exact mul_le_mul (bound u hu y) (bound v hv x) (Real.sqrt_nonneg _) (norm_nonneg _)

theorem traceNormLE_rankOne_sub (x y : H) :
    TraceNormLE (rankOne ℝ x x - rankOne ℝ y y) ((‖x‖ + ‖y‖) * ‖x - y‖) := by
  have he : rankOne ℝ x x - rankOne ℝ y y =
      rankOne ℝ x (x - y) + rankOne ℝ (x - y) y := by
    ext z
    change rankOne ℝ x x z - rankOne ℝ y y z =
      rankOne ℝ x (x - y) z + rankOne ℝ (x - y) y z
    simp only [rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [he, add_mul, mul_comm ‖y‖ ‖x - y‖]
  exact (traceNormLE_rankOne _ _).add (traceNormLE_rankOne _ _)

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

theorem integral_norm_mul_bound {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hω hω'
  rw [hω, hω', Real.inner_apply, mul_comm]

theorem rankOne_integral_bound {X Y : Ω → H} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    let R := fun ω ↦ traceENorm (rankOne ℝ (X ω) (X ω) - rankOne ℝ (Y ω) (Y ω))
    (∀ ω, R ω ≠ ∞) ∧ Integrable (fun ω ↦ (R ω).toReal) μ ∧
    (∫ ω, (R ω).toReal ∂μ) ≤
      ((eLpNorm X 2 μ).toReal + (eLpNorm Y 2 μ).toReal) * (eLpNorm (X - Y) 2 μ).toReal := by
  intro R
  have ht (ω : Ω) : R ω ≤ ENNReal.ofReal ((‖X ω‖ + ‖Y ω‖) * ‖X ω - Y ω‖) :=
    (traceENorm_le_iff (by positivity)).2 (traceNormLE_rankOne_sub _ _)
  have hf (ω) : R ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht ω)
  have hb (ω) : (R ω).toReal ≤ (‖X ω‖ + ‖Y ω‖) * ‖X ω - Y ω‖ := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht ω)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hm : AEStronglyMeasurable (fun ω ↦ (R ω).toReal) μ := by
    have hdiag : Continuous (fun z : H ↦ rankOne ℝ z z) :=
      (rankOne ℝ (E := H) (F := H)).continuous.clm_apply continuous_id
    have hc : Continuous (fun p : H × H ↦ rankOne ℝ p.1 p.1 - rankOne ℝ p.2 p.2) :=
      (hdiag.comp continuous_fst).sub (hdiag.comp continuous_snd)
    have hr := hc.comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)
    let := borel (H →L[ℝ] H)
    exact (traceENorm_lsc.measurable.comp_aemeasurable hr.aemeasurable).ennreal_toReal.aestronglyMeasurable
  have hz := (hx.sub hy).norm
  have hi := (hx.norm.add hy.norm).integrable_mul hz
  have hiR : Integrable (fun ω ↦ (R ω).toReal) μ :=
    hi.mono' hm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hb ω)
  refine ⟨hf, hiR, (integral_mono hiR hi hb).trans ?_⟩
  rw [add_mul, integral_add' (hx.norm.integrable_mul hz) (hy.norm.integrable_mul hz), add_mul]
  have h₁ := integral_norm_mul_bound hx.norm hz
  have h₂ := integral_norm_mul_bound hy.norm hz
  rw [eLpNorm_norm _ hx.aestronglyMeasurable, eLpNorm_norm _ (hx.sub hy).aestronglyMeasurable] at h₁
  rw [eLpNorm_norm _ hy.aestronglyMeasurable, eLpNorm_norm _ (hx.sub hy).aestronglyMeasurable] at h₂
  exact add_le_add h₁ h₂

theorem rankOne_integral_tendsto {X : ℕ → Ω → H} {Y : Ω → H}
    (hx : ∀ k, MemLp (X k) 2 μ) (hy : MemLp Y 2 μ)
    (hl : Tendsto (fun k ↦ ∫ ω, ‖X k ω - Y ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (traceENorm
      (rankOne ℝ (X k ω) (X k ω) - rankOne ℝ (Y ω) (Y ω))).toReal ∂μ) atTop (𝓝 0) := by
  let d := fun k ↦ (eLpNorm (X k - Y) 2 μ).toReal
  let b := (eLpNorm Y 2 μ).toReal
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := hl.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun k ↦ ?_
    change √(∫ ω, ‖(X k - Y) ω‖ ^ 2 ∂μ) = _
    rw [integral_sq_eq ((hx k).sub hy), Real.sqrt_sq ENNReal.toReal_nonneg]
  have hb (k) : (eLpNorm (X k) 2 μ).toReal ≤ d k + b := by
    have h := abs_norm_sub_norm_le ((hx k).toLp (X k)) (hy.toLp Y)
    rw [← (hx k).toLp_sub hy, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans h)
  have ht := ((hd.add_const b).add_const b).mul hd
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ ↦ integral_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  · exact fun k ↦ (rankOne_integral_bound (hx k) hy).2.2.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (hb k) _) ENNReal.toReal_nonneg)

theorem projected_rankOne_limit [IsFiniteMeasure μ] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → H)
    (n : ℕ) (Θ : Ω → H) {V : Ω → H} (hv : MemLp V 2 μ)
    (hx : ∀ k, X (n + k) =ᵐ[μ] μ[V | ℱ k])
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (n + k) ω) atTop (𝓝 (Θ ω))) (c : H) :
    let R := fun z : H ↦ rankOne ℝ (z - c) (z - c)
    let D := fun k ω ↦ traceENorm (R (X (n + k) ω) - R (Θ ω))
    (∀ k ω, D k ω ≠ ∞) ∧ (∀ k, Integrable (fun ω ↦ (D k ω).toReal) μ) ∧
    Tendsto (fun k ↦ ∫ ω, (D k ω).toReal ∂μ) atTop (𝓝 0) := by
  intro R D
  have he := terminal_condExp ℱ X n Θ hx hl
  have hΘ : MemLp Θ 2 μ := (hv.condExp (by norm_num)).ae_eq he.symm
  have ht := feature_mean_square_limit ℱ X n Θ hv hx hl
  have hu (k) : MemLp (fun ω ↦ X (n + k) ω - c) 2 μ :=
    ((hv.condExp (by norm_num)).ae_eq (hx k).symm).sub (memLp_const c)
  have hw : MemLp (fun ω ↦ Θ ω - c) 2 μ := hΘ.sub (memLp_const c)
  refine ⟨fun k ↦ (rankOne_integral_bound (hu k) hw).1,
    fun k ↦ (rankOne_integral_bound (hu k) hw).2.1, rankOne_integral_tendsto hu hw ?_⟩
  simpa only [sub_sub_sub_cancel_right] using ht

end CovarianceLoss.HilbertCoupling
