import CovarianceLoss.GaussianInterval.RandomLaw
import CovarianceLoss.KernelVariance
import CovarianceLoss.SpectralCollapse.EventLimsup
import Mathlib.Probability.Kernel.WithDensity



















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology Real

section Density

variable {ρ : ℝ}

 
noncomputable def scoreDensity (ρ s t : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ *
    Real.exp (-((ρ ^ 2 * (s ^ 2 + t ^ 2) - 2 * ρ * s * t) / (2 * (1 - ρ ^ 2))))




noncomputable def copulaDensity (ρ u v : ℝ) : ℝ :=
  scoreDensity ρ (normalQuantile u) (normalQuantile v)

theorem one_sub_sq_pos (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have h := abs_lt.1 hρ
  nlinarith

theorem scoreDensity_pos (hρ : |ρ| < 1) (s t : ℝ) : 0 < scoreDensity ρ s t :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (one_sub_sq_pos hρ))) (Real.exp_pos _)

theorem scoreDensity_comm (ρ s t : ℝ) : scoreDensity ρ s t = scoreDensity ρ t s := by
  rw [scoreDensity, scoreDensity]
  congr 3
  ring

theorem continuous_scoreDensity (ρ : ℝ) :
    Continuous fun p : ℝ × ℝ => scoreDensity ρ p.1 p.2 := by
  unfold scoreDensity
  fun_prop

 
theorem copulaDensity_zero (u v : ℝ) : copulaDensity 0 u v = 1 := by
  simp [copulaDensity, scoreDensity]

 
theorem scoreDensity_mul_pdf (hρ : |ρ| < 1) (s t : ℝ) :
    gaussianPDFReal 0 1 t * scoreDensity ρ s t =
      gaussianPDFReal (ρ * s) (1 - ρ ^ 2).toNNReal t := by
  have hD := one_sub_sq_pos hρ
  rw [gaussianPDFReal, gaussianPDFReal, scoreDensity, Real.coe_toNNReal _ hD.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π) (1 - ρ ^ 2), mul_inv, NNReal.coe_one, mul_one, mul_one,
    mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring



theorem copulaDensity_mul_pdfs (hρ : |ρ| < 1) (x y : ℝ) :
    copulaDensity ρ (stdCDF x) (stdCDF y) * stdPDF x * stdPDF y =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  have hD := one_sub_sq_pos hρ
  have h1 : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  rw [copulaDensity, normalQuantile_stdCDF, normalQuantile_stdCDF, scoreDensity, stdPDF_eq,
    stdPDF_eq]
  calc _ = ((√(2 * π) * √(2 * π)) * √(1 - ρ ^ 2))⁻¹ *
        (Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))) *
          Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by
        rw [mul_inv, mul_inv]
        ring
    _ = _ := by
        rw [h1, ← Real.exp_add, ← Real.exp_add]
        congr 2
        field_simp
        ring

theorem withDensity_scoreDensity (hρ : |ρ| < 1) (s : ℝ) :
    (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (scoreDensity ρ s t)) =
      gaussianReal (ρ * s) (1 - ρ ^ 2).toNNReal := by
  have hD := one_sub_sq_pos hρ
  have hv : (1 - ρ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hD).ne'
  have hm : Measurable fun t => ENNReal.ofReal (scoreDensity ρ s t) :=
    (((continuous_scoreDensity ρ).comp (Continuous.prodMk_right s)).measurable).ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hm]
  congr 1
  funext t
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    scoreDensity_mul_pdf hρ]

 
theorem tendsto_scoreDensity_zero (h0 : ρ ≠ 0) (hρ : |ρ| < 1) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) (s : ℝ) :
    Tendsto (scoreDensity ρ s) l (𝓝 0) := by
  have hD := one_sub_sq_pos hρ
  have h1 : Tendsto (fun t : ℝ => (ρ ^ 2 / 2 * |t| ^ 2 + -(2 * s ^ 2)) / (2 * (1 - ρ ^ 2))) l
      atTop :=
    (tendsto_atTop_add_const_right _ _ (((tendsto_pow_atTop two_ne_zero).comp hl).const_mul_atTop
      (by positivity : 0 < ρ ^ 2 / 2))).atTop_div_const (by positivity)
  have h2 : Tendsto (fun t : ℝ => (ρ ^ 2 * (s ^ 2 + t ^ 2) - 2 * ρ * s * t) / (2 * (1 - ρ ^ 2))) l
      atTop := by
    refine tendsto_atTop_mono (fun t => ?_) h1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (ρ * t - 2 * s), sq_nonneg (ρ * s)]
  have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (√(1 - ρ ^ 2))⁻¹
  rwa [mul_zero] at h3

theorem tendsto_normalQuantile_zero : Tendsto normalQuantile (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [Ioo_mem_nhdsGT (stdCDF_pos b)] with v hv
  exact (normalQuantile_le_iff hv.1 (hv.2.trans (stdCDF_lt_one b))).2 hv.2.le

theorem tendsto_normalQuantile_one : Tendsto normalQuantile (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ioo_mem_nhdsLT (stdCDF_lt_one b)] with v hv
  by_contra hc
  exact absurd ((normalQuantile_le_iff ((stdCDF_pos b).trans hv.1) hv.2).1 (not_le.1 hc).le)
    (not_le.2 hv.1)



theorem tendsto_copulaDensity (h0 : ρ ≠ 0) (hρ : |ρ| < 1) (u : ℝ) :
    Tendsto (copulaDensity ρ u) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (copulaDensity ρ u) (𝓝[<] 1) (𝓝 0) :=
  ⟨(tendsto_scoreDensity_zero h0 hρ tendsto_abs_atBot_atTop _).comp tendsto_normalQuantile_zero,
    (tendsto_scoreDensity_zero h0 hρ tendsto_abs_atTop_atTop _).comp tendsto_normalQuantile_one⟩

end Density

section Ranks

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

 
theorem cdf_lawQuantile (hQ : Continuous (cdf Q)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf Q (lawQuantile Q p) = p := by
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto ((hQ.tendsto (lawQuantile Q p)).mono_left
      (nhdsWithin_le_nhds (s := Iio (lawQuantile Q p)))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_contra hc
    rw [not_le] at hc
    refine absurd ((lawQuantile_le_iff Q hp.1 hp.2).2 ?_) (not_le.2 hx)
    rw [← cdf_eq_real]
    exact hc.le
  · rw [cdf_eq_real]
    exact (lawQuantile_le_iff Q hp.1 hp.2).1 le_rfl

theorem measurable_cdf (Q : Measure ℝ) : Measurable (cdf Q) := (monotone_cdf Q).measurable

 
theorem map_cdf (hQ : Continuous (cdf Q)) :
    Q.map (cdf Q) = volume.restrict (Ioo (0 : ℝ) 1) := by
  conv_lhs => rw [← map_lawQuantile Q]
  rw [Measure.map_map (by rw [map_lawQuantile]; exact measurable_cdf Q)
    (measurable_lawQuantile_right Q), map_lawQuantile]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  exact cdf_lawQuantile hQ hp

 
theorem ae_cdf_mem_Ioo (hQ : Continuous (cdf Q)) : ∀ᵐ y ∂Q, cdf Q y ∈ Ioo (0 : ℝ) 1 := by
  refine ae_of_ae_map (measurable_cdf Q).aemeasurable (p := fun u => u ∈ Ioo (0 : ℝ) 1) ?_
  rw [map_cdf hQ]
  exact ae_restrict_mem measurableSet_Ioo

 
noncomputable def normalScore (Q : Measure ℝ) (y : ℝ) : ℝ := normalQuantile (cdf Q y)

theorem measurable_normalScore (Q : Measure ℝ) : Measurable (normalScore Q) :=
  measurable_normalQuantile.comp (measurable_cdf Q)

theorem map_normalScore (hQ : Continuous (cdf Q)) : Q.map (normalScore Q) = gaussianReal 0 1 := by
  rw [← map_normalQuantile, ← map_cdf hQ, Measure.map_map measurable_normalQuantile
    (measurable_cdf Q)]
  rfl

end Ranks

section Kernel

variable {ρ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]

theorem measurable_copulaDensity (ρ : ℝ) (Q : Measure ℝ) :
    Measurable (Function.uncurry fun x y =>
      ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y))) :=
  ((continuous_scoreDensity ρ).measurable.comp
    (((measurable_normalScore Q).comp measurable_fst).prodMk
      ((measurable_normalScore Q).comp measurable_snd))).ennreal_ofReal

open scoped Classical in


noncomputable def copulaKernel (ρ : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] : Kernel ℝ ℝ :=
  Kernel.piecewise (s := cdf Q ⁻¹' Ioo 0 1) (measurable_cdf Q measurableSet_Ioo)
    ((Kernel.const ℝ Q).withDensity fun x y =>
      ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y))) (Kernel.const ℝ Q)

open scoped Classical in
theorem copulaKernel_interior (ρ : ℝ) {x : ℝ} (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) :
    copulaKernel ρ Q x =
      Q.withDensity fun y => ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y)) := by
  rw [copulaKernel, Kernel.piecewise_apply, ite_eq_left (by exact hx),
    Kernel.withDensity_apply _ (measurable_copulaDensity ρ Q), Kernel.const_apply]

open scoped Classical in
theorem copulaKernel_boundary (ρ : ℝ) {x : ℝ} (hx : cdf Q x ∉ Ioo (0 : ℝ) 1) :
    copulaKernel ρ Q x = Q := by
  rw [copulaKernel, Kernel.piecewise_apply, ite_eq_right (by exact hx), Kernel.const_apply]

 
theorem copulaKernel_zero (x : ℝ) : copulaKernel 0 Q x = Q := by
  by_cases hx : cdf Q x ∈ Ioo (0 : ℝ) 1
  · rw [copulaKernel_interior 0 hx]
    simp only [copulaDensity_zero, ENNReal.ofReal_one]
    exact withDensity_one
  · exact copulaKernel_boundary 0 hx

 
theorem map_copulaKernel (hQ : Continuous (cdf Q)) (hρ : |ρ| < 1) {x : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) :
    (copulaKernel ρ Q x).map (normalScore Q) =
      gaussianReal (ρ * normalScore Q x) (1 - ρ ^ 2).toNNReal := by
  have hT := measurable_normalScore Q
  have hm : Measurable fun t => ENNReal.ofReal (scoreDensity ρ (normalScore Q x) t) :=
    (((continuous_scoreDensity ρ).comp (Continuous.prodMk_right _)).measurable).ennreal_ofReal
  rw [← withDensity_scoreDensity hρ, ← map_normalScore hQ, copulaKernel_interior ρ hx]
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    setLIntegral_map hA hm hT]
  rfl

theorem isMarkovKernel_copulaKernel (hQ : Continuous (cdf Q)) (hρ : |ρ| < 1) :
    IsMarkovKernel (copulaKernel ρ Q) := by
  refine ⟨fun x => ?_⟩
  by_cases hx : cdf Q x ∈ Ioo (0 : ℝ) 1
  · refine ⟨?_⟩
    have h1 : copulaKernel ρ Q x univ = ((copulaKernel ρ Q x).map (normalScore Q)) univ := by
      rw [Measure.map_apply (measurable_normalScore Q) MeasurableSet.univ, preimage_univ]
    rw [h1, map_copulaKernel hQ hρ hx]
    exact measure_univ
  · rw [copulaKernel_boundary ρ hx]
    infer_instance

theorem gaussianReal_Iic (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    gaussianReal m v (Iic t) = ENNReal.ofReal (stdCDF ((t - m) / √v)) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hr : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have h : gaussianReal m v = (gaussianReal 0 1).map fun z => √v * z + m := by
    have h1 : (fun z : ℝ => √v * z + m) = (fun z => z + m) ∘ fun z => √v * z := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · ring
    · refine NNReal.coe_injective ?_
      simp [Real.sq_sqrt hv'.le]
  rw [h, Measure.map_apply (by fun_prop) measurableSet_Iic, stdCDF, cdf_eq_real, ofReal_measureReal]
  congr 1
  ext z
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hr, le_sub_iff_add_le, mul_comm]




theorem copulaKernel_Iic (hQ : Continuous (cdf Q)) (hρ : |ρ| < 1) {x y : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) (hy : cdf Q y ∈ Ioo (0 : ℝ) 1) :
    copulaKernel ρ Q x (Iic y) = ENNReal.ofReal
      (stdCDF ((normalScore Q y - ρ * normalScore Q x) / √(1 - ρ ^ 2))) := by
  have hD := one_sub_sq_pos hρ
  have hv : (1 - ρ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hD).ne'
  have h1 : Iic y =ᵐ[Q] cdf Q ⁻¹' Iic (cdf Q y) := by
    refine ae_eq_of_subset_of_measure_ge (fun z hz => monotone_cdf Q hz) ?_
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)
    rw [← Measure.map_apply (measurable_cdf Q) measurableSet_Iic, map_cdf hQ,
      Measure.restrict_apply measurableSet_Iic, ← ofReal_measureReal (μ := Q), ← cdf_eq_real]
    refine (measure_mono (show Iic (cdf Q y) ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 (cdf Q y) from
      fun v hv => ⟨hv.2.1, hv.1⟩)).trans (le_of_eq ?_)
    rw [Real.volume_Ioc, sub_zero]
  have h2 : cdf Q ⁻¹' Iic (cdf Q y) =ᵐ[Q] normalScore Q ⁻¹' Iic (normalScore Q y) := by
    filter_upwards [ae_cdf_mem_Ioo hQ] with z hz
    change cdf Q z ≤ cdf Q y ↔ normalScore Q z ≤ normalScore Q y
    rw [normalScore, normalQuantile_le_iff hz.1 hz.2, normalScore, stdCDF_normalQuantile hy.1 hy.2]
  have hac : copulaKernel ρ Q x ≪ Q := by
    rw [copulaKernel_interior ρ hx]
    exact withDensity_absolutelyContinuous _ _
  rw [measure_congr (Eventually.filter_mono hac.ae_le (h1.trans h2)),
    ← Measure.map_apply (measurable_normalScore Q) measurableSet_Iic, map_copulaKernel hQ hρ hx,
    gaussianReal_Iic _ hv, Real.coe_toNNReal _ hD.le]

 
theorem measure_singleton_eq_zero (hQ : Continuous (cdf Q)) (z : ℝ) : Q {z} = 0 := by
  have h1 := (cdf Q).measure_singleton z
  rw [measure_cdf, (monotone_cdf Q).continuousWithinAt_Iio_iff_leftLim_eq.1
    hQ.continuousAt.continuousWithinAt, sub_self, ENNReal.ofReal_zero] at h1
  exact h1



theorem continuous_cdf_copula_update (hQ : Continuous (cdf Q)) (ρ x : ℝ) (c d : ℝ≥0∞)
    [IsProbabilityMeasure (c • Q + d • copulaKernel ρ Q x)] :
    Continuous (cdf (c • Q + d • copulaKernel ρ Q x)) := by
  have hac : copulaKernel ρ Q x ≪ Q := by
    by_cases hx : cdf Q x ∈ Ioo (0 : ℝ) 1
    · rw [copulaKernel_interior ρ hx]
      exact withDensity_absolutelyContinuous _ _
    · rw [copulaKernel_boundary ρ hx]
  have : NullSingletonClass (c • Q + d • copulaKernel ρ Q x) := by
    refine ⟨fun z => ?_⟩
    have h1 := measure_singleton_eq_zero hQ z
    rw [add_apply, smul_apply, smul_apply, h1, hac h1, smul_zero, smul_zero, add_zero]
  exact continuous_cdf_of_nullSingletonClass _

 
theorem copulaKernel_invariant (hQ : Continuous (cdf Q)) (hρ : |ρ| < 1) :
    copulaKernel ρ Q ∘ₘ Q = Q := by
  have hm := measurable_copulaDensity ρ Q
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA (copulaKernel ρ Q).aemeasurable]
  have h1 : ∫⁻ x, copulaKernel ρ Q x A ∂Q =
      ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y)) ∂Q ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cdf_mem_Ioo hQ] with x hx
    rw [copulaKernel_interior ρ hx, withDensity_apply _ hA]
  rw [h1, lintegral_lintegral_swap hm.aemeasurable]
  have h2 (y : ℝ) (hy : cdf Q y ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x, ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y)) ∂Q = 1 := by
    have h3 := (isMarkovKernel_copulaKernel hQ hρ).isProbabilityMeasure y
    have h4 := h3.measure_univ
    rw [copulaKernel_interior ρ hy, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h4
    rw [← h4]
    refine lintegral_congr fun x => ?_
    rw [copulaDensity, copulaDensity, scoreDensity_comm]
  have h5 : ∫⁻ y in A, ∫⁻ x, ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y)) ∂Q ∂Q =
      ∫⁻ _ in A, 1 ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_cdf_mem_Ioo hQ)] with y hy
    exact h2 y hy
  rw [h5, lintegral_one, Measure.restrict_apply_univ]

 
theorem copulaKernel_equivalent (hρ : |ρ| < 1) (x : ℝ) :
    Q ≪ copulaKernel ρ Q x ∧ copulaKernel ρ Q x ≪ Q := by
  by_cases hx : cdf Q x ∈ Ioo (0 : ℝ) 1
  · rw [copulaKernel_interior ρ hx]
    refine ⟨withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun y => ?_),
      withDensity_absolutelyContinuous _ _⟩
    · exact ((measurable_copulaDensity ρ Q).of_uncurry_left (x := x)).aemeasurable
    · exact (ENNReal.ofReal_pos.2 (scoreDensity_pos hρ _ _)).ne'
  · rw [copulaKernel_boundary ρ hx]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

end Kernel

section Loss

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H}



theorem kernelLoss_pos_of_dominates (hK : K ∘ₘ q = q) (hq : ∀ᵐ x ∂q, q ≪ K x)
    (hΦ : MemLp Φ 2 q) (hV : 0 < featureVariance q Φ) : 0 < kernelLoss q K Φ := by
  obtain ⟨-, hint, -, h0, -⟩ := invariant_variance hK hΦ
  refine lt_of_le_of_ne h0 fun hzero => hV.ne' ?_
  have hi : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have hrow : ∀ᵐ x ∂q, MemLp Φ 2 (K x) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hi.integrable one_le_two),
      Measure.ae_integrable_of_integrable_comp hi.norm.integrable_sq] with x hx h2
    exact (memLp_two_iff_integrable_sq_norm hx.1).2 h2
  have hnn : 0 ≤ᵐ[q] fun x => featureVariance (K x) Φ := by
    filter_upwards [hrow] with x hx
    rw [Pi.zero_apply, featureVariance_eq hx]
    exact integral_nonneg fun _ => sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero.symm
  obtain ⟨x, h1, h2, h3⟩ := (hz.and (hrow.and hq)).exists
  change featureVariance (K x) Φ = 0 at h1
  rw [featureVariance_eq h2] at h1
  have h5 := (integral_eq_zero_iff_of_nonneg (f := fun y => ‖Φ y - ∫ z, Φ z ∂(K x)‖ ^ 2)
    (fun _ => sq_nonneg _) (h2.sub (memLp_const _)).norm.integrable_sq).1 h1
  have h4 : Φ =ᵐ[q] fun _ => ∫ y, Φ y ∂(K x) := by
    refine h3.ae_eq ?_
    filter_upwards [h5] with y hy
    rwa [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hy
  rw [featureVariance, integral_congr_ae h4,
    integral_congr_ae (h4.mono fun y hy => by simp only [hy] :
      (fun y => ‖Φ y‖ ^ 2) =ᵐ[q] fun _ => ‖∫ y, Φ y ∂(K x)‖ ^ 2), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, sub_self]



theorem copula_loss_pos {ρ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : Continuous (cdf Q))
    (hρ : |ρ| < 1) {Φ : ℝ → H} (hΦ : MemLp Φ 2 Q) (hV : 0 < featureVariance Q Φ) :
    0 < kernelLoss Q (copulaKernel ρ Q) Φ := by
  have := isMarkovKernel_copulaKernel hQ hρ
  exact kernelLoss_pos_of_dominates (copulaKernel_invariant hQ hρ)
    (ae_of_all _ fun x => (copulaKernel_equivalent hρ x).1) hΦ hV

end Loss

section Minorization

variable {ρ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]

 
theorem exists_copulaKernel_lt (hQ : Continuous (cdf Q)) (h0 : ρ ≠ 0) (hρ : |ρ| < 1) {x : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, MeasurableSet A ∧ 0 < Q A ∧ copulaKernel ρ Q x A < ENNReal.ofReal ε * Q A := by
  have h1 := (tendsto_copulaDensity h0 hρ (cdf Q x)).1.eventually_lt_const (half_pos hε)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ0 : 0 < δ := hδ
  set A := cdf Q ⁻¹' Iio δ with hA
  have hAm : MeasurableSet A := measurable_cdf Q measurableSet_Iio
  have hQA : 0 < Q A := by
    have h2 : Q A = volume.restrict (Ioo (0 : ℝ) 1) (Iio δ) := by
      rw [← map_cdf hQ, Measure.map_apply (measurable_cdf Q) measurableSet_Iio]
    rw [h2, Measure.restrict_apply measurableSet_Iio]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioo 0 (min δ 1) ⊆ Iio δ ∩ Ioo (0 : ℝ) 1 from
      fun v hv => ⟨hv.2.trans_le (min_le_left _ _), hv.1, hv.2.trans_le (min_le_right _ _)⟩))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by rw [sub_zero]; exact lt_min hδ0 one_pos)
  refine ⟨A, hAm, hQA, ?_⟩
  rw [copulaKernel_interior ρ hx, withDensity_apply _ hAm]
  calc ∫⁻ y in A, ENNReal.ofReal (copulaDensity ρ (cdf Q x) (cdf Q y)) ∂Q
      ≤ ∫⁻ _ in A, ENNReal.ofReal (ε / 2) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae (ae_cdf_mem_Ioo hQ)] with y h2 h3
        exact ENNReal.ofReal_le_ofReal (hsub ⟨h3.1, h2⟩).le
    _ = ENNReal.ofReal (ε / 2) * Q A := by rw [setLIntegral_const]
    _ < ENNReal.ofReal ε * Q A := by
        refine (ENNReal.mul_lt_mul_iff_left hQA.ne' (measure_ne_top Q A)).2 ?_
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)

 
theorem copulaKernel_not_minorized (hQ : Continuous (cdf Q)) (h0 : ρ ≠ 0) (hρ : |ρ| < 1) {x : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ¬ENNReal.ofReal ε • Q ≤ copulaKernel ρ Q x := by
  intro h
  obtain ⟨A, -, -, h1⟩ := exists_copulaKernel_lt hQ h0 hρ hx hε
  have h2 := h A
  rw [smul_apply, smul_eq_mul] at h2
  exact absurd h1 (not_lt.2 h2)



theorem copulaKernel_gain_violates (hQ : Continuous (cdf Q)) (h0 : ρ ≠ 0) (hρ : |ρ| < 1) {x : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) {g : ℝ} (hg : 1 < g) :
    ¬ENNReal.ofReal (1 - g⁻¹) • Q ≤ copulaKernel ρ Q x :=
  copulaKernel_not_minorized hQ h0 hρ hx (sub_pos.2 (inv_lt_one_of_one_lt₀ hg))



theorem copula_gain_leaves_class (hQ : Continuous (cdf Q)) (h0 : ρ ≠ 0) (hρ : |ρ| < 1) {x : ℝ}
    (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) {g N : ℝ} (hg : 1 < g) (hN : g ≤ N) :
    ¬∃ κ : Measure ℝ, ENNReal.ofReal (1 - N⁻¹) • Q + ENNReal.ofReal N⁻¹ • κ =
      ENNReal.ofReal (1 - g / N) • Q + ENNReal.ofReal (g / N) • copulaKernel ρ Q x := by
  rintro ⟨κ, hκ⟩
  have hg0 : 0 < g := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨A, -, hA0, hA⟩ := exists_copulaKernel_lt hQ h0 hρ hx
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hg))
  have h1 := congrArg (fun μ : Measure ℝ => μ A) hκ
  simp only [add_apply, smul_apply, smul_eq_mul] at h1
  have hgN : 0 < g / N := div_pos hg0 hN0
  have h2 : ENNReal.ofReal (g / N) * copulaKernel ρ Q x A <
      ENNReal.ofReal (g / N) * (ENNReal.ofReal (1 - g⁻¹) * Q A) :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hgN).ne' ENNReal.ofReal_ne_top).2 hA
  have h3 : ENNReal.ofReal (1 - g / N) * Q A +
      ENNReal.ofReal (g / N) * (ENNReal.ofReal (1 - g⁻¹) * Q A) =
        ENNReal.ofReal (1 - N⁻¹) * Q A := by
    have h4 : 0 ≤ 1 - g / N := sub_nonneg.2 ((div_le_one hN0).2 hN)
    have h5 : 0 ≤ 1 - g⁻¹ := (sub_pos.2 (inv_lt_one_of_one_lt₀ hg)).le
    rw [← mul_assoc, ← ENNReal.ofReal_mul hgN.le, ← add_mul,
      ← ENNReal.ofReal_add h4 (mul_nonneg hgN.le h5)]
    congr 2
    field_simp
    ring
  have h6 : ENNReal.ofReal (1 - g / N) * Q A + ENNReal.ofReal (g / N) * copulaKernel ρ Q x A <
      ENNReal.ofReal (1 - N⁻¹) * Q A := by
    rw [← h3]
    exact ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)) h2
  rw [← h1] at h6
  exact absurd h6 (not_lt.2 le_self_add)



theorem fong_weight_gain {i : ℕ} (hi : 2 ≤ i) :
    1 < 2 - (i : ℝ)⁻¹ ∧ 2 - (i : ℝ)⁻¹ ≤ (i : ℝ) + 1 := by
  have h1 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h3 : 0 < (i : ℝ)⁻¹ := inv_pos.2 (by linarith)
  constructor <;> linarith



theorem copula_fong_weight_leaves_class (hQ : Continuous (cdf Q)) (h0 : ρ ≠ 0) (hρ : |ρ| < 1)
    {x : ℝ} (hx : cdf Q x ∈ Ioo (0 : ℝ) 1) {i : ℕ} (hi : 2 ≤ i) :
    ¬∃ κ : Measure ℝ, ENNReal.ofReal (1 - ((i : ℝ) + 1)⁻¹) • Q + ENNReal.ofReal ((i : ℝ) + 1)⁻¹ • κ =
      ENNReal.ofReal (1 - (2 - (i : ℝ)⁻¹) / ((i : ℝ) + 1)) • Q +
        ENNReal.ofReal ((2 - (i : ℝ)⁻¹) / ((i : ℝ) + 1)) • copulaKernel ρ Q x :=
  copula_gain_leaves_class hQ h0 hρ hx (fong_weight_gain hi).1 (fong_weight_gain hi).2

end Minorization

end CovarianceLoss.SpectralCollapse
