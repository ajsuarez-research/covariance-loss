import CovarianceLoss.QuantilePosterior.SecondMoment

















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology unitInterval

section Uniform

 
noncomputable def unifLaw : Measure ℝ := volume.restrict (Ioo 0 1)

instance isProbabilityMeasure_unifLaw : IsProbabilityMeasure unifLaw :=
  ⟨by rw [unifLaw, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

instance nullSingletonClass_unifLaw : NullSingletonClass unifLaw := by
  unfold unifLaw
  infer_instance

theorem ae_unifLaw_mem : ∀ᵐ v ∂unifLaw, v ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem ae_unifLaw_ne (x : ℝ) : ∀ᵐ v ∂unifLaw, v ≠ x :=
  unifLaw.ae_ne x

theorem unifLaw_Iic {x : ℝ} (h1 : x ≤ 1) : unifLaw (Iic x) = ENNReal.ofReal x := by
  have h : Iic x ∩ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 x := by
    have h2 : Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 x \ {1} := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
      exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2.ne⟩,
        fun h => ⟨h.1.2, h.1.1, lt_of_le_of_ne (h.1.2.trans h1) h.2⟩⟩
    rw [h2]
    exact sdiff_null_ae_eq_self (measure_singleton 1)
  rw [unifLaw, Measure.restrict_apply measurableSet_Iic, measure_congr h, Real.volume_Ioc, sub_zero]

theorem unifLaw_real_Iio {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : unifLaw.real (Iio x) = x := by
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, unifLaw_Iic h1, ENNReal.toReal_ofReal h0]

theorem integral_unifLaw_sq : ∫ v, (v - 1 / 2) ^ 2 ∂unifLaw = 1 / 12 := by
  rw [unifLaw, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  norm_num

 
structure IsUniformSeq {Ω : Type*} [MeasurableSpace Ω] (V : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (V i)
  indep : iIndepFun V P
  law : ∀ i, P.map (V i) = unifLaw

end Uniform



structure IndicatorFamily (κ : ℕ → ℝ → Path) : Prop where
  measurable : ∀ i, Measurable (κ i)
  monotone : ∀ i v, Monotone (κ i v)
  map_zero : ∀ i v, κ i v 0 = 0
  map_one : ∀ i v, κ i v 1 = 1
  integral_eq : ∀ i (u : I), ∫ v, κ i v u ∂unifLaw = u
  tendsto : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ u : I, v ≠ u →
    Tendsto (fun i => κ i v u) atTop (𝓝 (if v < u then 1 else 0))

namespace IndicatorFamily

variable {κ : ℕ → ℝ → Path}

theorem shift (hκ : IndicatorFamily κ) (n : ℕ) : IndicatorFamily fun i => κ (i + n) where
  measurable _ := hκ.measurable _
  monotone _ := hκ.monotone _
  map_zero _ := hκ.map_zero _
  map_one _ := hκ.map_one _
  integral_eq _ := hκ.integral_eq _
  tendsto v hv u hu := (tendsto_add_atTop_iff_nat n).2 (hκ.tendsto v hv u hu)

theorem mem_Icc (hκ : IndicatorFamily κ) (i : ℕ) (v : ℝ) (u : I) : κ i v u ∈ Icc (0 : ℝ) 1 :=
  ⟨(hκ.map_zero i v).symm.trans_le (hκ.monotone i v unitInterval.nonneg'),
    (hκ.monotone i v unitInterval.le_one').trans_eq (hκ.map_one i v)⟩

theorem measurable_apply (hκ : IndicatorFamily κ) (i : ℕ) (u : I) : Measurable fun v => κ i v u :=
  (ContinuousMap.measurable_iff_eval.1 (hκ.measurable i)) u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → ℝ}

theorem rankPaths (hκ : IndicatorFamily κ) (hV : IsUniformSeq V P) :
    RankPaths (fun i ω => κ i (V i ω)) P where
  measurable i := (hκ.measurable i).comp (hV.measurable i)
  indep := hV.indep.comp κ hκ.measurable
  monotone i ω := hκ.monotone i (V i ω)
  map_zero i ω := hκ.map_zero i (V i ω)
  map_one i ω := hκ.map_one i (V i ω)
  integral_eq i u := by
    have h1 := integral_map (hV.measurable i).aemeasurable (μ := P)
      (hκ.measurable_apply i u).aestronglyMeasurable
    rw [← h1, hV.law, hκ.integral_eq]

 
theorem tendsto_rankCov (hκ : IndicatorFamily κ) (hV : IsUniformSeq V P) (u v : I) :
    Tendsto (fun i => rankCov (fun ω => κ i (V i ω)) P u v) atTop
      (𝓝 (min (u : ℝ) v - u * v)) := by
  have h1 (i : ℕ) : rankCov (fun ω => κ i (V i ω)) P u v =
      ∫ x, κ i x u * κ i x v ∂unifLaw - u * v := by
    have h2 := integral_map (hV.measurable i).aemeasurable (μ := P)
      ((hκ.measurable_apply i u).mul (hκ.measurable_apply i v)).aestronglyMeasurable
    rw [hV.law] at h2
    rw [rankCov]
    exact congrArg (· - (u : ℝ) * v) h2.symm
  simp only [h1]
  refine Tendsto.sub_const ?_ _
  have h3 : ∫ x, (if x < u then (1 : ℝ) else 0) * (if x < v then 1 else 0) ∂unifLaw =
      min (u : ℝ) v := by
    have h4 : (fun x : ℝ => (if x < u then (1 : ℝ) else 0) * (if x < v then 1 else 0)) =
        (Iio (min (u : ℝ) v)).indicator 1 := by
      funext x
      by_cases hu : x < u <;> by_cases hv : x < v <;> simp [indicator, hu, hv]
    rw [h4, integral_indicator_one measurableSet_Iio,
      unifLaw_real_Iio (le_min u.2.1 v.2.1) (min_le_of_left_le u.2.2)]
  rw [← h3]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun i => ((hκ.measurable_apply i u).mul (hκ.measurable_apply i v)).aestronglyMeasurable)
    (integrable_const _) (fun i => ae_of_all _ fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hκ.mem_Icc i x u).1 (hκ.mem_Icc i x v).1)]
    exact (mul_le_of_le_one_left (hκ.mem_Icc i x v).1 (hκ.mem_Icc i x u).2).trans
      (hκ.mem_Icc i x v).2
  · filter_upwards [ae_unifLaw_mem, ae_unifLaw_ne u, ae_unifLaw_ne v] with x hx hu hv
    exact (hκ.tendsto x hx u hu).mul (hκ.tendsto x hx v hv)

theorem abs_pathMean_le_one {x : Path} (h : ‖x‖ ≤ 1) : |pathMean x| ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := (volume : Measure I)) (f := x) (C := 1)
    (ae_of_all _ fun u => (x.norm_coe_le_norm u).trans h)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs, ← pathMean_apply] at h1

theorem norm_step_le (hκ : IndicatorFamily κ) (i : ℕ) (v : ℝ) : ‖identityPath - κ i v‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_
  change |(u : ℝ) - κ i v u| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(hκ.mem_Icc i v u).1, (hκ.mem_Icc i v u).2, u.2.1, u.2.2]

 
theorem tendsto_pathMean (hκ : IndicatorFamily κ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i => pathMean (identityPath - κ i v)) atTop (𝓝 (v - 1 / 2)) := by
  have hid : ∫ u : I, (u : ℝ) = 1 / 2 := by
    have h1 := integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
      measurableSet_Icc fun x => x
    refine h1.trans ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have h2 : ∫ u : I, ((u : ℝ) - if v < u then 1 else 0) = v - 1 / 2 := by
    have h3 : (fun u : I => if v < u then (1 : ℝ) else 0) =
        (Ioi (⟨v, hv.1.le, hv.2.le⟩ : I)).indicator 1 := by
      funext u
      by_cases hu : v < u
      · rw [ite_eq_left hu, indicator_of_mem (show u ∈ Ioi (⟨v, hv.1.le, hv.2.le⟩ : I) from hu)]
        rfl
      · rw [ite_eq_right hu,
          indicator_of_notMem (show u ∉ Ioi (⟨v, hv.1.le, hv.2.le⟩ : I) from hu)]
    have h4 : ∫ u : I, (if v < u then (1 : ℝ) else 0) = 1 - v := by
      rw [h3, integral_indicator_one measurableSet_Ioi, measureReal_def, unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.2 hv.2.le)]
    have h5 : Integrable (fun u : I => if v < u then (1 : ℝ) else 0) := by
      rw [h3]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have h6 : Integrable fun u : I => (u : ℝ) := integrable_path identityPath
    rw [integral_sub h6 h5, h4, hid]
    ring
  rw [← h2]
  simp only [pathMean_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun i => (identityPath - κ i v).continuous.aestronglyMeasurable) (integrable_const _)
    (fun i => ae_of_all _ fun u => ((identityPath - κ i v).norm_coe_le_norm u).trans
      (hκ.norm_step_le i v)) ?_
  filter_upwards [(volume : Measure I).ae_ne ⟨v, hv.1.le, hv.2.le⟩] with u hu
  exact (hκ.tendsto v hv u fun h => hu (Subtype.ext h.symm)).const_sub (u : ℝ)

 
theorem tendsto_integral_pathMean_sq (hκ : IndicatorFamily κ) (hV : IsUniformSeq V P) :
    Tendsto (fun i => ∫ ω, pathMean (identityPath - κ i (V i ω)) ^ 2 ∂P) atTop
      (𝓝 (1 / 12)) := by
  have hm (i : ℕ) : Measurable fun v => pathMean (identityPath - κ i v) ^ 2 :=
    (pathMean.continuous.measurable.comp (measurable_const.sub (hκ.measurable i))).pow_const 2
  have h1 (i : ℕ) : ∫ ω, pathMean (identityPath - κ i (V i ω)) ^ 2 ∂P =
      ∫ v, pathMean (identityPath - κ i v) ^ 2 ∂unifLaw := by
    rw [← hV.law i, integral_map (hV.measurable i).aemeasurable (hm i).aestronglyMeasurable]
  simp only [h1]
  rw [← integral_unifLaw_sq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun i => (hm i).aestronglyMeasurable) (integrable_const _)
      (fun i => ae_of_all _ fun v => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_pathMean_le_one (hκ.norm_step_le i v))
  · filter_upwards [ae_unifLaw_mem] with v hv
    exact (hκ.tendsto_pathMean hv).pow 2

end IndicatorFamily

end CovarianceLoss.QuantilePosterior
