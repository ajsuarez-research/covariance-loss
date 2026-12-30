import CovarianceLoss.GaussianInterval.SamplingCoverage
import CovarianceLoss.GaussianInterval.StoppedLaw
import CovarianceLoss.GaussianInterval.TriggerLaw











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

section Symmetric

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

 
theorem strictMono_real_Iic (h : ∀ x y : ℝ, x < y → 0 < ν (Ioo x y)) :
    StrictMono fun x => ν.real (Iic x) := by
  intro x y hxy
  have h1 : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.2 fun z hz hz2 => hz2.1.not_ge hz
  have h2 : 0 < ν.real (Ioc x y) := ENNReal.toReal_pos
    ((h x y hxy).trans_le (measure_mono Ioo_subset_Ioc_self)).ne' (measure_ne_top _ _)
  have h3 : ν.real (Iic y) = ν.real (Iic x) + ν.real (Ioc x y) := by
    rw [← Iic_union_Ioc_eq_Iic hxy.le, measureReal_union h1 measurableSet_Ioc]
  simp only [h3]
  linarith

variable [NullSingletonClass ν]

 
theorem real_Iic_lawQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ν.real (Iic (lawQuantile ν p)) = p := by
  refine le_antisymm ?_ ((lawQuantile_le_iff ν hp.1 hp.2).1 le_rfl)
  obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto (lawQuantile ν p)
  have h1 : Tendsto (fun n => ν (Iic (u n))) atTop (𝓝 (ν (Iio (lawQuantile ν p)))) := by
    have h2 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => Iic (u n))
      fun _ _ h => Iic_subset_Iic.2 (hu.monotone h)
    rwa [iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt hlim] at h2
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1
  rw [measure_congr Iio_ae_eq_Iic] at h3
  exact le_of_tendsto h3 (Eventually.of_forall fun n =>
    (not_le.1 fun h => (hlt n).not_ge ((lawQuantile_le_iff ν hp.1 hp.2).2 h)).le)

variable (hs : ν.map (fun x => -x) = ν)

include hs

 
theorem real_Iic_neg (x : ℝ) : ν.real (Iic (-x)) = 1 - ν.real (Iic x) := by
  have h1 : ν.real (Iic (-x)) = ν.real (Ici x) := by
    conv_lhs => rw [← hs]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext y
    simp
  rw [h1, ← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]

theorem real_Icc_neg {c : ℝ} (hc : 0 ≤ c) : ν.real (Icc (-c) c) = 2 * ν.real (Iic c) - 1 := by
  have h2 : -c ≤ c := by linarith
  have h3 : Disjoint (Iic (-c)) (Ioc (-c) c) :=
    disjoint_left.2 fun z hz hz2 => hz2.1.not_ge hz
  have h1 : ν.real (Icc (-c) c) = ν.real (Iic c) - ν.real (Iic (-c)) := by
    rw [← measureReal_congr Ioc_ae_eq_Icc, eq_sub_iff_add_eq', ← measureReal_union h3
      measurableSet_Ioc, Iic_union_Ioc_eq_Iic h2]
  rw [h1, real_Iic_neg hs]
  ring

variable (hpos : ∀ x y : ℝ, x < y → 0 < ν (Ioo x y)) {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)

include hpos hα

 
theorem lawQuantile_outer_of_symmetric (hc : ν.real (Iic c) = 1 - α / 2) :
    (lawQuantile ν (α / 2) = -c ∧ ContinuousAt (lawQuantile ν) (α / 2)) ∧
      lawQuantile ν (1 - α / 2) = c ∧ ContinuousAt (lawQuantile ν) (1 - α / 2) := by
  have hα1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hα2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hm := strictMono_real_Iic hpos
  have h1 : ν.real (Iic (-c)) = α / 2 := by
    rw [real_Iic_neg hs, hc]
    ring
  exact ⟨lawQuantile_eq_and_continuousAt ν hα1 (fun x hx => (hm hx).trans_eq h1)
      fun x hx => h1.symm.trans_lt (hm hx),
    lawQuantile_eq_and_continuousAt ν hα2 (fun x hx => (hm hx).trans_eq hc)
      fun x hx => hc.symm.trans_lt (hm hx)⟩

 
theorem pos_of_real_Iic_eq (hc : ν.real (Iic c) = 1 - α / 2) : 0 < c := by
  have h1 := real_Iic_neg hs 0
  rw [neg_zero] at h1
  refine (strictMono_real_Iic hpos).lt_iff_lt.1 ?_
  simp only [hc]
  linarith [hα.2]

 
theorem existsUnique_real_Iic_eq : ∃! c : ℝ, 0 < c ∧ ν.real (Iic c) = 1 - α / 2 := by
  have hα2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h1 := real_Iic_lawQuantile (ν := ν) hα2
  exact ⟨_, ⟨pos_of_real_Iic_eq hs hpos hα h1, h1⟩, fun x hx =>
    (strictMono_real_Iic hpos).injective (hx.2.trans h1.symm)⟩

end Symmetric

section Mixture

variable (β : Measure ℝ) [IsProbabilityMeasure β] (v : ℝ≥0)

omit [IsProbabilityMeasure β] in
 
theorem rootMixture_map [SFinite β] (γ : Measure ℝ) [IsProbabilityMeasure γ] (t : ℝ) :
    rootMixture β (γ.map fun x => t * x) = (rootMixture β γ).map fun x => t * x := by
  have h1 : Measurable fun x : ℝ => t * x := by fun_prop
  have h2 : β.prod (γ.map fun x => t * x) = (β.prod γ).map (Prod.map id fun x => t * x) := by
    rw [← Measure.map_prod_map β γ measurable_id h1, Measure.map_id]
  rw [rootMixture, rootMixture, h2, Measure.map_map measurable_sqrt_mul
    (measurable_id.prodMap h1), Measure.map_map h1 measurable_sqrt_mul]
  congr 1
  ext p
  change √p.1 * (t * p.2) = t * (√p.1 * p.2)
  ring

 
theorem rootMixture_neg : (rootMixture β (gaussianReal 0 v)).map (fun x => -x) =
    rootMixture β (gaussianReal 0 v) := by
  have h1 := rootMixture_map β (gaussianReal 0 v) (-1)
  simp only [neg_mul, one_mul] at h1
  rw [← h1, gaussianReal_map_neg, neg_zero]

 
theorem rootMixture_gaussianReal_eq_map : rootMixture β (gaussianReal 0 v) =
    (rootMixture β (gaussianReal 0 1)).map fun x => √v * x := by
  rw [← rootMixture_map, map_sqrt_mul_gaussianReal]

variable {β v}

 
theorem rootMixture_Ioo_pos (hβ : ∀ᵐ u ∂β, 0 < u) (hv : v ≠ 0) {x y : ℝ} (hxy : x < y) :
    0 < rootMixture β (gaussianReal 0 v) (Ioo x y) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have hm : Measurable fun u => gaussianReal 0 v {z | √u * z ∈ Ioo x y} :=
    measurable_measure_prodMk_left (measurable_sqrt_mul (measurableSet_Ioo (a := x) (b := y)))
  rw [rootMixture_apply β _ measurableSet_Ioo, lintegral_eq_zero_iff hm] at h
  have h1 : ∀ᵐ u ∂β, False := by
    filter_upwards [h, hβ] with u hu hu0
    have hs := Real.sqrt_pos.2 hu0
    have h2 : {z | √u * z ∈ Ioo x y} = Ioo (x / √u) (y / √u) := by
      ext z
      simp only [mem_ofPred_eq, mem_Ioo]
      rw [div_lt_iff₀ hs, lt_div_iff₀ hs, mul_comm z]
    have h3 := gaussianReal_Ioo_pos 0 hv ((div_lt_div_iff_of_pos_right hs).2 hxy)
    rw [← h2] at h3
    exact h3.ne' hu
  exact (IsProbabilityMeasure.ne_zero β) (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h1))

variable (hβ : ∀ᵐ u ∂β, 0 < u ∧ u < 1) {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
  (hc : (rootMixture β (gaussianReal 0 1)).real (Iic c) = 1 - α / 2)

include hβ hα

 
theorem existsUnique_rootMixture_cutoff :
    ∃! c : ℝ, 0 < c ∧ (rootMixture β (gaussianReal 0 1)).real (Iic c) = 1 - α / 2 := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 1) (hβ.mono fun _ h => h.1)
  exact existsUnique_real_Iic_eq (rootMixture_neg β 1)
    (fun x y h => rootMixture_Ioo_pos (hβ.mono fun _ h => h.1) one_ne_zero h) hα

include hc

theorem rootMixture_cutoff_pos : 0 < c := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 1) (hβ.mono fun _ h => h.1)
  exact pos_of_real_Iic_eq (rootMixture_neg β 1)
    (fun x y h => rootMixture_Ioo_pos (hβ.mono fun _ h => h.1) one_ne_zero h) hα hc

 
theorem lawQuantile_rootMixture (hv : v ≠ 0) :
    (lawQuantile (rootMixture β (gaussianReal 0 v)) (α / 2) = -(√v * c) ∧
        ContinuousAt (lawQuantile (rootMixture β (gaussianReal 0 v))) (α / 2)) ∧
      lawQuantile (rootMixture β (gaussianReal 0 v)) (1 - α / 2) = √v * c ∧
        ContinuousAt (lawQuantile (rootMixture β (gaussianReal 0 v))) (1 - α / 2) := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) hv
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 v) (hβ.mono fun _ h => h.1)
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  refine lawQuantile_outer_of_symmetric (rootMixture_neg β v)
    (fun x y h => rootMixture_Ioo_pos (hβ.mono fun _ h => h.1) hv h) hα ?_
  rw [rootMixture_gaussianReal_eq_map, map_measureReal_apply (by fun_prop) measurableSet_Iic, ← hc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  exact mul_le_mul_iff_right₀ hs

 
theorem two_mul_stdCDF_cutoff_lt : 2 * stdCDF c - 1 < 1 - α := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 1) (hβ.mono fun _ h => h.1)
  have hc0 := rootMixture_cutoff_pos hβ hα hc
  have h1 := lt_rootMixture_Icc (γ := gaussianReal 0 1) hβ hc0 fun d hd =>
    (gaussianReal_Ioo_pos 0 one_ne_zero hd).trans_le (measure_mono Ioo_subset_Ioc_self)
  have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 h1
  change (gaussianReal 0 1).real _ < (rootMixture β (gaussianReal 0 1)).real _ at h2
  rw [real_Icc_neg (rootMixture_neg β 1) hc0.le, hc] at h2
  have h3 := gaussianReal_real_Icc_centered 0 one_ne_zero hc0.le
  rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one] at h3
  linarith

omit hβ hα hc in
 
theorem gaussianReal_Icc_sqrt_mul (hv : v ≠ 0) (hc : 0 ≤ c) :
    gaussianReal 0 v (Icc (-(√v * c)) (√v * c)) = ENNReal.ofReal (2 * stdCDF c - 1) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have h3 := gaussianReal_real_Icc_centered 0 hv (mul_nonneg hs.le hc)
  rw [zero_sub, zero_add, mul_div_cancel_left₀ _ hs.ne'] at h3
  rw [← h3, ofReal_measureReal]

end Mixture

end CovarianceLoss.GaussianInterval
