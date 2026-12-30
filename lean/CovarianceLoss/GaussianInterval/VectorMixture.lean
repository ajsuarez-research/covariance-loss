import CovarianceLoss.GaussianInterval.MixtureQuantile
import CovarianceLoss.Interior.BallTransfer












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Interior
open scoped ENNReal NNReal Topology RealInnerProductSpace



theorem rootMixture_pos {β γ : Measure ℝ} [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ᵐ u ∂β, 0 < γ {z | √u * z ∈ s}) :
    0 < rootMixture β γ s := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hm : Measurable fun u => γ {z | √u * z ∈ s} :=
    measurable_measure_prodMk_left (measurable_sqrt_mul hs)
  rw [rootMixture_apply β _ hs, lintegral_eq_zero_iff hm] at h0
  have h1 : ∀ᵐ u ∂β, False := by
    filter_upwards [h0, h] with u hu hu0
    exact hu0.ne' hu
  exact (IsProbabilityMeasure.ne_zero β) (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h1))

section Law

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

 
noncomputable def vectorMixture (β : Measure ℝ) (γ : Measure H) : Measure H :=
  (β.prod γ).map fun p => √p.1 • p.2

theorem measurable_sqrt_smul : Measurable fun p : ℝ × H => √p.1 • p.2 := by fun_prop

variable (β : Measure ℝ) (γ : Measure H) [IsProbabilityMeasure β] [IsProbabilityMeasure γ]

instance isProbabilityMeasure_vectorMixture : IsProbabilityMeasure (vectorMixture β γ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_sqrt_smul.aemeasurable).2 inferInstance

omit [IsProbabilityMeasure β] in


theorem map_vectorMixture {F : H → ℝ} (hF : Measurable F)
    (h : ∀ (t : ℝ) (x : H), 0 ≤ t → F (t • x) = t * F x) :
    (vectorMixture β γ).map F = rootMixture β (γ.map F) := by
  have h2 : β.prod (γ.map F) = (β.prod γ).map (Prod.map id F) := by
    rw [← Measure.map_prod_map β γ measurable_id hF, Measure.map_id]
  rw [rootMixture, h2, vectorMixture, Measure.map_map hF measurable_sqrt_smul,
    Measure.map_map measurable_sqrt_mul (measurable_id.prodMap hF)]
  congr 1
  ext p
  exact h _ _ (Real.sqrt_nonneg _)

omit [IsProbabilityMeasure β] in
theorem map_inner_vectorMixture (u : H) :
    (vectorMixture β γ).map (fun x => ⟪u, x⟫) = rootMixture β (γ.map fun x => ⟪u, x⟫) :=
  map_vectorMixture β γ (by fun_prop) fun t x _ => real_inner_smul_right u x t

omit [IsProbabilityMeasure β] in
theorem map_norm_vectorMixture :
    (vectorMixture β γ).map (fun x => ‖x‖) = rootMixture β (γ.map fun x => ‖x‖) :=
  map_vectorMixture β γ (by fun_prop) fun t x ht => by rw [norm_smul, Real.norm_of_nonneg ht]

variable {β}

 
theorem integral_norm_sq_vectorMixture (hβ : ∀ᵐ u ∂β, 0 ≤ u) :
    ∫ x, ‖x‖ ^ 2 ∂(vectorMixture β γ) = (∫ u, u ∂β) * ∫ x, ‖x‖ ^ 2 ∂γ := by
  have h1 : ∀ᵐ p ∂(β.prod γ), 0 ≤ p.1 := Measure.quasiMeasurePreserving_fst.ae hβ
  rw [vectorMixture, integral_map measurable_sqrt_smul.aemeasurable
    (by fun_prop : Measurable fun x : H => ‖x‖ ^ 2).aestronglyMeasurable,
    ← integral_prod_mul (fun u : ℝ => u) fun x : H => ‖x‖ ^ 2]
  refine integral_congr_ae (h1.mono fun p hp => ?_)
  simp only
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]

end Law

section Quantile

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] {α : ℝ}

 
theorem normQuantile_eq_lawQuantile (L : Measure H) [IsProbabilityMeasure L]
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    normQuantile L α = lawQuantile (L.map fun x => ‖x‖) (1 - α) := by
  have hm : Measurable fun x : H => ‖x‖ := by fun_prop
  have : IsProbabilityMeasure (L.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine eq_of_forall_ge_iff fun t => ?_
  rw [normQuantile_le_iff hα, lawQuantile_le_iff _ (by linarith [hα.2]) (by linarith [hα.1]),
    normCDF_eq_real_map]



theorem tendsto_normQuantile {ι : Type*} {l : Filter ι} {L : ι → ProbabilityMeasure H}
    {ν : ProbabilityMeasure H} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (lawQuantile ((ν : Measure H).map fun x => ‖x‖)) (1 - α))
    (hL : Tendsto L l (𝓝 ν)) :
    Tendsto (fun i => normQuantile (L i : Measure H) α) l (𝓝 (normQuantile (ν : Measure H) α)) := by
  have h1 : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL
    (continuous_norm (E := H))
  have h3 := tendsto_lawQuantile_of_continuousAt h2 h1
    (by simpa only [ProbabilityMeasure.toMeasure_map] using hc)
  simpa only [normQuantile_eq_lawQuantile _ hα, ProbabilityMeasure.toMeasure_map] using h3

end Quantile

section Radius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {γ : Measure H} [IsGaussian γ]
  {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 < u ∧ u < 1)
  (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)

include hγ hγ0

 
theorem nullSingletonClass_map_norm : NullSingletonClass (γ.map fun x => ‖x‖) := by
  refine ⟨fun r => ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton r)]
  exact measure_norm_eq hγ hγ0 r

 
theorem map_norm_Ioo_pos {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    0 < (γ.map fun x => ‖x‖) (Ioo r s) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioo]
  exact measure_shell_pos hγ hγ0 hr hrs

include hβ

omit [IsProbabilityMeasure β] in
 
theorem nullSingletonClass_map_norm_vectorMixture :
    NullSingletonClass ((vectorMixture β γ).map fun x => ‖x‖) := by
  have := nullSingletonClass_map_norm hγ hγ0
  have hp : IsProbabilityMeasure (γ.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [map_norm_vectorMixture]
  exact nullSingletonClass_rootMixture _ (hβ.mono fun _ h => h.1)

 
theorem strictMonoOn_normCDF_vectorMixture :
    StrictMonoOn (normCDF (vectorMixture β γ)) (Ici 0) := by
  intro r hr s _ hrs
  have hp : IsProbabilityMeasure (γ.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hr0 : 0 ≤ r := hr
  have h1 : 0 < rootMixture β (γ.map fun x => ‖x‖) (Ioo r s) := by
    refine rootMixture_pos measurableSet_Ioo (hβ.mono fun u hu => ?_)
    have hs := Real.sqrt_pos.2 hu.1
    have h2 : {z | √u * z ∈ Ioo r s} = Ioo (r / √u) (s / √u) := by
      ext z
      simp only [mem_ofPred_eq, mem_Ioo]
      rw [div_lt_iff₀ hs, lt_div_iff₀ hs, mul_comm z]
    rw [h2]
    exact map_norm_Ioo_pos hγ hγ0 (by positivity) ((div_lt_div_iff_of_pos_right hs).2 hrs)
  rw [← map_norm_vectorMixture] at h1
  have hp' : IsProbabilityMeasure ((vectorMixture β γ).map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [normCDF_eq_real_map, normCDF_eq_real_map]
  have h3 : Disjoint (Iic r) (Ioo r s) := disjoint_left.2 fun z hz hz' => hz'.1.not_ge hz
  have h4 : 0 < ((vectorMixture β γ).map fun x => ‖x‖).real (Ioo r s) :=
    ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)
  have h5 : ((vectorMixture β γ).map fun x => ‖x‖).real (Iic r ∪ Ioo r s) ≤
      ((vectorMixture β γ).map fun x => ‖x‖).real (Iic s) :=
    measureReal_mono (union_subset (Iic_subset_Iic.2 hrs.le) fun z hz => hz.2.le)
  rw [measureReal_union h3 measurableSet_Ioo] at h5
  linarith

 
theorem normCDF_lt_normCDF_vectorMixture {r : ℝ} (hr : 0 < r) :
    normCDF γ r < normCDF (vectorMixture β γ) r := by
  have hp : IsProbabilityMeasure (γ.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 := lt_rootMixture_Icc (γ := γ.map fun x => ‖x‖) hβ hr fun d hd =>
    (map_norm_Ioo_pos hγ hγ0 hr.le hd).trans_le (measure_mono Ioo_subset_Ioc_self)
  rw [← map_norm_vectorMixture] at h1
  have h2 (L : Measure H) : (L.map fun x => ‖x‖) (Icc (-r) r) = L {x | ‖x‖ ≤ r} := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc]
    congr 1
    ext x
    simp only [mem_preimage, mem_Icc, mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨by linarith [norm_nonneg x], h⟩⟩
  rw [h2, h2] at h1
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 h1

variable {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)

include hα

 
theorem normCDF_normQuantile_vectorMixture :
    normCDF (vectorMixture β γ) (normQuantile (vectorMixture β γ) α) = 1 - α := by
  have hp : IsProbabilityMeasure ((vectorMixture β γ).map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have := nullSingletonClass_map_norm_vectorMixture hβ hγ hγ0
  rw [normCDF_eq_real_map, normQuantile_eq_lawQuantile _ hα]
  exact real_Iic_lawQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩

 
theorem normQuantile_vectorMixture_pos : 0 < normQuantile (vectorMixture β γ) α := by
  have h1 := normCDF_normQuantile_vectorMixture hβ hγ hγ0 hα
  have := nullSingletonClass_map_norm_vectorMixture hβ hγ hγ0
  by_contra! h
  have h2 : normCDF (vectorMixture β γ) (normQuantile (vectorMixture β γ) α) ≤
      normCDF (vectorMixture β γ) 0 := monotone_normCDF h
  have h3 : normCDF (vectorMixture β γ) 0 = 0 := by
    have h4 : (fun x : H => ‖x‖) ⁻¹' {0} = {x : H | ‖x‖ ≤ 0} := by
      ext x
      simp
    rw [normCDF, measureReal_def, ← h4, ← Measure.map_apply (by fun_prop)
      (measurableSet_singleton 0), measure_singleton, ENNReal.toReal_zero]
  linarith [hα.2]



theorem normCDF_normQuantile_vectorMixture_lt :
    normCDF γ (normQuantile (vectorMixture β γ) α) < 1 - α :=
  (normCDF_lt_normCDF_vectorMixture hβ hγ hγ0
    (normQuantile_vectorMixture_pos hβ hγ hγ0 hα)).trans_eq
      (normCDF_normQuantile_vectorMixture hβ hγ hγ0 hα)

 
theorem continuousAt_lawQuantile_vectorMixture :
    ContinuousAt (lawQuantile ((vectorMixture β γ).map fun x => ‖x‖)) (1 - α) := by
  have hp : IsProbabilityMeasure ((vectorMixture β γ).map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h2 := normCDF_normQuantile_vectorMixture hβ hγ hγ0 hα
  have h3 := normQuantile_vectorMixture_pos hβ hγ hγ0 hα
  refine (lawQuantile_eq_and_continuousAt _ (c := normQuantile (vectorMixture β γ) α) h1
    (fun x hx => ?_) fun x hx => ?_).2
  · rw [← normCDF_eq_real_map]
    exact not_le.1 fun h => hx.not_ge ((normQuantile_le_iff hα x).2 h)
  · rw [← normCDF_eq_real_map, ← h2]
    exact strictMonoOn_normCDF_vectorMixture hβ hγ hγ0 h3.le (h3.trans hx).le hx

end Radius

end CovarianceLoss.GaussianInterval
