import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.Intervention.LevelIntegral
import CovarianceLoss.TransportRegion.StickMap
















open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.TransportRegion
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology unitInterval

namespace CovarianceLoss.Intervention

variable {s b : ℝ}

section Path

 
noncomputable def scaledPath (s : ℝ) (D : ProbabilityMeasure I) (t : I) : ℝ :=
  √s * ((D : Measure I).real (Icc 0 t) - t)

variable (D : ProbabilityMeasure I)

theorem abs_real_sub_le (t : I) : |(D : Measure I).real (Icc 0 t) - t| ≤ 1 := by
  have h1 : (D : Measure I).real (Icc 0 t) ≤ 1 := measureReal_le_one
  have h2 : 0 ≤ (D : Measure I).real (Icc 0 t) := measureReal_nonneg
  rw [abs_le]
  constructor
  · linarith [t.2.2]
  · linarith [t.2.1]

theorem abs_scaledPath_le (t : I) : |scaledPath s D t| ≤ √s := by
  rw [scaledPath, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg s) (abs_real_sub_le D t)

theorem measurable_scaledPath (s : ℝ) (t : I) :
    Measurable fun D : ProbabilityMeasure I => scaledPath s D t :=
  ((((evaluation I).measurable_coe measurableSet_Icc).ennreal_toReal).sub_const _).const_mul _

theorem measurable_scaledPath_right (s : ℝ) : Measurable (scaledPath s D) := by
  have h : Monotone fun t : I => (D : Measure I).real (Icc 0 t) := fun _ _ h =>
    measureReal_mono (Icc_subset_Icc_right h)
  exact (h.measurable.sub measurable_subtypeVal).const_mul _

 
theorem continuousWithinAt_scaledPath (s : ℝ) (t : I) :
    ContinuousWithinAt (scaledPath s D) (Ici t) t := by
  have : IsProbabilityMeasure ((D : Measure I).map (Subtype.val : I → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance
  have h1 (u : I) : (D : Measure I).real (Icc 0 u) =
      cdf ((D : Measure I).map (Subtype.val : I → ℝ)) u := by
    rw [cdf_eq_real, map_measureReal_apply measurable_subtypeVal measurableSet_Iic]
    congr 1
    ext v
    exact ⟨fun h => h.2, fun h => ⟨v.2.1, h⟩⟩
  have h2 : ContinuousWithinAt (fun u : I => cdf ((D : Measure I).map (Subtype.val : I → ℝ)) u)
      (Ici t) t :=
    ((cdf ((D : Measure I).map (Subtype.val : I → ℝ))).right_continuous t).comp
      continuous_subtypeVal.continuousWithinAt fun _ h => h
  refine ((h2.congr (fun u _ => h1 u) (h1 t)).sub
    continuous_subtypeVal.continuousWithinAt).const_smul (√s)

end Path

section Quantile

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

 
noncomputable def intervalQuantile (u : I) : ℝ := lawQuantile ν u

theorem measurable_intervalQuantile : Measurable (intervalQuantile ν) :=
  (measurable_lawQuantile_right ν).comp measurable_subtypeVal

 
theorem map_intervalQuantile : (volume : Measure I).map (intervalQuantile ν) = ν := by
  have h1 : (volume : Measure I).map (Subtype.val : I → ℝ) = volume.restrict (Ioo 0 1) := by
    rw [unitInterval.measurePreserving_subtypeVal.map_eq]
    exact (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have h2 := Measure.map_map (μ := (volume : Measure I)) (measurable_lawQuantile_right ν)
    (measurable_subtypeVal (p := fun x : ℝ => x ∈ I))
  rw [h1, map_lawQuantile ν] at h2
  exact h2.symm

theorem intervalQuantile_le_iff {u : I} (hu : u ∈ Ioo (0 : I) 1) (y : ℝ) :
    intervalQuantile ν u ≤ y ↔ u ≤ level ν y :=
  lawQuantile_le_iff ν (Subtype.coe_lt_coe.2 hu.1) (Subtype.coe_lt_coe.2 hu.2)

variable {ν}

theorem intervalQuantile_mem (hν : ∀ᵐ y ∂ν, y ∈ Icc (-b) b) {u : I} (hu : u ∈ Ioo (0 : I) 1) :
    intervalQuantile ν u ∈ Icc (-b) b := by
  constructor
  · by_contra h
    obtain ⟨y, h1, h2⟩ := exists_between (not_le.1 h)
    have h3 : level ν y = 0 := by
      have h5 : ν (Iic y) = 0 := by
        have h6 : Iic y ⊆ {z | ¬z ∈ Icc (-b) b} := fun z hz hz' =>
          absurd (hz'.1.trans hz) (not_le.2 h2)
        exact measure_mono_null h6 (ae_iff.1 hν)
      refine Subtype.ext ?_
      rw [coe_level, measureReal_def, h5]
      rfl
    have h4 := (intervalQuantile_le_iff ν hu y).1 h1.le
    rw [h3] at h4
    exact absurd hu.1 (not_lt.2 h4)
  · rw [intervalQuantile_le_iff ν hu]
    refine Subtype.coe_le_coe.1 ?_
    have h3 : ν.real (Iic b) = 1 := by
      have h4 : (Iic b)ᶜ ⊆ {z | ¬z ∈ Icc (-b) b} := fun z hz hz' => hz hz'.2
      have h5 := (prob_compl_eq_zero_iff measurableSet_Iic).1 (measure_mono_null h4 (ae_iff.1 hν))
      rw [measureReal_def, h5]
      rfl
    rw [coe_level, h3]
    exact u.2.2




theorem sqrt_mul_integral_quantile_sub (hb : 0 ≤ b) (hν : ∀ᵐ y ∂ν, y ∈ Icc (-b) b) (s : ℝ)
    (D : ProbabilityMeasure I) (hD : ∀ᵐ u ∂(D : Measure I), u ∈ Ioo (0 : I) 1) :
    √s * (∫ u, intervalQuantile ν u ∂(D : Measure I) - ∫ y, y ∂ν) =
      -∫ y in (-b)..b, scaledPath s D (level ν y) := by
  have hQ := measurable_intervalQuantile ν
  have : IsProbabilityMeasure ((D : Measure I).map (intervalQuantile ν)) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).2 inferInstance
  have h1 (y : ℝ) : ((D : Measure I).map (intervalQuantile ν)).real (Iic y) =
      (D : Measure I).real (Icc 0 (level ν y)) := by
    rw [map_measureReal_apply hQ measurableSet_Iic]
    refine measureReal_congr ?_
    filter_upwards [hD] with u hu
    have h : intervalQuantile ν u ≤ y ↔ 0 ≤ u ∧ u ≤ level ν y :=
      (intervalQuantile_le_iff ν hu y).trans ⟨fun h => ⟨u.2.1, h⟩, fun h => h.2⟩
    exact h
  have h2 : ∀ᵐ y ∂(D : Measure I).map (intervalQuantile ν), y ∈ Icc (-b) b :=
    (ae_map_iff hQ.aemeasurable measurableSet_Icc).2
      (hD.mono fun u hu => intervalQuantile_mem hν hu)
  have h3 := integral_real_Iic hb ((D : Measure I).map (intervalQuantile ν)) h2
  have h4 := integral_real_Iic hb ν hν
  rw [integral_map (f := fun y : ℝ => y) hQ.aemeasurable
    measurable_id.aestronglyMeasurable] at h3
  simp only [h1] at h3
  have h5 (m : ℝ → ℝ) (hm : Monotone m) : IntervalIntegrable m volume (-b) b :=
    hm.intervalIntegrable
  have h6 : Monotone fun y => (D : Measure I).real (Icc 0 (level ν y)) := fun _ _ h =>
    measureReal_mono (Icc_subset_Icc_right (monotone_level ν h))
  have h7 : Monotone fun y => ν.real (Iic y) := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)
  have h8 : ∫ y in (-b)..b, scaledPath s D (level ν y) =
      √s * ((∫ y in (-b)..b, (D : Measure I).real (Icc 0 (level ν y))) -
        ∫ y in (-b)..b, ν.real (Iic y)) := by
    rw [← intervalIntegral.integral_sub (h5 _ h6) (h5 _ h7),
      ← intervalIntegral.integral_const_mul]
    rfl
  rw [h8, h3, h4]
  ring

end Quantile

section Law

variable {E : Type*} [MeasurableSpace E]

 
theorem ae_stickLaw_ae (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {A : Set E}
    (h : ∀ᵐ x ∂q, x ∈ A) :
    ∀ᵐ M ∂(stickLaw s hs q), ∀ᵐ x ∂((M : ProbabilityMeasure E) : Measure E), x ∈ A := by
  have h1 : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA => cell_mean hs q hA
  exact Measure.ae_ae_of_ae_comp (κ := evaluation E) (by rwa [h1])

theorem ae_uniform_mem_Ioo : ∀ᵐ u ∂(volume : Measure I), u ∈ Ioo (0 : I) 1 := by
  have h (x : I) : ∀ᵐ u ∂(volume : Measure I), u ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [h 0, h 1] with u h0 h1
  exact ⟨lt_of_le_of_ne u.2.1 (Ne.symm h0), lt_of_le_of_ne u.2.2 h1⟩




theorem map_scaled_mean_eq (hs : 0 < s) (hb : 0 ≤ b) (q : Measure E) [IsProbabilityMeasure q]
    {f : E → ℝ} (hf : Measurable f) (hfb : ∀ x, |f x| ≤ b) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : q.map f = ν) :
    (stickLaw s hs q).map (fun M : ProbabilityMeasure E =>
        √s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q)) =
      (stickLaw s hs (volume : Measure I)).map fun D =>
        -∫ y in (-b)..b, scaledPath s D (level ν y) := by
  have hνb : ∀ᵐ y ∂ν, y ∈ Icc (-b) b := by
    rw [← hν]
    exact (ae_map_iff hf.aemeasurable measurableSet_Icc).2 (ae_of_all _ fun x => abs_le.1 (hfb x))
  have hmean : ∫ x, f x ∂q = ∫ y, y ∂ν := by
    rw [← hν]
    exact (integral_map (f := fun y : ℝ => y) hf.aemeasurable
      measurable_id.aestronglyMeasurable).symm
  let G : ProbabilityMeasure ℝ → ℝ := fun p => √s * (∫ y, y ∂(p : Measure ℝ) - ∫ y, y ∂ν)
  have hG : Measurable G :=
    (((measurable_id.stronglyMeasurable.integral_kernel
      (κ := evaluation ℝ)).measurable).sub_const _).const_mul _
  have h1 : (fun M : ProbabilityMeasure E => √s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q)) =
      G ∘ pushProbability hf := by
    funext M
    change _ = √s * (∫ y, y ∂(M : Measure E).map f - ∫ y, y ∂ν)
    rw [integral_map (f := fun y : ℝ => y) hf.aemeasurable measurable_id.aestronglyMeasurable,
      hmean]
  have hQ := measurable_intervalQuantile ν
  have h2 : (stickLaw s hs (volume : Measure I)).map (pushProbability hQ) = stickLaw s hs ν :=
    stickLaw_push hs hQ volume ν (map_intervalQuantile ν)
  rw [h1, ← Measure.map_map hG (measurable_pushProbability hf), stickLaw_push hs hf q ν hν, ← h2,
    Measure.map_map hG (measurable_pushProbability hQ)]
  refine Measure.map_congr ?_
  filter_upwards [ae_stickLaw_ae hs volume ae_uniform_mem_Ioo] with D hD
  have h3 := sqrt_mul_integral_quantile_sub hb hνb s D hD
  rw [← h3]
  change √s * (∫ y, y ∂(D : Measure I).map (intervalQuantile ν) - ∫ y, y ∂ν) = _
  rw [integral_map (f := fun y : ℝ => y) hQ.aemeasurable measurable_id.aestronglyMeasurable]

end Law

end CovarianceLoss.Intervention
