import CovarianceLoss.GaussianInterval.UniformBridgeLimit

















namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.TransportRegion
open scoped ENNReal Topology unitInterval

universe u v




structure IsPathFunctional {T : Type*} (H : (T → ℝ) → ℝ) : Prop where
  measurable : Measurable H
  abs_le : ∀ g, |H g| ≤ 1
  lipschitz : ∀ (g g' : T → ℝ) (δ : ℝ), (∀ t, |g t - g' t| ≤ δ) → |H g - H g'| ≤ δ

namespace IsPathFunctional

variable {T S : Type*} {H : (T → ℝ) → ℝ}

theorem isPathTest {H : (I → ℝ) → ℝ} (hH : IsPathFunctional H) : IsPathTest H :=
  ⟨hH.measurable, hH.abs_le, hH.lipschitz⟩

 
theorem comp_index (hH : IsPathFunctional H) (τ : T → S) :
    IsPathFunctional fun g : S → ℝ => H fun t => g (τ t) :=
  ⟨hH.measurable.comp (Measurable.of_eval fun t => measurable_pi_apply (τ t)),
    fun _ => hH.abs_le _, fun _ _ δ h => hH.lipschitz _ _ δ fun t => h (τ t)⟩

 
theorem comp_mul (hH : IsPathFunctional H) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    IsPathFunctional fun g : T → ℝ => H fun t => c * g t := by
  refine ⟨hH.measurable.comp (by fun_prop), fun _ => hH.abs_le _,
    fun g g' δ h => hH.lipschitz _ _ δ fun t => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h t)

 
theorem comp_add (hH : IsPathFunctional H) (c : T → ℝ) :
    IsPathFunctional fun g : T → ℝ => H fun t => g t + c t := by
  refine ⟨hH.measurable.comp (by fun_prop), fun _ => hH.abs_le _,
    fun g g' δ h => hH.lipschitz _ _ δ fun t => ?_⟩
  rw [add_sub_add_right_eq_sub]
  exact h t

end IsPathFunctional

section Path

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {s : ℝ}

 
noncomputable def featureLevel (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ) (t : ℝ) : I :=
  ⟨q.real {x | f x ≤ t}, measureReal_nonneg, measureReal_le_one⟩

theorem level_map (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : q.map f = ν) (t : ℝ) : level ν t = featureLevel q f t := by
  refine Subtype.ext ?_
  rw [coe_level, ← hν, map_measureReal_apply hf measurableSet_Iic]
  rfl

 
theorem tendsto_real_le_nhdsGT (hf : Measurable f) (m : Measure E) [IsFiniteMeasure m] (t : ℝ) :
    Tendsto (fun u : ℝ => m.real {x | f x ≤ u}) (𝓝[>] t) (𝓝 (m.real {x | f x ≤ t})) := by
  have h2 := tendsto_measure_biInter_gt (μ := m) (s := fun u : ℝ => {x | f x ≤ u}) (a := t)
    (fun u _ => (measurableSet_le hf measurable_const).nullMeasurableSet)
    (fun i j _ hij x (hx : f x ≤ i) => hx.trans hij) ⟨t + 1, by linarith, measure_ne_top _ _⟩
  have h3 : ⋂ u, ⋂ (_ : u > t), {x | f x ≤ u} = {x | f x ≤ t} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense fun u hu => h u hu, fun h u hu =>
      h.trans hu.le⟩
  rw [h3] at h2
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2

 
noncomputable def levelPath (s : ℝ) (q : Measure E) (f : E → ℝ) (M : ProbabilityMeasure E)
    (t : ℝ) : ℝ :=
  √s * ((M : Measure E).real {x | f x ≤ t} - q.real {x | f x ≤ t})

theorem measurable_levelPath (hf : Measurable f) (s : ℝ) (q : Measure E) :
    Measurable (levelPath s q f) := by
  refine Measurable.of_eval fun t => ?_
  exact ((((evaluation E).measurable_coe
    (measurableSet_le hf measurable_const)).ennreal_toReal).sub_const _).const_mul _




theorem map_levelPath (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f) :
    (stickLaw s hs q).map (levelPath s q f) =
      (stickLaw s hs (volume : Measure I)).map fun D t => scaledPath s D (featureLevel q f t) := by
  obtain ⟨ν, hν⟩ : ∃ ν, q.map f = ν := ⟨_, rfl⟩
  have : IsProbabilityMeasure ν := by
    rw [← hν]
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let G : ProbabilityMeasure ℝ → ℝ → ℝ := fun p t => √s * ((p : Measure ℝ).real (Iic t) -
    ν.real (Iic t))
  have hG : Measurable G := Measurable.of_eval fun t =>
    ((((evaluation ℝ).measurable_coe measurableSet_Iic).ennreal_toReal).sub_const _).const_mul _
  have h1 : levelPath s q f = G ∘ pushProbability hf := by
    funext M t
    change √s * _ = √s * (((M : Measure E).map f).real (Iic t) - ν.real (Iic t))
    rw [← hν, map_measureReal_apply hf measurableSet_Iic,
      map_measureReal_apply hf measurableSet_Iic]
    rfl
  have hQ := measurable_intervalQuantile ν
  have h2 : (stickLaw s hs (volume : Measure I)).map (pushProbability hQ) = stickLaw s hs ν :=
    stickLaw_push hs hQ volume ν (map_intervalQuantile ν)
  rw [h1, ← Measure.map_map hG (measurable_pushProbability hf), stickLaw_push hs hf q ν hν, ← h2,
    Measure.map_map hG (measurable_pushProbability hQ)]
  refine Measure.map_congr ?_
  filter_upwards [ae_stickLaw_ae hs volume ae_uniform_mem_Ioo] with D hD
  funext t
  change √s * (((D : Measure I).map (intervalQuantile ν)).real (Iic t) - ν.real (Iic t)) = _
  rw [scaledPath, map_measureReal_apply hQ measurableSet_Iic, ← level_map q hf ν hν, coe_level]
  congr 2
  refine measureReal_congr ?_
  filter_upwards [hD] with u hu
  have h : intervalQuantile ν u ≤ t ↔ 0 ≤ u ∧ u ≤ level ν t :=
    (intervalQuantile_le_iff ν hu t).trans ⟨fun h => ⟨u.2.1, h⟩, fun h => h.2⟩
  exact h

variable {H : (ℝ → ℝ) → ℝ}



theorem integral_levelPath (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) (hH : Measurable H) :
    ∫ M, H (levelPath s q f M) ∂(stickLaw s hs q) =
      ∫ D, H (fun t => scaledPath s D (featureLevel q f t))
        ∂(stickLaw s hs (volume : Measure I)) := by
  have hm : Measurable fun (D : ProbabilityMeasure I) (t : ℝ) =>
      scaledPath s D (featureLevel q f t) :=
    Measurable.of_eval fun t => measurable_scaledPath s _
  rw [← integral_map (measurable_levelPath hf s q).aemeasurable hH.aestronglyMeasurable,
    map_levelPath hs q hf]
  exact integral_map hm.aemeasurable hH.aestronglyMeasurable

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}






theorem levelPath_limit (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type u} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ),
        Measurable f → ∀ H : (ℝ → ℝ) → ℝ, IsPathFunctional H →
          |∫ M, H (levelPath s q f M) ∂(stickLaw s hs q) -
            ∫ ω, H (fun t => β (featureLevel q f t) ω) ∂P| ≤ ε := by
  obtain ⟨s₀, hs₀, h0⟩ := bridgeLimit_real hβ hε
  refine ⟨s₀, hs₀, fun s hs hss E _ q _ f hf H hH => ?_⟩
  rw [integral_levelPath hs q hf hH.measurable]
  exact h0 s hs hss (fun g => H fun t => g (featureLevel q f t))
    (hH.comp_index (featureLevel q f)).isPathTest

end Path

end CovarianceLoss.DistributionLimit
