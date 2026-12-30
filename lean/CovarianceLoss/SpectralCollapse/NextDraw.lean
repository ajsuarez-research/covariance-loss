import CovarianceLoss.GaussianInterval.HarmonicContinuation










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval

universe u

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] {F : Type*}
  [NormedAddCommGroup F] (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)]
  (h : H) (k : ℕ)

 
theorem integrable_next_iff {G : History H E k × E → F} (hG : StronglyMeasurable G) :
    Integrable (fun y => G (withStart h k y, y k)) (continuation q h) ↔
      (∀ᵐ y ∂(continuation q h),
        Integrable (fun e => G (withStart h k y, e)) (q k (withStart h k y))) ∧
      Integrable (fun y => ∫ e, ‖G (withStart h k y, e)‖ ∂(q k (withStart h k y)))
        (continuation q h) := by
  have hm : Measurable fun y : ℕ → E => (withStart h k y, y k) :=
    (measurable_withStart h k).prodMk (measurable_pi_apply k)
  have hw : Measurable (withStart h k : (ℕ → E) → History H E k) := measurable_withStart h k
  have h1 := (integrable_map_measure (μ := continuation q h) hG.aestronglyMeasurable
    hm.aemeasurable).symm
  rw [(continuation_draw q h k).map_eq, Measure.integrable_compProd_iff hG.aestronglyMeasurable,
    ae_map_iff hw.aemeasurable (measurableSet_kernel_integrable (κ := q k)
      (f := fun z e => G (z, e)) hG),
    integrable_map_measure (hG.norm.integral_kernel_prod_right' (κ := q k)).aestronglyMeasurable
      hw.aemeasurable] at h1
  exact h1

variable [NormedSpace ℝ F]

 
theorem integral_next {G : History H E k × E → F} (hG : StronglyMeasurable G)
    (hi : Integrable (fun y => G (withStart h k y, y k)) (continuation q h)) :
    ∫ y, G (withStart h k y, y k) ∂(continuation q h) =
      ∫ y, ∫ e, G (withStart h k y, e) ∂(q k (withStart h k y)) ∂(continuation q h) := by
  have hm : Measurable fun y : ℕ → E => (withStart h k y, y k) :=
    (measurable_withStart h k).prodMk (measurable_pi_apply k)
  have hw : Measurable (withStart h k : (ℕ → E) → History H E k) := measurable_withStart h k
  have hi' := (integrable_map_measure (μ := continuation q h) hG.aestronglyMeasurable
    hm.aemeasurable).2 hi
  rw [(continuation_draw q h k).map_eq] at hi'
  rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable, (continuation_draw q h k).map_eq,
    Measure.integral_compProd hi', integral_map hw.aemeasurable
      (hG.integral_kernel_prod_right' (κ := q k)).aestronglyMeasurable]

 
theorem condExp_next [CompleteSpace F] {G : History H E k × E → F} (hG : StronglyMeasurable G)
    (hi : Integrable (fun y => G (withStart h k y, y k)) (continuation q h)) :
    (continuation q h)[fun y => G (withStart h k y, y k) | futureFiltration E h k]
      =ᵐ[continuation q h] fun y => ∫ e, G (withStart h k y, e) ∂(q k (withStart h k y)) := by
  have hw : Measurable (withStart h k : (ℕ → E) → History H E k) := measurable_withStart h k
  have hs : StronglyMeasurable fun z : History H E k => ∫ e, G (z, e) ∂(q k z) :=
    hG.integral_kernel_prod_right' (κ := q k)
  have hi2 : Integrable (fun y => ∫ e, G (withStart h k y, e) ∂(q k (withStart h k y)))
      (continuation q h) :=
    ((integrable_next_iff q h k hG).1 hi).2.mono'
      (hs.comp_measurable hw).aestronglyMeasurable
      (ae_of_all _ fun y => norm_integral_le_integral_norm _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((futureFiltration E h).le k) hi
    (fun _ _ _ => hi2.integrableOn) ?_ ?_).symm
  · rintro _ ⟨B, hB, rfl⟩ _
    have hB' : MeasurableSet (withStart h k ⁻¹' B : Set (ℕ → E)) := hw hB
    have hG' : StronglyMeasurable fun p : History H E k × E => (Prod.fst ⁻¹' B).indicator G p :=
      hG.indicator (measurable_fst hB)
    have he (y : ℕ → E) (e : E) : (Prod.fst ⁻¹' B).indicator G (withStart h k y, e) =
        (withStart h k ⁻¹' B).indicator (fun y => G (withStart h k y, e)) y := rfl
    have he' (y : ℕ → E) : (Prod.fst ⁻¹' B).indicator G (withStart h k y, y k) =
        (withStart h k ⁻¹' B).indicator (fun y => G (withStart h k y, y k)) y := rfl
    have h1 := integral_next q h k hG' (by
      simp only [he']
      exact (integrable_indicator_iff hB').2 hi.integrableOn)
    have h2 (y : ℕ → E) : ∫ e, (Prod.fst ⁻¹' B).indicator G (withStart h k y, e)
        ∂(q k (withStart h k y)) = (withStart h k ⁻¹' B).indicator
          (fun y => ∫ e, G (withStart h k y, e) ∂(q k (withStart h k y))) y := by
      by_cases hy : y ∈ (withStart h k ⁻¹' B : Set (ℕ → E))
      · rw [Set.indicator_of_mem hy]
        refine integral_congr_ae (ae_of_all _ fun e => ?_)
        simp only
        rw [he, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, ← integral_zero E F (μ := q k (withStart h k y))]
        refine integral_congr_ae (ae_of_all _ fun e => ?_)
        simp only
        rw [he, Set.indicator_of_notMem hy]
    simp only [h2, he'] at h1
    rw [integral_indicator hB', integral_indicator hB'] at h1
    exact h1.symm
  · exact (hs.comp_measurable (show Measurable[futureFiltration E h k]
      (withStart h k : (ℕ → E) → _) from Measurable.of_comap_le le_rfl)).aestronglyMeasurable

omit [NormedSpace ℝ F] [NormedAddCommGroup F] in
 
theorem map_next :
    (continuation q h).map (fun y => y k) =
      ((q k).comap (withStart h k) (measurable_withStart h k)) ∘ₘ (continuation q h) := by
  have h1 := congrArg Measure.snd (continuation_draw q h k).map_eq
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (measurable_withStart h k)
    (measurable_pi_apply k)] at h1
  rw [h1]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map ((q k).measurable_coe hs) (measurable_withStart h k)]
  rfl

end CovarianceLoss.SpectralCollapse
