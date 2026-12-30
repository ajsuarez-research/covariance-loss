import CovarianceLoss.JointPath.Iteration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.JointPath

section Conditioning

variable {Ω H E : Type*} {m₀ : MeasurableSpace Ω} [mH : MeasurableSpace H]
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H}

theorem conditional_draw [StandardBorelSpace E] [Nonempty E] {Y : Ω → E}
    {q : Kernel H E} [IsMarkovKernel q] (hX : Measurable X) (hY : Measurable Y)
    (h : HasCondDistrib Y X q P) :
    ∀ᵐ ω ∂P, @condDistrib Ω Ω E _ _ _ m₀ (mH.comap X) Y id P _ ω = q (X ω) := by
  let m := mH.comap X
  have hm : Measurable[m] X := Measurable.of_comap_le le_rfl
  have hi : @Measurable Ω Ω m₀ m id := measurable_id'' hX.comap_le
  let K := q.comap X hm
  have he : @HasCondDistrib Ω Ω E m₀ m _ Y id K P := by
    refine ⟨(hi.prodMk hY).aemeasurable, Measure.ext_prod ?_⟩
    intro s t hs ht
    rw [Measure.map_apply (hi.prodMk hY) (hs.prod ht), Measure.compProd_apply_prod hs ht,
      @setLIntegral_map Ω Ω m₀ m P _ id s hs (K.measurable_coe ht) hi]
    obtain ⟨r, hr, rfl⟩ := hs
    have hx := congrArg (fun μ : Measure (H × E) ↦ μ (r ×ˢ t)) h.map_eq
    rw [Measure.map_apply (hX.prodMk hY) (hr.prod ht), Measure.compProd_apply_prod hr ht,
      @setLIntegral_map Ω H m₀ mH P _ X r hr (q.measurable_coe ht) hX] at hx
    exact hx
  exact ae_of_ae_map hi.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hi.aemeasurable hY.aemeasurable).mp he)

omit [IsProbabilityMeasure P] in
theorem Projects.set_lintegral {U V : Ω → ℝ≥0∞} (h : Projects P X U V)
    (hX : Measurable X) {s : Set Ω} (hs : MeasurableSet[mH.comap X] s) :
    ∫⁻ ω in s, U ω ∂P = ∫⁻ ω in s, V ω ∂P := by
  obtain ⟨r, hr, rfl⟩ := hs
  have hx := h (r.indicator (fun _ ↦ 1)) (measurable_const.indicator hr)
  rw [← lintegral_indicator (hX hr), ← lintegral_indicator (hX hr)]
  simpa only [← Set.indicator_comp_right X, ← Set.indicator_mul_left,
    Function.comp_apply, one_mul] using hx

theorem integrable_toReal {U : Ω → ℝ≥0∞} (hu : Measurable U) (hb : ∀ ω, U ω ≤ 1) :
    Integrable (fun ω ↦ (U ω).toReal) P := by
  refine (integrable_const (1 : ℝ)).mono' hu.ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hb ω)

theorem Projects.condExp {U : Ω → ℝ≥0∞} {v : H → ℝ≥0∞} (h : Projects P X U (v ∘ X))
    (hX : Measurable X) (hu : Measurable U) (hv : Measurable v)
    (hb : ∀ ω, U ω ≤ 1) (hc : ∀ x, v x ≤ 1) :
    (fun ω ↦ (v (X ω)).toReal) =ᵐ[P] P[fun ω ↦ (U ω).toReal | mH.comap X] := by
  have hm : Measurable[mH.comap X] X := Measurable.of_comap_le le_rfl
  have hi : Integrable (fun ω ↦ (v (X ω)).toReal) P :=
    integrable_toReal (hv.comp hX) (fun ω ↦ hc (X ω))
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le (integrable_toReal hu hb)
    (fun _ _ _ ↦ hi.integrableOn) ?_ (hv.ennreal_toReal.comp hm).aestronglyMeasurable
  intro s hs _
  change (∫ ω in s, ((v ∘ X) ω).toReal ∂P) = _
  rw [integral_toReal (hv.comp hX).aemeasurable (ae_of_all _ fun ω ↦
    (hc (X ω)).trans_lt ENNReal.one_lt_top),
    integral_toReal hu.aemeasurable (ae_of_all _ fun ω ↦ (hb ω).trans_lt ENNReal.one_lt_top),
    h.set_lintegral hX hs]

end Conditioning


universe u v

variable (H E : Type u) (S : Type v) [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]

def observed : Filtration ℕ (inferInstance : MeasurableSpace (Path H E S)) where
  seq k := MeasurableSpace.comap (history k) inferInstance
  le' k := (measurable_history k).comap_le
  mono' := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    let f : History H E (k + 1) → History H E k :=
      fun x ↦ (x.1, fun i ↦ x.2 i.castSucc)
    have hf : Measurable f := measurable_fst.prodMk (Measurable.of_eval fun i ↦
      (measurable_pi_apply i.castSucc).comp measurable_snd)
    exact (hf.comp (show Measurable[MeasurableSpace.comap (history (k + 1)) inferInstance]
      (history (k + 1) : Path H E S → _) from Measurable.of_comap_le le_rfl)).comap_le

variable {H E S}

theorem adapted_history (k : ℕ) :
    Measurable[observed H E S k] (history k) :=
  Measurable.of_comap_le le_rfl

theorem prob_le_one {Ω : Type*} [MeasurableSpace Ω] (K : Kernel Ω E)
    [IsMarkovKernel K] (A : Set E) (ω : Ω) : K ω A ≤ 1 :=
  (measure_mono (Set.subset_univ A)).trans_eq measure_univ

section Laws

variable [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  {ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)} [∀ k, IsMarkovKernel (ρ k)]
  {ν : (k : ℕ) → Kernel (History H E k) S} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)

include hν hq

theorem observation_law (h : H) (k : ℕ) :
    ∀ᵐ ω ∂pathLaw ρ (ν 0) h,
      @condDistrib _ _ E _ _ _ _ (observed H E S k) (draw k) id (pathLaw ρ (ν 0) h) _ ω =
        q k (history k ω) :=
  conditional_draw (measurable_history k) (measurable_draw k) (path_observation hν hq h k)

theorem latent_law (h : H) (k : ℕ) :
    ∀ᵐ ω ∂pathLaw ρ (ν 0) h,
      @condDistrib _ _ S _ _ _ _ (observed H E S k) (latent k) id (pathLaw ρ (ν 0) h) _ ω =
        ν k (history k ω) :=
  conditional_draw (measurable_history k) (measurable_latent k) (path_induction hν hq h k).1

theorem latent_projection (h : H) (k : ℕ) (D : Kernel S E) [IsMarkovKernel D]
    {A : Set E} (hA : MeasurableSet A) (hb : ∀ i, Barycentric (ρ i) (fun s ↦ D s A)) :
    let P := pathLaw ρ (ν 0) h
    let X := fun ω : Path H E S ↦ (history k ω, latent k ω)
    (fun ω ↦ (D (latent k ω) A).toReal) =ᵐ[P]
      P[fun ω ↦ (D (latent 0 ω) A).toReal | MeasurableSpace.comap X inferInstance] := by
  intro P X
  have hp := (path_induction hν hq h k).2 _ (D.measurable_coe hA) hb
  exact Projects.condExp (P := P) (X := X) (U := fun ω ↦ D (latent 0 ω) A)
    (v := fun z ↦ D z.2 A) hp
    ((measurable_history k).prodMk (measurable_latent k))
    ((D.measurable_coe hA).comp (measurable_latent 0)) ((D.measurable_coe hA).comp measurable_snd)
    (fun ω ↦ prob_le_one D A (latent 0 ω)) (fun z ↦ prob_le_one D A z.2)

theorem setwise_projection (h : H) (k : ℕ) (D : Kernel S E) [IsMarkovKernel D]
    (hmean : D ∘ₖ ν k = q k) {A : Set E} (hA : MeasurableSet A)
    (hb : ∀ i, Barycentric (ρ i) (fun s ↦ D s A)) :
    let P := pathLaw ρ (ν 0) h
    (fun ω ↦ (q k (history k ω) A).toReal) =ᵐ[P]
      P[fun ω ↦ (D (latent 0 ω) A).toReal | observed H E S k] :=
  Projects.condExp (v := fun x ↦ q k x A) (path_setwise hν hq h k D hmean hA hb)
    (measurable_history k) ((D.measurable_coe hA).comp (measurable_latent 0))
    ((q k).measurable_coe hA) (fun ω ↦ prob_le_one D A (latent 0 ω)) (prob_le_one (q k) A)

end Laws

end CovarianceLoss.JointPath
