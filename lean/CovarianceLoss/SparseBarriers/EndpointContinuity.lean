import CovarianceLoss.SparseBarriers.HitFrom










namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory Set Filter unitInterval
open scoped NNReal Topology

section Path

variable {K : Set ℝ} {b b' : ℝ≥0 → ℝ} {c : ℝ≥0} {ι : Type*} {p : Filter ι} {F : ι → ℝ≥0 → ℝ}

 
theorem hitFrom_congr (h : ∀ t ∈ Icc c 1, b t = b' t) : hitFrom c K b = hitFrom c K b' := by
  have h1 : Icc c 1 ∩ {t | b t ∈ K} = Icc c 1 ∩ {t | b' t ∈ K} := by
    ext t
    refine and_congr_right fun ht => ?_
    change b t ∈ K ↔ b' t ∈ K
    rw [h t ht]
  by_cases h2 : ∃ t ∈ Icc c 1, b t ∈ K
  · have h3 : ∃ t ∈ Icc c 1, b' t ∈ K := by
      obtain ⟨t, ht, h4⟩ := h2
      exact ⟨t, ht, h t ht ▸ h4⟩
    exact (Function.hittingBtwn_eq_sInf_of_exists h2).trans
      ((congrArg sInf h1).trans (Function.hittingBtwn_eq_sInf_of_exists h3).symm)
  · push Not at h2
    rw [hitFrom_eq_one h2, hitFrom_eq_one fun t ht => h t ht ▸ h2 t ht]




theorem tendsto_hitFrom (hK : IsClosed K) (hb : Continuous b) (hc : c ≤ 1)
    (hx : hitFrom c K b < 1 → ∀ v, hitFrom c K b < v →
      (∃ u ∈ Ioo (hitFrom c K b) v, b (hitFrom c K b) < b u) ∧
        ∃ u ∈ Ioo (hitFrom c K b) v, b u < b (hitFrom c K b))
    (hFc : ∀ i, Continuous (F i)) (hF : TendstoUniformlyOn F b p (Icc 0 1)) :
    Tendsto (fun i => hitFrom c K (F i)) p (𝓝 (hitFrom c K b)) := by
  refine tendsto_order.2 ⟨fun u hu => ?_, fun v hv => ?_⟩
  · rcases lt_or_ge u c with h1 | h1
    · exact Eventually.of_forall fun i => h1.trans_le (le_hitFrom hc)
    · have hu1 : u < 1 := hu.trans_le (hitFrom_le_one _ _ _)
      have hd : Disjoint (b '' Icc c u) K := by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩
        exact notMem_of_lt_hitFrom ht.1 (ht.2.trans_lt hu)
      obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings (isCompact_Icc.image hb) hK
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hF δ hδ] with i hi
      rw [← not_le, hitFrom_le_iff hK (hFc i) hc hu1]
      rintro ⟨t, ht, h2⟩
      have h3 := hi t ⟨zero_le, ht.2.trans hu1.le⟩
      rw [dist_comm] at h3
      exact Set.disjoint_left.1 hdis (Metric.mem_thickening_iff.2 ⟨_, ⟨t, ht, rfl⟩, h3⟩)
        (Metric.self_subset_thickening hδ K h2)
  · rcases (hitFrom_le_one c K b).lt_or_eq with h1 | h1
    · obtain ⟨⟨u₁, hu₁, h2⟩, u₂, hu₂, h3⟩ := hx h1 _ (lt_min hv h1)
      have hKT := hitFrom_mem_of_lt hK hb h1
      have h4 {u : ℝ≥0} (hu : u ∈ Ioo (hitFrom c K b) (min v 1)) : u ∈ Icc (0 : ℝ≥0) 1 :=
        ⟨zero_le, (hu.2.trans_le (min_le_right _ _)).le⟩
      have h4' {u : ℝ≥0} (hu : u ∈ Ioo (hitFrom c K b) (min v 1)) : c ≤ u :=
        (le_hitFrom hc).trans hu.1.le
      filter_upwards [(hF.tendsto_at (h4 hu₁)).eventually_const_lt h2,
        (hF.tendsto_at (h4 hu₂)).eventually_lt_const h3] with i h5 h6
      rcases le_total u₁ u₂ with h7 | h7
      · obtain ⟨u, hu, -, h8⟩ := hitFrom_le_of_mem_uIcc (K := K) (hFc i) (h4' hu₁) h7 hKT
          (mem_uIcc.2 (Or.inr ⟨h6.le, h5.le⟩))
        exact (h8.trans hu.2).trans_lt (hu₂.2.trans_le (min_le_left _ _))
      · obtain ⟨u, hu, -, h8⟩ := hitFrom_le_of_mem_uIcc (K := K) (hFc i) (h4' hu₂) h7 hKT
          (mem_uIcc.2 (Or.inl ⟨h6.le, h5.le⟩))
        exact (h8.trans hu.2).trans_lt (hu₁.2.trans_le (min_le_left _ _))
    · exact Eventually.of_forall fun i => (hitFrom_le_one _ _ _).trans_lt (h1 ▸ hv)

 
theorem tendsto_hitValue (hK : IsClosed K) (hb : Continuous b) (hc : c ≤ 1)
    (hx : hitFrom c K b < 1 → ∀ v, hitFrom c K b < v →
      (∃ u ∈ Ioo (hitFrom c K b) v, b (hitFrom c K b) < b u) ∧
        ∃ u ∈ Ioo (hitFrom c K b) v, b u < b (hitFrom c K b))
    (hFc : ∀ i, Continuous (F i)) (hF : TendstoUniformlyOn F b p (Icc 0 1)) :
    Tendsto (fun i => hitValue c K (F i)) p (𝓝 (hitValue c K b)) := by
  exact hF.tendsto_comp hb.continuousWithinAt (tendsto_nhdsWithin_iff.2
    ⟨tendsto_hitFrom hK hb hc hx hFc hF,
      Eventually.of_forall fun _ => ⟨zero_le, hitFrom_le_one _ _ _⟩⟩)

end Path

section Endpoint

variable {K : Set ℝ} {c : ℝ≥0}

 
noncomputable def extendPath (w : C(I, ℝ)) (t : ℝ≥0) : ℝ := w (projIcc 0 1 zero_le_one (t : ℝ))

theorem continuous_extendPath (w : C(I, ℝ)) : Continuous (extendPath w) :=
  w.continuous.comp (continuous_projIcc.comp NNReal.continuous_coe)



noncomputable def stoppedEndpoint (c : ℝ≥0) (K : Set ℝ) (w : C(I, ℝ)) : ℝ :=
  hitValue c K (extendPath w)



theorem ae_continuousAt_stoppedEndpoint {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) (hK : IsClosed K) (hc : c ≤ 1) :
    ∀ᵐ ω ∂P, ∀ w : C(I, ℝ), (∀ t : I, w t = W (toNNReal t) ω) →
      ContinuousAt (stoppedEndpoint c K) w ∧
        stoppedEndpoint c K w = hitValue c K fun t => W t ω := by
  filter_upwards [ae_crosses_after hW (isStoppingTime_hitFrom hW hK hc)] with ω hω w hw
  have h1 {t : ℝ≥0} (ht : t ≤ 1) : extendPath w t = W t ω := by
    have ht' : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
    rw [extendPath, projIcc_of_mem zero_le_one ht', hw]
    rfl
  have h2 : hitFrom c K (extendPath w) = hitFrom c K fun t => W t ω :=
    hitFrom_congr fun t ht => h1 ht.2
  have h3 : extendPath w (hitFrom c K fun t => W t ω) = W (hitFrom c K fun t => W t ω) ω :=
    h1 (hitFrom_le_one _ _ _)
  refine ⟨?_, by rw [stoppedEndpoint, hitValue, h2, h3, hitValue]⟩
  refine tendsto_hitValue hK (continuous_extendPath w) hc (fun hT v hv => ?_)
    continuous_extendPath ?_
  · rw [h2] at hT hv
    rw [h2, h3]
    obtain ⟨⟨u, hu, h4⟩, u', hu', h5⟩ := hω _ (lt_min hv hT)
    have h6 {u : ℝ≥0} (hu : u ∈ Ioo (hitFrom c K fun t => W t ω) (min v 1)) :
        u ∈ Ioo (hitFrom c K fun t => W t ω) v ∧ u ≤ 1 :=
      ⟨⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, (hu.2.trans_le (min_le_right _ _)).le⟩
    exact ⟨⟨u, (h6 hu).1, by rwa [h1 (h6 hu).2]⟩, u', (h6 hu').1, by rwa [h1 (h6 hu').2]⟩
  · exact ((ContinuousMap.tendsto_iff_tendstoUniformly.1 (tendsto_id (x := 𝓝 w))).comp
      fun t : ℝ≥0 => projIcc 0 1 zero_le_one (t : ℝ)).tendstoUniformlyOn

end Endpoint

end CovarianceLoss.SparseBarriers
