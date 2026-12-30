import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.UniformLoss.Supremum

















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

namespace PathsWithin

section Perturbation

variable {Ω A T : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
  {Y : Ω → T → ℝ} {μ : Measure A} {X X' : A → T → ℝ} {ε δ : ℝ}

theorem isProbabilityMeasure (h : PathsWithin P Y μ X ε) : IsProbabilityMeasure μ := by
  obtain ⟨π, hπ, -, h2, -⟩ := h
  rw [← h2]
  infer_instance

 
theorem perturb (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hX : μ {a | ∃ t, δ < |X' a t - X a t|} ≤ ENNReal.ofReal δ) :
    PathsWithin P Y μ X' (ε + δ) := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  refine ⟨π, hπ, h1, h2, ?_⟩
  have h4 : π (Prod.snd ⁻¹' {a | ∃ t, δ < |X' a t - X a t|}) ≤ ENNReal.ofReal δ := by
    refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
    change π.snd _ ≤ _
    rw [h2]
    exact hX
  rw [ENNReal.ofReal_add hε hδ]
  refine (measure_mono fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add h3 h4))
  obtain ⟨t, ht⟩ := hz
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_exists, not_lt] at hcon
  have h5 := abs_sub_le (X' z.2 t) (X z.2 t) (Y z.1 t)
  linarith [hcon.1 t, hcon.2 t]

end Perturbation

section Supremum

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
  {Y : Ω → ℝ → ℝ} {μ : Measure A} {X : A → ℝ → ℝ} {ε : ℝ}

theorem real_pathSup_le (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) (c : ℝ) :
    μ.real {a | pathSup (X a) ≤ c} ≤ P.real {ω | pathSup (Y ω) ≤ c + ε} + ε := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  have hA : MeasurableSet {a | pathSup (X a) ≤ c} :=
    measurableSet_le (measurable_pathSup.comp hX) measurable_const
  have hB : MeasurableSet {ω | pathSup (Y ω) ≤ c + ε} :=
    measurableSet_le (measurable_pathSup.comp hY) measurable_const
  have h6 : π.real {z | ∃ t, ε < |X z.2 t - Y z.1 t|} ≤ ε := ENNReal.toReal_le_of_le_ofReal hε h3
  rw [← h1, ← h2, Measure.fst, Measure.snd, map_measureReal_apply measurable_snd hA,
    map_measureReal_apply measurable_fst hB]
  refine (measureReal_mono fun z hz => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl h6))
  by_cases hz' : ∃ t, ε < |X z.2 t - Y z.1 t|
  · exact Or.inr hz'
  · simp only [not_exists, not_lt] at hz'
    have h7 := abs_le.1 (abs_pathSup_sub_le hz')
    have h8 : pathSup (X z.2) ≤ c := hz
    refine Or.inl ?_
    change pathSup (Y z.1) ≤ c + ε
    linarith [h7.1]

theorem le_real_pathSup (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) (c : ℝ) :
    P.real {ω | pathSup (Y ω) ≤ c - ε} ≤ μ.real {a | pathSup (X a) ≤ c} + ε := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  have hA : MeasurableSet {a | pathSup (X a) ≤ c} :=
    measurableSet_le (measurable_pathSup.comp hX) measurable_const
  have hB : MeasurableSet {ω | pathSup (Y ω) ≤ c - ε} :=
    measurableSet_le (measurable_pathSup.comp hY) measurable_const
  have h6 : π.real {z | ∃ t, ε < |X z.2 t - Y z.1 t|} ≤ ε := ENNReal.toReal_le_of_le_ofReal hε h3
  rw [← h1, ← h2, Measure.fst, Measure.snd, map_measureReal_apply measurable_snd hA,
    map_measureReal_apply measurable_fst hB]
  refine (measureReal_mono fun z hz => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl h6))
  by_cases hz' : ∃ t, ε < |X z.2 t - Y z.1 t|
  · exact Or.inr hz'
  · simp only [not_exists, not_lt] at hz'
    have h7 := abs_le.1 (abs_pathSup_sub_le hz')
    have h8 : pathSup (Y z.1) ≤ c - ε := hz
    refine Or.inl ?_
    change pathSup (X z.2) ≤ c
    linarith [h7.2]

 
theorem lawQuantile_pathSup_le (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : p + ε ≤ P.real {ω | pathSup (Y ω) ≤ c - ε}) :
    lawQuantile (μ.map fun a => pathSup (X a)) p ≤ c := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun a => pathSup (X a) := measurable_pathSup.comp hX
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
  rw [lawQuantile_le_iff _ hp0 hp1, map_measureReal_apply hm measurableSet_Iic]
  have h1 := h.le_real_pathSup hε hX hY c
  change p ≤ μ.real {a | pathSup (X a) ≤ c}
  linarith

 
theorem lt_lawQuantile_pathSup (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : P.real {ω | pathSup (Y ω) ≤ c + ε} + ε < p) :
    c < lawQuantile (μ.map fun a => pathSup (X a)) p := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun a => pathSup (X a) := measurable_pathSup.comp hX
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
  rw [← not_le, lawQuantile_le_iff _ hp0 hp1, map_measureReal_apply hm measurableSet_Iic, not_le]
  have h1 := h.real_pathSup_le hε hX hY c
  change μ.real {a | pathSup (X a) ≤ c} < p
  linarith

end Supremum

end PathsWithin

section Coverage

variable {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ → ℝ} {μ : Measure Ω'}
  [IsProbabilityMeasure μ] {X : ℕ → Ω' → ℝ → ℝ} {κ : ℕ → Ω' → Measure A}
  {Z : ℕ → Ω' → A → ℝ → ℝ} {p : ℝ}



theorem exists_real_pathSup_eq (hY : Measurable Y)
    (hG : Continuous fun c => P.real {ω | pathSup (Y ω) ≤ c}) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c, P.real {ω | pathSup (Y ω) ≤ c} = p := by
  have hm : Measurable fun ω => pathSup (Y ω) := measurable_pathSup.comp hY
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 inferInstance
  have h1 (c : ℝ) : cdf (P.map fun ω => pathSup (Y ω)) c = P.real {ω | pathSup (Y ω) ≤ c} := by
    rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    rfl
  refine mem_range_of_exists_le_of_exists_ge hG ?_ ?_
  · obtain ⟨c, hc⟩ := ((tendsto_cdf_atBot (P.map fun ω => pathSup (Y ω))).eventually_le_const
      hp0).exists
    exact ⟨c, by rwa [h1] at hc⟩
  · obtain ⟨c, hc⟩ := ((tendsto_cdf_atTop (P.map fun ω => pathSup (Y ω))).eventually_const_le
      hp1).exists
    exact ⟨c, by rwa [h1] at hc⟩

 
theorem tendsto_measure_pathSup_le_lawQuantile (hY : Measurable Y)
    (hG : Continuous fun c => P.real {ω | pathSup (Y ω) ≤ c}) (hX : ∀ n, Measurable (X n))
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathsWithin P Y μ (X n) ε)
    (hZ : ∀ n ω, Measurable (Z n ω)) (h2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ {ω | ¬ PathsWithin P Y (κ n ω) (Z n ω) ε}) atTop (𝓝 0)) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => μ.real {ω | pathSup (X n ω) ≤
      lawQuantile ((κ n ω).map fun a => pathSup (Z n ω a)) p}) atTop (𝓝 p) := by
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ, G = fun c => P.real {ω | pathSup (Y ω) ≤ c} := ⟨_, rfl⟩
  have hG' (c : ℝ) : P.real {ω | pathSup (Y ω) ≤ c} = G c := by rw [hGd]
  rw [← hGd] at hG
  have hbad {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      μ.real {ω | ¬ PathsWithin P Y (κ n ω) (Z n ω) ε} ≤ ε := by
    filter_upwards [(h2 ε hε).eventually_le_const (ENNReal.ofReal_pos.2 hε)] with n hn
    exact ENNReal.toReal_le_of_le_ofReal hε.le hn
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt hb hp0)
    obtain ⟨c, hc⟩ := exists_real_pathSup_eq hY (hGd ▸ hG) ((le_max_right b 0).trans_lt hq1)
      (hq2.trans hp1)
    rw [hG'] at hc
    have h3 : Tendsto (fun ε => G (c + ε) + ε) (𝓝[>] 0) (𝓝 q) := by
      have h := ((hG.comp (continuous_const_add c)).add continuous_id).tendsto (0 : ℝ)
      simp only [Function.comp_def, Pi.add_apply, id, add_zero, hc] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun ε => G (c - ε) - 2 * ε) (𝓝[>] 0) (𝓝 q) := by
      have h := ((hG.comp (continuous_const.sub continuous_id)).sub
        (continuous_const.mul continuous_id)).tendsto (0 : ℝ) (f := fun ε => G (c - ε) - 2 * ε)
      simp only [sub_zero, mul_zero, hc] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h5, h6⟩, hε⟩ := ((h3.eventually_lt_const hq2).and (h4.eventually_const_lt
      ((le_max_left b 0).trans_lt hq1))).and self_mem_nhdsWithin |>.exists
    have hε' : 0 < ε := hε
    filter_upwards [h1 ε hε', hbad hε'] with n h7 h8
    have h9 := h7.le_real_pathSup hε'.le (hX n) hY c
    rw [hG'] at h9
    have h10 : μ.real {ω | pathSup (X n ω) ≤ c} ≤ μ.real {ω | pathSup (X n ω) ≤
        lawQuantile ((κ n ω).map fun a => pathSup (Z n ω a)) p} +
          μ.real {ω | ¬ PathsWithin P Y (κ n ω) (Z n ω) ε} := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hω' : PathsWithin P Y (κ n ω) (Z n ω) ε
      · refine Or.inl ((show pathSup (X n ω) ≤ c from hω).trans
          (hω'.lt_lawQuantile_pathSup hε'.le (hZ n ω) hY hp0 hp1 ?_).le)
        rwa [hG']
      · exact Or.inr hω'
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min hb hp1)
    obtain ⟨c, hc⟩ := exists_real_pathSup_eq hY (hGd ▸ hG) (hp0.trans hq1)
      (hq2.trans_le (min_le_right b 1))
    rw [hG'] at hc
    have h3 : Tendsto (fun ε => G (c + ε) + 2 * ε) (𝓝[>] 0) (𝓝 q) := by
      have h := ((hG.comp (continuous_const.add continuous_id)).add
        (continuous_const.mul continuous_id)).tendsto (0 : ℝ) (f := fun ε => G (c + ε) + 2 * ε)
      simp only [add_zero, mul_zero, hc] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun ε => G (c - ε) - ε) (𝓝[>] 0) (𝓝 q) := by
      have h := ((hG.comp (continuous_const.sub continuous_id)).sub continuous_id).tendsto (0 : ℝ)
        (f := fun ε => G (c - ε) - ε)
      simp only [sub_zero, hc] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h5, h6⟩, hε⟩ := ((h3.eventually_lt_const (hq2.trans_le (min_le_left b 1))).and
      (h4.eventually_const_lt hq1)).and self_mem_nhdsWithin |>.exists
    have hε' : 0 < ε := hε
    filter_upwards [h1 ε hε', hbad hε'] with n h7 h8
    have h9 := h7.real_pathSup_le hε'.le (hX n) hY c
    rw [hG'] at h9
    have h10 : μ.real {ω | pathSup (X n ω) ≤
        lawQuantile ((κ n ω).map fun a => pathSup (Z n ω a)) p} ≤ μ.real {ω | pathSup (X n ω) ≤ c} +
          μ.real {ω | ¬ PathsWithin P Y (κ n ω) (Z n ω) ε} := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hω' : PathsWithin P Y (κ n ω) (Z n ω) ε
      · refine Or.inl ((show pathSup (X n ω) ≤ _ from hω).trans
          (hω'.lawQuantile_pathSup_le hε'.le (hZ n ω) hY hp0 hp1 ?_))
        rw [hG']
        linarith
      · exact Or.inr hω'
    linarith

end Coverage

end CovarianceLoss.UniformLoss
