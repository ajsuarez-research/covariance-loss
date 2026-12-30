import CovarianceLoss.DistributionLimit.BridgeLevels
import CovarianceLoss.DistributionLimit.UniformCoupling



















namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.TransportRegion
open scoped ENNReal Topology unitInterval

universe u v

attribute [local instance] probabilityMeasure_standardBorel JointPath.law_nonempty

section Measurability

variable {A : Type*} [MeasurableSpace A]

 
theorem measurableSet_exists_lt {h : A → ℝ → ℝ} (hm : ∀ t, Measurable fun a => h a t)
    (hc : ∀ a t, Tendsto (h a) (𝓝[>] t) (𝓝 (h a t))) (ε : ℝ) :
    MeasurableSet {a | ∃ t, ε < h a t} := by
  have h1 : {a | ∃ t, ε < h a t} = ⋃ r : ℚ, {a | ε < h a r} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨r, hr⟩ => ⟨r, hr⟩⟩
    obtain ⟨u, hu, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1
      ((hc a t).eventually_const_lt ht)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (mem_Ioi.1 hu)
    exact ⟨r, h2 ⟨hr1, hr2⟩⟩
  rw [h1]
  exact .iUnion fun r => measurableSet_lt measurable_const (hm r)



theorem measurableSet_exists_mem_lt {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (S : Set X) {h : X → A → ℝ} (hm : ∀ p, Measurable (h p))
    (hc : ∀ a, Continuous fun p => h p a) (ε : ℝ) :
    MeasurableSet {a | ∃ p ∈ S, ε < h p a} := by
  obtain ⟨T, hT, hTS, hST⟩ := TopologicalSpace.exists_countable_dense_subset S
  have h1 : {a | ∃ p ∈ S, ε < h p a} = ⋃ p ∈ T, {a | ε < h p a} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun ⟨p, hp, h2⟩ => ?_, fun ⟨p, hp, h2⟩ => ⟨p, hTS hp, h2⟩⟩
    obtain ⟨r, hr1, hr2⟩ := mem_closure_iff.1 (hST hp) {p | ε < h p a}
      (isOpen_lt continuous_const (hc a)) h2
    exact ⟨r, hr2, hr1⟩
  rw [h1]
  exact .biUnion hT fun p _ => measurableSet_lt measurable_const (hm p)

end Measurability

section Matching

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

 
theorem exists_coupling_eq (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure B)
    [IsProbabilityMeasure P] {Y : A → E} {Z : B → E} (hY : Measurable Y) (hZ : Measurable Z)
    (h : μ.map Y = P.map Z) :
    ∃ π : Measure (A × B), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = P ∧
      ∀ᵐ z ∂π, Y z.1 = Z z.2 := by
  have hd : Measurable fun e : E => (e, e) := measurable_id.prodMk measurable_id
  have hYp : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hγ : IsProbabilityMeasure ((μ.map Y).map fun e => (e, e)) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  obtain ⟨π, hπ, h1, h2, h3⟩ := exists_lifted_coupling μ P hY hZ ((μ.map Y).map fun e => (e, e))
    (by rw [Measure.fst, Measure.map_map measurable_fst hd]; exact Measure.map_id)
    (by rw [Measure.snd, Measure.map_map measurable_snd hd, ← h]; exact Measure.map_id)
  refine ⟨π, hπ, h1, h2, ?_⟩
  have hYZ : Measurable fun z : A × B => (Y z.1, Z z.2) := by fun_prop
  refine ae_of_ae_map (f := fun z : A × B => (Y z.1, Z z.2)) (p := fun p : E × E => p.1 = p.2)
    hYZ.aemeasurable ?_
  rw [h3]
  exact (ae_map_iff hd.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
    (ae_of_all _ fun _ => rfl)

end Matching

section Modulus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}



def modulusEvent (β : I → Ω → ℝ) (ε δ : ℝ) : Set Ω :=
  {ω | ∃ p ∈ {p : I × I × ℝ | |p.2.2 - 1| ≤ δ ∧ |(p.1 : ℝ) - p.2.1| ≤ δ},
    ε < |p.2.2 * β p.1 ω - β p.2.1 ω|}

theorem measurableSet_modulusEvent (hβ : IsBridge β P) (ε δ : ℝ) :
    MeasurableSet (modulusEvent β ε δ) := by
  refine measurableSet_exists_mem_lt (X := I × I × ℝ)
    {p | |p.2.2 - 1| ≤ δ ∧ |(p.1 : ℝ) - p.2.1| ≤ δ}
    (h := fun p ω => |p.2.2 * β p.1 ω - β p.2.1 ω|) (fun p => ?_) (fun ω => ?_) ε
  · exact (((hβ.measurable p.1).const_mul p.2.2).sub (hβ.measurable p.2.1)).norm
  · have h1 : Continuous fun p : I × I × ℝ => β p.1 ω := (hβ.continuous ω).comp continuous_fst
    have h2 : Continuous fun p : I × I × ℝ => β p.2.1 ω :=
      (hβ.continuous ω).comp (continuous_fst.comp continuous_snd)
    exact (((continuous_snd.comp continuous_snd).mul h1).sub h2).abs

 
theorem exists_measure_modulusEvent_le (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) {p : ℝ}
    (hp : 0 < p) : ∃ δ : ℝ, 0 < δ ∧ P (modulusEvent β ε δ) ≤ ENNReal.ofReal p := by
  have := hβ.isProbabilityMeasure
  have hanti : Antitone fun n : ℕ => modulusEvent β ε (1 / ((n : ℝ) + 1)) := by
    rintro m n hmn ω ⟨q, ⟨h1, h2⟩, h3⟩
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    exact ⟨q, ⟨h1.trans h4, h2.trans h4⟩, h3⟩
  have hempty : ⋂ n : ℕ, modulusEvent β ε (1 / ((n : ℝ) + 1)) = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨δ, hδ, h1⟩ := exists_bridge_modulus hβ ω hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, ⟨h2, h3⟩, h4⟩ := mem_iInter.1 hω n
    exact absurd h4 (not_lt.2 (h1 _ _ _ (h2.trans hn.le) (h3.trans hn.le)))
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n : ℕ => (measurableSet_modulusEvent hβ ε (1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (ENNReal.ofReal_pos.2 hp)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

end Modulus

section Levels

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}

 
theorem tendsto_featureLevel_nhdsGT {E : Type u} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (q : Measure E) [IsProbabilityMeasure q] (t : ℝ) :
    Tendsto (featureLevel q f) (𝓝[>] t) (𝓝 (featureLevel q f t)) :=
  tendsto_subtype_rng.2 (tendsto_real_le_nhdsGT hf q t)






theorem exists_level_coupling (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (q : Measure E)
        [IsProbabilityMeasure q] (f : E → ℝ), Measurable f →
          ∃ π : Measure (Ω × ProbabilityMeasure E), IsProbabilityMeasure π ∧ π.fst = P ∧
            π.snd = stickLaw s hs q ∧
              π {z | ∃ t, ε < |levelPath s q f z.2 t - β (featureLevel q f t) z.1|} ≤
                ENNReal.ofReal ε := by
  obtain ⟨s₀, hs₀, h0⟩ := exists_uniform_coupling hβ hε
  refine ⟨s₀, hs₀, fun s hs hss E _ _ q _ f hf => ?_⟩
  obtain ⟨π₀, hπ₀, h1, h2, h3⟩ := h0 s hs hss
  have : Nonempty E := nonempty_of_isProbabilityMeasure q
  obtain ⟨ν, hν⟩ : ∃ ν, q.map f = ν := ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := by
    rw [← hν]
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hQ := measurable_intervalQuantile ν
  let Y : Ω × ProbabilityMeasure I → ProbabilityMeasure ℝ := fun z => pushProbability hQ z.2
  let Z : ProbabilityMeasure E → ProbabilityMeasure ℝ := pushProbability hf
  have hY : Measurable Y := (measurable_pushProbability hQ).comp measurable_snd
  have hZ : Measurable Z := measurable_pushProbability hf
  have hYl : π₀.map Y = stickLaw s hs ν := by
    have h4 : π₀.map Y = (π₀.map Prod.snd).map (pushProbability hQ) :=
      (Measure.map_map (measurable_pushProbability hQ) measurable_snd).symm
    rw [h4, show π₀.map Prod.snd = stickLaw s hs (volume : Measure I) from h2]
    exact stickLaw_push hs hQ volume ν (map_intervalQuantile ν)
  have hZl : (stickLaw s hs q).map Z = stickLaw s hs ν := stickLaw_push hs hf q ν hν
  obtain ⟨π₁, hπ₁, h5, h6, h8⟩ := exists_coupling_eq π₀ (stickLaw s hs q) hY hZ
    (hYl.trans hZl.symm)
  let p : ProbabilityMeasure I → Prop := fun D => ∀ᵐ u ∂(D : Measure I), u ∈ Ioo (0 : I) 1
  have hp0 : ∀ᵐ D ∂(π₀.map Prod.snd), p D := by
    rw [show π₀.map Prod.snd = stickLaw s hs (volume : Measure I) from h2]
    exact ae_stickLaw_ae hs volume ae_uniform_mem_Ioo
  have hp1 : ∀ᵐ w ∂(π₁.map Prod.fst), p w.2 := by
    rw [show π₁.map Prod.fst = π₀ from h5]
    exact ae_of_ae_map measurable_snd.aemeasurable hp0
  have h9 : ∀ᵐ z ∂π₁, p z.1.2 := ae_of_ae_map measurable_fst.aemeasurable hp1
  have h11 : ∀ᵐ z ∂π₁, ∀ t, levelPath s q f z.2 t = scaledPath s z.1.2 (featureLevel q f t) := by
    filter_upwards [h8, h9] with z hz1 hz2 t
    have h12 : ((z.2 : Measure E).map f) = ((z.1.2 : Measure I).map (intervalQuantile ν)) :=
      congrArg Subtype.val hz1.symm
    have h13 : (z.2 : Measure E).real {x | f x ≤ t} =
        (z.1.2 : Measure I).real (Icc 0 (featureLevel q f t)) := by
      calc (z.2 : Measure E).real {x | f x ≤ t} = ((z.2 : Measure E).map f).real (Iic t) :=
            (map_measureReal_apply hf measurableSet_Iic).symm
        _ = (z.1.2 : Measure I).real (intervalQuantile ν ⁻¹' Iic t) := by
            rw [h12, map_measureReal_apply hQ measurableSet_Iic]
        _ = _ := by
            rw [← level_map q hf ν hν]
            refine measureReal_congr ?_
            filter_upwards [hz2] with u hu
            have h : intervalQuantile ν u ≤ t ↔ 0 ≤ u ∧ u ≤ level ν t :=
              (intervalQuantile_le_iff ν hu t).trans ⟨fun h => ⟨u.2.1, h⟩, fun h => h.2⟩
            exact h
    rw [levelPath, h13, scaledPath]
    rfl
  let g : (Ω × ProbabilityMeasure I) × ProbabilityMeasure E → Ω × ProbabilityMeasure E :=
    fun z => (z.1.1, z.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hT : MeasurableSet {z : Ω × ProbabilityMeasure E |
      ∃ t, ε < |levelPath s q f z.2 t - β (featureLevel q f t) z.1|} := by
    refine measurableSet_exists_lt (fun t => ?_) (fun z t => ?_) ε
    · exact (((measurable_pi_iff.1 (measurable_levelPath hf s q) t).comp measurable_snd).sub
        ((hβ.measurable (featureLevel q f t)).comp measurable_fst)).norm
    · exact ((((tendsto_real_le_nhdsGT hf _ t).sub (tendsto_real_le_nhdsGT hf q t)).const_mul
        √s).sub (((hβ.continuous z.1).tendsto _).comp (tendsto_featureLevel_nhdsGT hf q t))).abs
  refine ⟨π₁.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, ?_,
    ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hg, ← h1, ← h5, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.snd, Measure.map_map measurable_snd hg, ← h6]
    rfl
  · rw [Measure.map_apply hg hT]
    calc π₁ (g ⁻¹' {z | ∃ t, ε < |levelPath s q f z.2 t - β (featureLevel q f t) z.1|})
        ≤ π₁ (Prod.fst ⁻¹' {w | ∃ t, ε < |scaledPath s w.2 t - β t w.1|}) := by
          refine measure_mono_ae ?_
          filter_upwards [h11] with z hz
          rintro ⟨t, ht⟩
          refine ⟨featureLevel q f t, ?_⟩
          rw [← hz t]
          exact ht
      _ ≤ π₀ {w | ∃ t, ε < |scaledPath s w.2 t - β t w.1|} := measure_preimage_fst_le h5 _
      _ ≤ ENNReal.ofReal ε := h3







theorem exists_level_coupling_of_close (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ δ : ℝ, 0 < s₀ ∧ 0 < δ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (q : Measure E)
        [IsProbabilityMeasure q] (f : E → ℝ), Measurable f →
          ∃ π : Measure (Ω × ProbabilityMeasure E), IsProbabilityMeasure π ∧ π.fst = P ∧
            π.snd = stickLaw s hs q ∧
              ∀ F : ℝ → I, (∀ t, |q.real {x | f x ≤ t} - F t| ≤ δ) →
              ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 1 - δ ≤ c → ∀ d : ℝ → ℝ, (∀ t, |d t| ≤ δ) →
                π {z | ∃ t, ε < |c * levelPath s q f z.2 t + d t - β (F t) z.1|} ≤
                  ENNReal.ofReal ε := by
  obtain ⟨s₀, hs₀, h1⟩ := exists_level_coupling.{u, v} hβ (by positivity : 0 < ε / 3)
  obtain ⟨δ, hδ, h2⟩ := exists_measure_modulusEvent_le hβ (by positivity : 0 < ε / 3)
    (by positivity : 0 < ε / 3)
  refine ⟨s₀, min δ (ε / 3), hs₀, lt_min hδ (by positivity), fun s hs hss E _ _ q _ f hf => ?_⟩
  obtain ⟨π, hπ, h3, h4, h5⟩ := h1 s hs hss q f hf
  refine ⟨π, hπ, h3, h4, fun F hF c hc0 hc1 hcδ d hd => ?_⟩
  have hsub : {z : Ω × ProbabilityMeasure E |
      ∃ t, ε < |c * levelPath s q f z.2 t + d t - β (F t) z.1|} ⊆
        {z | ∃ t, ε / 3 < |levelPath s q f z.2 t - β (featureLevel q f t) z.1|} ∪
          Prod.fst ⁻¹' modulusEvent β (ε / 3) δ := by
    rintro z ⟨t, ht⟩
    by_contra hz
    simp only [mem_union, not_or] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have h6 : |levelPath s q f z.2 t - β (featureLevel q f t) z.1| ≤ ε / 3 :=
      not_lt.1 fun h => hz1 ⟨t, h⟩
    have h7 : |c * β (featureLevel q f t) z.1 - β (F t) z.1| ≤ ε / 3 :=
      not_lt.1 fun h => hz2 ⟨(featureLevel q f t, F t, c),
        ⟨abs_le.2 ⟨by linarith [min_le_left δ (ε / 3)], by linarith⟩,
          (hF t).trans (min_le_left _ _)⟩, h⟩
    have h8 : |c * (levelPath s q f z.2 t - β (featureLevel q f t) z.1)| ≤ ε / 3 := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h6
    have h9 := (hd t).trans (min_le_right _ _)
    rw [abs_le] at h7 h8 h9
    refine absurd ht (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
    · linarith
    · linarith
  calc π _ ≤ π ({z | ∃ t, ε / 3 < |levelPath s q f z.2 t - β (featureLevel q f t) z.1|} ∪
          Prod.fst ⁻¹' modulusEvent β (ε / 3) δ) := measure_mono hsub
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        (measure_union_le _ _).trans (add_le_add h5 ((measure_preimage_fst_le h3 _).trans h2))
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Levels

end CovarianceLoss.DistributionLimit
