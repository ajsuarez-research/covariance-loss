import CovarianceLoss.GaussianInterval.CouplingGlue
import CovarianceLoss.GaussianInterval.UniformBridgeLimit
import CovarianceLoss.JointPath.Coupling
import CovarianceLoss.TransportSymmetry














namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology unitInterval

attribute [local instance] probabilityMeasure_standardBorel JointPath.law_nonempty

section Transport

variable {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]



theorem exists_coupling_dist_le {μ ν : Measure E} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (h : wassersteinTwo μ ν < ENNReal.ofReal (δ * η)) :
    ∃ γ : Measure (E × E), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      γ {z | δ < dist z.1 z.2} ≤ ENNReal.ofReal (η ^ 2) := by
  have h1 : quadraticTransportSq μ ν < ENNReal.ofReal ((δ * η) ^ 2) := by
    rw [← wassersteinTwo_sq_eq_quadraticTransportSq, ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.pow_lt_pow_left two_ne_zero h
  simp only [quadraticTransportSq, iInf_lt_iff] at h1
  obtain ⟨γ, hγ, h2, h3, h4⟩ := h1
  refine ⟨γ, hγ, h2, h3, ?_⟩
  have h5 : {z : E × E | δ < dist z.1 z.2} ⊆
      {z | ENNReal.ofReal (δ ^ 2) ≤ edist z.1 z.2 ^ 2} := fun z hz => by
    change ENNReal.ofReal (δ ^ 2) ≤ edist z.1 z.2 ^ 2
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le (le_of_lt hz) 2)
  calc γ {z | δ < dist z.1 z.2} ≤ γ {z | ENNReal.ofReal (δ ^ 2) ≤ edist z.1 z.2 ^ 2} :=
        measure_mono h5
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ 2 ∂γ) / ENNReal.ofReal (δ ^ 2) :=
        meas_ge_le_lintegral_div (by fun_prop) (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((δ * η) ^ 2) / ENNReal.ofReal (δ ^ 2) := by gcongr
    _ = ENNReal.ofReal (η ^ 2) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

end Transport

section Marginals

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {π : Measure (A × B)}



theorem measure_preimage_fst_le {P : Measure A} (h : π.fst = P) (S : Set A) :
    π (Prod.fst ⁻¹' S) ≤ P S := by
  rw [← h]
  exact Measure.le_map_apply measurable_fst.aemeasurable S

 
theorem measure_preimage_snd_le {P : Measure B} (h : π.snd = P) (S : Set B) :
    π (Prod.snd ⁻¹' S) ≤ P S := by
  rw [← h]
  exact Measure.le_map_apply measurable_snd.aemeasurable S

end Marginals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}

 
theorem eventually_uniform_coupling (hβ : IsBridge β P) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs1 : Tendsto s atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ π : Measure (Ω × ProbabilityMeasure I), IsProbabilityMeasure π ∧
      π.fst = P ∧ π.snd = stickLaw (s n) (hs n) (volume : Measure I) ∧
        π {z | ∃ t, ε < |scaledPath (s n) z.2 t - β t z.1|} ≤ ENNReal.ofReal ε := by
  have := hβ.isProbabilityMeasure
  set δ : ℝ := min 1 (ε / 4)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, 4000 * (1 / ((K : ℝ) + 1)) / δ ^ 4 ≤ ε / 8 ∧
      P {ω | ∃ t, δ < |β t ω - β (gridPoint (K + 1) (blockIndex (K + 1) t)) ω|} ≤
        ENNReal.ofReal (ε / 4) := by
    have h1 : Tendsto (fun K : ℕ => 4000 * (1 / ((K : ℝ) + 1)) / δ ^ 4) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4000 |>.div_const
        (δ ^ 4)
    have h2 := tendsto_measure_bridge_oscillation hβ hδ
    exact ((h1.eventually_le_const (by positivity)).and
      (h2.eventually_le_const (ENNReal.ofReal_pos.2 (by positivity)))).exists
  let τ : Fin (K + 1) → I := fun j => gridPoint (K + 1) j
  have hη : 0 < √(ε / 4) := Real.sqrt_pos.2 (by positivity)
  have hW := (tendsto_wassersteinTwo_bridgeVector τ hβ hs hs1).eventually_lt_const
    (ENNReal.ofReal_pos.2 (by positivity : 0 < δ * √(ε / 4)))
  have hm1 : Tendsto (fun n : ℕ => 4000 * (1 / s n) / δ ^ 4) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hs1).const_mul 4000).div_const (δ ^ 4)
  filter_upwards [hW, hm1.eventually_le_const (by positivity : 0 < ε / 8),
    hs1.eventually_ge_atTop 1] with n hWn hmn hsn
  let V : ProbabilityMeasure I → EuclideanSpace ℝ (Fin (K + 1)) := fun D =>
    WithLp.toLp 2 fun j => scaledPath (s n) D (τ j)
  have hV : Measurable V := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_scaledPath (s n) (τ j))
  have hG : Measurable (bridgeVector τ β) := measurable_bridgeVector τ hβ
  have hcomm : wassersteinTwo (P.map (bridgeVector τ β))
      ((stickLaw (s n) (hs n) (volume : Measure I)).map V) < ENNReal.ofReal (δ * √(ε / 4)) := by
    rw [wassersteinTwo, quadraticTransportSq_comm]
    exact hWn
  obtain ⟨γ, hγ, h1, h2, h3⟩ := exists_coupling_dist_le hδ hη hcomm
  rw [Real.sq_sqrt (by positivity)] at h3
  obtain ⟨π, hπ, hπ1, hπ2, hπ3⟩ := exists_lifted_coupling P
    (stickLaw (s n) (hs n) (volume : Measure I)) hG hV γ h1 h2
  refine ⟨π, hπ, hπ1, hπ2, ?_⟩
  let A : Set Ω := {ω | ∃ t, δ < |β t ω - β (gridPoint (K + 1) (blockIndex (K + 1) t)) ω|}
  let B : Set (ProbabilityMeasure I) := {D | ∃ t, 2 * δ <
    |scaledPath (s n) D t - scaledPath (s n) D (gridPoint (K + 1) (blockIndex (K + 1) t))|}
  let C : Set (EuclideanSpace ℝ (Fin (K + 1)) × EuclideanSpace ℝ (Fin (K + 1))) :=
    {p | δ < dist p.1 p.2}
  let g : Ω × ProbabilityMeasure I → EuclideanSpace ℝ (Fin (K + 1)) ×
    EuclideanSpace ℝ (Fin (K + 1)) := fun z => (bridgeVector τ β z.1, V z.2)
  have hg : Measurable g := (hG.comp measurable_fst).prodMk (hV.comp measurable_snd)
  have hsub : {z : Ω × ProbabilityMeasure I | ∃ t, ε < |scaledPath (s n) z.2 t - β t z.1|} ⊆
      Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B ∪ g ⁻¹' C := by
    rintro z ⟨t, ht⟩
    by_contra hz
    simp only [mem_union, not_or] at hz
    obtain ⟨⟨hA, hB⟩, hC⟩ := hz
    have h4 : |β t z.1 - β (gridPoint (K + 1) (blockIndex (K + 1) t)) z.1| ≤ δ :=
      not_lt.1 fun h => hA ⟨t, h⟩
    have h5 : |scaledPath (s n) z.2 t -
        scaledPath (s n) z.2 (gridPoint (K + 1) (blockIndex (K + 1) t))| ≤ 2 * δ :=
      not_lt.1 fun h => hB ⟨t, h⟩
    have h6 : |β (gridPoint (K + 1) (blockIndex (K + 1) t)) z.1 -
        scaledPath (s n) z.2 (gridPoint (K + 1) (blockIndex (K + 1) t))| ≤ δ := by
      have h7 : dist (bridgeVector τ β z.1) (V z.2) ≤ δ := not_lt.1 hC
      rw [dist_eq_norm] at h7
      exact (PiLp.norm_apply_le (bridgeVector τ β z.1 - V z.2)
        ⟨blockIndex (K + 1) t, blockIndex_succ_lt K t⟩).trans h7
    rw [abs_le] at h4 h5 h6
    refine absurd ht (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
    · linarith
    · linarith
  have hBle : stickLaw (s n) (hs n) (volume : Measure I) B ≤ ENNReal.ofReal (ε / 4) := by
    refine (stickLaw_oscillation_le hsn hδ hδ1 K.succ_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 : 4000 * (1 / ((K + 1 : ℕ) : ℝ) + 1 / s n) / δ ^ 4 =
        4000 * (1 / ((K : ℝ) + 1)) / δ ^ 4 + 4000 * (1 / s n) / δ ^ 4 := by
      push_cast
      ring
    rw [h7]
    linarith
  calc π _ ≤ π (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B ∪ g ⁻¹' C) := measure_mono hsub
    _ ≤ π (Prod.fst ⁻¹' A) + π (Prod.snd ⁻¹' B) + π (g ⁻¹' C) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
        refine add_le_add (add_le_add ((measure_preimage_fst_le hπ1 A).trans hK2)
          ((measure_preimage_snd_le hπ2 B).trans hBle)) ?_
        refine (Measure.le_map_apply hg.aemeasurable C).trans ?_
        rw [hπ3]
        exact h3
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)





theorem exists_uniform_coupling (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∃ π : Measure (Ω × ProbabilityMeasure I), IsProbabilityMeasure π ∧ π.fst = P ∧
        π.snd = stickLaw s hs (volume : Measure I) ∧
          π {z | ∃ t, ε < |scaledPath s z.2 t - β t z.1|} ≤ ENNReal.ofReal ε := by
  by_contra hcon
  push Not at hcon
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  choose s hs hss hbad using fun n : ℕ => hcon ((n : ℝ) + 1) (hpos n)
  have hs1 : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun n => (by linarith : (n : ℝ) ≤ n + 1).trans (hss n)) tendsto_natCast_atTop_atTop
  obtain ⟨n, π, h1, h2, h3, h4⟩ := (eventually_uniform_coupling hβ hs hs1 hε).exists
  exact absurd h4 (not_le.2 (hbad n π h1 h2 h3))

end CovarianceLoss.DistributionLimit
