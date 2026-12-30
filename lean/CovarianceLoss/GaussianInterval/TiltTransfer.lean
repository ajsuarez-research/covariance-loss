import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Layercake











namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

 
theorem lintegral_le_liminf_of_isOpen_superlevel {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} {ρs : ℕ → Measure E} {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ t : ℝ, 0 < t → ρ {x | t < f x} ≤ liminf (fun k => ρs k {x | t < f x}) atTop) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ρ ≤
      liminf (fun k => ∫⁻ x, ENNReal.ofReal (f x) ∂(ρs k)) atTop := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf0) hf.aemeasurable]
  calc ∫⁻ t in Ioi (0 : ℝ), ρ {x | t < f x}
      ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun k => ρs k {x | t < f x}) atTop :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => h t ht
    _ ≤ liminf (fun k => ∫⁻ t in Ioi (0 : ℝ), ρs k {x | t < f x}) atTop :=
        lintegral_liminf_le fun k => Antitone.measurable fun s t hst =>
          measure_mono fun x hx => lt_of_le_of_lt hst hx

section Tilt

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)]
  {P : ∀ k, Measure (𝒳 k)} [∀ k, IsProbabilityMeasure (P k)] {X : ∀ k, 𝒳 k → E}
  {ρ : ProbabilityMeasure E} {w : E → ℝ} {L : ∀ k, 𝒳 k → ℝ}

 
theorem lintegral_tilt_le_liminf (hX : ∀ k, Measurable (X k))
    (hlim : Tendsto (fun k => ((P k).map (X k)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hL : ∀ k, Measurable (L k))
    (hLw : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L k x + ε ≤ w (X k x)}) atTop (𝓝 0))
    {G : Set E} (hG : IsOpen G) :
    ∫⁻ z in G, ENNReal.ofReal (w z) ∂(ρ : Measure E) ≤
      liminf (fun k => ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k)) atTop := by
  have htrunc : ∀ K : ℕ, ∫⁻ z in G, ENNReal.ofReal (min (w z) K) ∂(ρ : Measure E) ≤
      liminf (fun k => ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k)) atTop := by
    intro K
    have hfm : Measurable (G.indicator fun z => min (w z) (K : ℝ)) :=
      (hw.measurable.min measurable_const).indicator hG.measurableSet
    have hf0 : ∀ z, 0 ≤ G.indicator (fun z => min (w z) (K : ℝ)) z := fun z =>
      indicator_nonneg (fun z _ => le_min (hw0 z) (by positivity)) z
    have hopen : ∀ t : ℝ, 0 < t → IsOpen {z | t < G.indicator (fun z => min (w z) (K : ℝ)) z} := by
      intro t ht
      have hset : {z | t < G.indicator (fun z => min (w z) (K : ℝ)) z} =
          G ∩ {z | t < min (w z) (K : ℝ)} := by
        ext z
        by_cases hz : z ∈ G
        · simp [hz]
        · simp [hz, ht.le]
      rw [hset]
      exact hG.inter (isOpen_lt continuous_const (hw.min continuous_const))
    have h1 := lintegral_le_liminf_of_isOpen_superlevel (ρ := (ρ : Measure E))
      (ρs := fun k => (P k).map (X k)) hfm hf0
      fun t ht => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hopen t ht)
    have hind : ∀ (m : Measure E), ∫⁻ z, ENNReal.ofReal
        (G.indicator (fun z => min (w z) (K : ℝ)) z) ∂m =
        ∫⁻ z in G, ENNReal.ofReal (min (w z) K) ∂m := by
      intro m
      rw [← lintegral_indicator hG.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ G <;> simp [hz]
    simp only [hind] at h1
    refine h1.trans ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    have hbad : ∀ᶠ k in atTop, (K : ℝ≥0∞) * P k {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)} ≤
        ENNReal.ofReal ((ε : ℝ) / 2) := by
      have h2 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) (hLw _ hε2) (Or.inr (by simp))
      rw [mul_zero] at h2
      exact ENNReal.tendsto_nhds_zero.mp h2 _ (by simpa using hε)
    have hstep : ∀ᶠ k in atTop, ∫⁻ z in G, ENNReal.ofReal (min (w z) K) ∂((P k).map (X k)) ≤
        ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k) + ε := by
      filter_upwards [hbad] with k hk
      have hmX : Measurable fun z => ENNReal.ofReal (min (w z) K) :=
        (hw.measurable.min measurable_const).ennreal_ofReal
      have hBm : MeasurableSet {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)} :=
        measurableSet_le ((hL k).add_const _) (hw.measurable.comp (hX k))
      have hpt : ∀ x, ENNReal.ofReal (min (w (X k x)) K) ≤ ENNReal.ofReal (L k x) +
          (ENNReal.ofReal ((ε : ℝ) / 2) +
            {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)}.indicator (fun _ => (K : ℝ≥0∞)) x) := by
        intro x
        by_cases hx : L k x + (ε : ℝ) / 2 ≤ w (X k x)
        · have hx' : x ∈ {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)} := hx
          rw [indicator_of_mem hx']
          calc ENNReal.ofReal (min (w (X k x)) K) ≤ ENNReal.ofReal K :=
                ENNReal.ofReal_le_ofReal (min_le_right _ _)
            _ = K := ENNReal.ofReal_natCast K
            _ ≤ _ := le_add_left (le_add_left le_rfl)
        · have hx' : x ∉ {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)} := hx
          rw [indicator_of_notMem hx', add_zero]
          refine (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (not_le.mp hx).le)).trans ?_
          exact ENNReal.ofReal_add_le
      rw [setLIntegral_map hG.measurableSet hmX (hX k)]
      calc ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (min (w (X k x)) K) ∂(P k)
          ≤ ∫⁻ x in X k ⁻¹' G, (ENNReal.ofReal (L k x) + (ENNReal.ofReal ((ε : ℝ) / 2) +
              {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)}.indicator (fun _ => (K : ℝ≥0∞)) x)) ∂(P k) :=
            lintegral_mono hpt
        _ = ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k) +
              ∫⁻ x in X k ⁻¹' G, (ENNReal.ofReal ((ε : ℝ) / 2) +
              {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)}.indicator (fun _ => (K : ℝ≥0∞)) x) ∂(P k) :=
            lintegral_add_left (hL k).ennreal_ofReal _
        _ ≤ ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k) +
              ∫⁻ x, (ENNReal.ofReal ((ε : ℝ) / 2) +
              {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)}.indicator (fun _ => (K : ℝ≥0∞)) x) ∂(P k) :=
            add_le_add le_rfl (setLIntegral_le_lintegral _ _)
        _ = ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k) + (ENNReal.ofReal ((ε : ℝ) / 2) +
              K * P k {x | L k x + (ε : ℝ) / 2 ≤ w (X k x)}) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_const hBm]
        _ ≤ ∫⁻ x in X k ⁻¹' G, ENNReal.ofReal (L k x) ∂(P k) + ε := by
            refine add_le_add le_rfl ((add_le_add le_rfl hk).trans ?_)
            rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]
    refine (liminf_le_liminf hstep).trans ?_
    rw [liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  have hsup : ∫⁻ z in G, ENNReal.ofReal (w z) ∂(ρ : Measure E) =
      ⨆ K : ℕ, ∫⁻ z in G, ENNReal.ofReal (min (w z) K) ∂(ρ : Measure E) := by
    rw [← lintegral_iSup (fun K => (hw.measurable.min measurable_const).ennreal_ofReal)
      fun a b hab z => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab))]
    refine lintegral_congr fun z => le_antisymm ?_ (iSup_le fun K =>
      ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨K, hK⟩ := exists_nat_ge (w z)
    exact le_iSup_of_le K (by rw [min_eq_left hK])
  rw [hsup]
  exact iSup_le htrunc

 
theorem limsup_lintegral_tilt_le (hX : ∀ k, Measurable (X k))
    (hlim : Tendsto (fun k => ((P k).map (X k)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∫⁻ z, ENNReal.ofReal (w z) ∂(ρ : Measure E) = 1) (hL : ∀ k, Measurable (L k))
    (hmass : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L k x) ∂(P k) ≤ 1)
    (hLw : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L k x + ε ≤ w (X k x)}) atTop (𝓝 0))
    {F : Set E} (hF : IsClosed F) :
    limsup (fun k => ∫⁻ x in X k ⁻¹' F, ENNReal.ofReal (L k x) ∂(P k)) atTop ≤
      ∫⁻ z in F, ENNReal.ofReal (w z) ∂(ρ : Measure E) := by
  have hopen := lintegral_tilt_le_liminf hX hlim hw hw0 hL hLw hF.isOpen_compl
  have hle : ∀ᶠ k in atTop, ∫⁻ x in X k ⁻¹' F, ENNReal.ofReal (L k x) ∂(P k) ≤
      1 - ∫⁻ x in X k ⁻¹' Fᶜ, ENNReal.ofReal (L k x) ∂(P k) := by
    filter_upwards [hmass] with k hk
    have hsplit := lintegral_add_compl (μ := P k) (fun x => ENNReal.ofReal (L k x))
      ((hX k) hF.measurableSet)
    rw [← preimage_compl] at hsplit
    have hfin : ∫⁻ x in X k ⁻¹' Fᶜ, ENNReal.ofReal (L k x) ∂(P k) ≠ ∞ :=
      ((setLIntegral_le_lintegral _ _).trans hk).trans_lt ENNReal.one_lt_top |>.ne
    exact ENNReal.le_sub_of_add_le_right hfin (hsplit.trans_le hk)
  have hρ : ∫⁻ z in F, ENNReal.ofReal (w z) ∂(ρ : Measure E) =
      1 - ∫⁻ z in Fᶜ, ENNReal.ofReal (w z) ∂(ρ : Measure E) := by
    have hsplit := lintegral_add_compl (μ := (ρ : Measure E)) (fun z => ENNReal.ofReal (w z))
      hF.measurableSet
    rw [hw1] at hsplit
    have hfin : ∫⁻ z in Fᶜ, ENNReal.ofReal (w z) ∂(ρ : Measure E) ≠ ∞ :=
      ((setLIntegral_le_lintegral _ _).trans hw1.le).trans_lt ENNReal.one_lt_top |>.ne
    exact ENNReal.eq_sub_of_add_eq hfin hsplit
  calc limsup (fun k => ∫⁻ x in X k ⁻¹' F, ENNReal.ofReal (L k x) ∂(P k)) atTop
      ≤ limsup (fun k => 1 - ∫⁻ x in X k ⁻¹' Fᶜ, ENNReal.ofReal (L k x) ∂(P k)) atTop :=
        limsup_le_limsup hle
    _ = 1 - liminf (fun k => ∫⁻ x in X k ⁻¹' Fᶜ, ENNReal.ofReal (L k x) ∂(P k)) atTop :=
        ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top
    _ ≤ 1 - ∫⁻ z in Fᶜ, ENNReal.ofReal (w z) ∂(ρ : Measure E) := tsub_le_tsub_left hopen 1
    _ = ∫⁻ z in F, ENNReal.ofReal (w z) ∂(ρ : Measure E) := hρ.symm

end Tilt

end CovarianceLoss.GaussianInterval
