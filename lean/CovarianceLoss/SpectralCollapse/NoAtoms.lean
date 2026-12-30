import CovarianceLoss.GaussianInterval.PrefixMartingale
import Mathlib.Probability.Martingale.Convergence











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]

 
theorem map_update_infinitePi (n : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => P).prod P).map (fun z => Function.update z.1 n z.2) =
      Measure.infinitePi fun _ : ℕ => P := by
  refine Measure.eq_infinitePi (fun _ : ℕ => P) fun s t ht => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet ht)]
  by_cases hn : n ∈ s
  · have h1 : (fun z : (ℕ → E) × E => Function.update z.1 n z.2) ⁻¹' (Set.pi s t) =
        (Set.pi (s.erase n) t) ×ˢ t n := by
      ext ⟨ω, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, by simpa using h n hn⟩
        have h2 := h i hi.2
        rwa [Function.update_of_ne hi.1] at h2
      · rintro ⟨h2, h3⟩ i hi
        rcases eq_or_ne i n with rfl | hin
        · simpa using h3
        · rw [Function.update_of_ne hin]
          exact h2 i ⟨hin, hi⟩
    rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i hi => ht i (mem_of_mem_erase hi),
      prod_erase_mul s (fun i => P (t i)) hn]
  · have h1 : (fun z : (ℕ → E) × E => Function.update z.1 n z.2) ⁻¹' (Set.pi s t) =
        (Set.pi s t) ×ˢ Set.univ := by
      ext ⟨ω, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      have hin : i ≠ n := fun h => hn (by rwa [h] at hi)
      rw [Function.update_of_ne hin]
    rw [h1, Measure.prod_prod, measure_univ, mul_one, Measure.infinitePi_pi _ ht]

omit [MeasurableSpace E] in
 
theorem summand_eq_of_tendsto_update {u : ℕ → E → ℝ} {z : ℝ} {n : ℕ} {ω : ℕ → E} {y y' : E}
    (h : Tendsto (fun m => ∑ i ∈ range m, u i (Function.update ω n y i)) atTop (𝓝 z))
    (h' : Tendsto (fun m => ∑ i ∈ range m, u i (Function.update ω n y' i)) atTop (𝓝 z)) :
    u n y = u n y' := by
  have h1 := h.sub h'
  rw [sub_self] at h1
  have h2 : Tendsto (fun _ : ℕ => u n y - u n y') atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [← sum_sub_distrib, sum_eq_single n]
    · simp
    · intro i _ hin
      rw [Function.update_of_ne hin, Function.update_of_ne hin, sub_self]
    · exact fun h => absurd (mem_range.2 hm) h
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)

omit [MeasurableSpace E] in
theorem samplePrefix_update (n : ℕ) (ω : ℕ → E) (y : E) :
    samplePrefix n (Function.update ω n y) = samplePrefix n ω := by
  funext i
  exact Function.update_of_ne i.2.ne _ _

variable {P}



theorem measure_inter_tendsto_sum_le {u : ℕ → E → ℝ} (hu : ∀ i, Measurable (u i)) {r : ℝ≥0∞} {n : ℕ}
    (hatom : ∀ t, P {y | u n y = t} ≤ r) (z : ℝ) {A : Set (ℕ → E)}
    (hA : MeasurableSet[prefixFiltration E n] A) :
    (Measure.infinitePi fun _ : ℕ => P)
        (A ∩ {ω | Tendsto (fun m => ∑ i ∈ range m, u i (ω i)) atTop (𝓝 z)}) ≤
      r * (Measure.infinitePi fun _ : ℕ => P) A := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set C := {ω : ℕ → E | Tendsto (fun m => ∑ i ∈ range m, u i (ω i)) atTop (𝓝 z)} with hC
  have hA0 : MeasurableSet A := (prefixFiltration E).le n A hA
  have hCm : MeasurableSet C := measurableSet_tendsto _ fun m =>
    Finset.measurable_fun_sum _ fun i _ => (hu i).comp (measurable_pi_apply i)
  change MeasurableSet[MeasurableSpace.comap (samplePrefix n) inferInstance] A at hA
  obtain ⟨A', -, rfl⟩ := hA
  have hup : Measurable fun q : (ℕ → E) × E => Function.update q.1 n q.2 := measurable_update'
  have hslice (ω : ℕ → E) : P {y | Function.update ω n y ∈ C} ≤ r := by
    rcases Set.eq_empty_or_nonempty {y | Function.update ω n y ∈ C} with h | ⟨y', hy'⟩
    · rw [h, measure_empty]
      exact zero_le
    · exact (measure_mono fun y hy => summand_eq_of_tendsto_update hy hy').trans (hatom (u n y'))
  have key {D : Set (ℕ → E)} (hD : MeasurableSet D) :
      μ D = ∫⁻ ω, P {y | Function.update ω n y ∈ D} ∂μ := by
    calc μ D = ((μ.prod P).map fun q => Function.update q.1 n q.2) D := by
          rw [hμ, map_update_infinitePi P n]
      _ = ∫⁻ ω, P {y | Function.update ω n y ∈ D} ∂μ := by
          rw [Measure.map_apply hup hD, Measure.prod_apply (hup hD)]
          rfl
  have hmeas : Measurable fun ω => P {y | Function.update ω n y ∈ samplePrefix n ⁻¹' A'} :=
    measurable_measure_prodMk_left (hup hA0)
  rw [key (hA0.inter hCm), key hA0, ← lintegral_const_mul r hmeas]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ samplePrefix n ⁻¹' A'
  · have h1 : {y | Function.update ω n y ∈ samplePrefix n ⁻¹' A'} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, samplePrefix_update, Set.mem_univ, iff_true]
      exact hω
    simp only [h1, measure_univ, mul_one]
    have h2 : {y | Function.update ω n y ∈ samplePrefix n ⁻¹' A' ∩ C} ⊆
        {y | Function.update ω n y ∈ C} := fun y hy => hy.2
    exact (measure_mono h2).trans (hslice ω)
  · have h1 : {y | Function.update ω n y ∈ samplePrefix n ⁻¹' A' ∩ C} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hω ?_
      have h2 := hy.1
      rwa [Set.mem_preimage, samplePrefix_update] at h2
    simp only [h1, measure_empty]
    exact zero_le

 
theorem iSup_prefixFiltration :
    ⨆ n, prefixFiltration E n = (inferInstance : MeasurableSpace (ℕ → E)) :=
  Agreement.Probability.iSup_prefixFiltration E



theorem measure_tendsto_sum_eq_zero {u : ℕ → E → ℝ} (hu : ∀ i, Measurable (u i)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (hatom : ∀ i t, P {y | u i y = t} ≤ ENNReal.ofReal r) (z : ℝ) :
    (Measure.infinitePi fun _ : ℕ => P)
      {ω | Tendsto (fun m => ∑ i ∈ range m, u i (ω i)) atTop (𝓝 z)} = 0 := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set C := {ω : ℕ → E | Tendsto (fun m => ∑ i ∈ range m, u i (ω i)) atTop (𝓝 z)} with hC
  have hCm : MeasurableSet C := measurableSet_tendsto _ fun m =>
    Finset.measurable_fun_sum _ fun i _ => (hu i).comp (measurable_pi_apply i)
  set g : (ℕ → E) → ℝ := C.indicator 1 with hg
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).indicator hCm
  have hgm : StronglyMeasurable[⨆ n, prefixFiltration E n] g := by
    rw [iSup_prefixFiltration]
    exact (stronglyMeasurable_one).indicator hCm
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, (μ[g | prefixFiltration E n]) ω ≤ r := by
    have hle := (prefixFiltration E).le n
    refine ae_le_of_ae_le_trim (hm := hle) ?_
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hle stronglyMeasurable_condExp) (integrable_const r) fun A hA _ => ?_
    rw [← setIntegral_trim hle stronglyMeasurable_condExp hA, setIntegral_condExp hle hgi hA,
      setIntegral_const, smul_eq_mul, hg, setIntegral_indicator hCm]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    have h1 := measure_inter_tendsto_sum_le hu (hatom n) z hA
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0, mul_comm] at h2
    rwa [measureReal_def, measureReal_def, trim_measurableSet_eq hle hA]
  have hlim := hgi.tendsto_ae_condExp (ℱ := prefixFiltration E) hgm
  have hzero : ∀ᵐ ω ∂μ, ω ∉ C := by
    filter_upwards [ae_all_iff.2 hbound, hlim] with ω h1 h2 h3
    have h4 := le_of_tendsto' h2 h1
    rw [hg, Set.indicator_of_mem h3] at h4
    exact absurd h4 (by simpa using hr)
  exact measure_eq_zero_iff_ae_notMem.2 hzero

end CovarianceLoss.SpectralCollapse
