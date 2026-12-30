import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import CovarianceLoss.Intervention.Exceedance












namespace CovarianceLoss.ExceedanceCounts

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.Intervention
open scoped Topology ENNReal

section Sums

 
theorem lintegral_comp_ceil {t : ℝ} (ht : 0 < t) (F : ℕ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioi 0, F ⌈x / t⌉₊ = ENNReal.ofReal t * ∑' n, F (n + 1) := by
  have hm : Measurable fun x : ℝ => ⌈x / t⌉₊ := Nat.measurable_ceil.comp (measurable_id.div_const t)
  rw [← lintegral_map (f := F) (g := fun x : ℝ => ⌈x / t⌉₊) measurable_from_nat hm,
    lintegral_countable', tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : (volume.restrict (Set.Ioi 0)).map (fun x : ℝ => ⌈x / t⌉₊) {0} = 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton 0),
      Measure.restrict_apply (hm (measurableSet_singleton 0))]
    refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
    have h1 : ⌈x / t⌉₊ = 0 := hx.1
    exact absurd (Nat.ceil_eq_zero.1 h1) (not_le.2 (div_pos hx.2 ht))
  have h1 (n : ℕ) : (volume.restrict (Set.Ioi 0)).map (fun x : ℝ => ⌈x / t⌉₊) {n + 1} =
      ENNReal.ofReal t := by
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.restrict_apply (hm (measurableSet_singleton _))]
    have h2 : (fun x : ℝ => ⌈x / t⌉₊) ⁻¹' {n + 1} ∩ Set.Ioi 0 =
        Set.Ioc ((n : ℝ) * t) (((n : ℝ) + 1) * t) := by
      ext x
      rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Nat.ceil_eq_iff n.succ_ne_zero, Set.mem_Ioi, Set.mem_Ioc, Nat.succ_sub_one,
        Nat.succ_eq_add_one, lt_div_iff₀ ht, div_le_iff₀ ht, Nat.cast_add, Nat.cast_one]
      exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt (by positivity) h.1⟩⟩
    rw [h2, Real.volume_Ioc]
    congr 1
    ring
  rw [h0, mul_zero, zero_add]
  simp only [h1]
  rw [ENNReal.tsum_mul_right, mul_comm]

 
theorem tendsto_ceil_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => ⌈x / t⌉₊) (𝓝[>] 0) atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hx)

 
theorem tendsto_ceil_div_mul {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => (⌈x / t⌉₊ : ℝ) * t) (𝓝[>] 0) (𝓝 x) := by
  have h1 : Tendsto (fun t : ℝ => x + t) (𝓝[>] 0) (𝓝 x) := by
    have h2 : Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 (x + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_le_iff₀ ht).1 (Nat.le_ceil _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h2 := (Nat.ceil_lt_add_one (div_nonneg hx.le ht'.le)).le
    calc (⌈x / t⌉₊ : ℝ) * t ≤ (x / t + 1) * t := mul_le_mul_of_nonneg_right h2 ht'.le
      _ = x + t := by field_simp




theorem tendsto_mul_tsum {f : ℝ → ℕ → ℝ≥0∞} {g h : ℝ → ℝ≥0∞} (hh : ∫⁻ x in Set.Ioi 0, h x ≠ ∞)
    (hb : ∀ t > 0, ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ n * t → f t n ≤ h x)
    (hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun t => f t ⌈x / t⌉₊) (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun t => ENNReal.ofReal t * ∑' n, f t (n + 1)) (𝓝[>] 0)
      (𝓝 (∫⁻ x in Set.Ioi 0, g x)) := by
  have h1 : Tendsto (fun t => ∫⁻ x in Set.Ioi 0, f t ⌈x / t⌉₊) (𝓝[>] 0)
      (𝓝 (∫⁻ x in Set.Ioi 0, g x)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence h ?_ ?_ hh hlim
    · exact .of_forall fun t => (measurable_from_nat (f := f t)).comp
        (Nat.measurable_ceil.comp (measurable_id.div_const t))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hb t ht _ x hx ((div_le_iff₀ ht).1 (Nat.le_ceil _))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact lintegral_comp_ceil ht (f t)

 
theorem lintegral_min_one_div_sq_ne_top (C : ℝ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), min 1 (ENNReal.ofReal (C / x ^ 2)) ≠ ∞ := by
  have h1 : IntegrableOn (fun x : ℝ => C / x ^ 2) (Set.Ioi 1) := by
    have h2 : IntegrableOn (fun x : ℝ => C * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul C
    refine IntegrableOn.congr_fun h2 (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0 : ℝ) < x := one_pos.trans hx
    rw [Real.rpow_neg hx'.le, div_eq_mul_inv, Real.rpow_two]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
  · refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ioc (0 : ℝ) 1, 1) ?_
      (lintegral_mono fun x => min_le_left _ _)
    simp
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => min_le_right _ _)
    exact (Integrable.lintegral_lt_top h1).ne

end Sums

section Tails

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {μ : Measure Ω}
  {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : ℕ → Ω → ℝ} {Z : Ω' → ℝ}



theorem tendsto_measure_ceil_lt (hV : TendstoInDistribution V atTop Z (fun _ => μ) ν) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), Tendsto (fun t : ℝ =>
      μ {ω | (⌈x / t⌉₊ : ℝ) * t < V ⌈x / t⌉₊ ω}) (𝓝[>] 0) (𝓝 (ν {ω | x < Z ω})) := by
  have hcount : {x : ℝ | 0 < (ν.map Z) {x}}.Countable := by
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν.map Z) (As := fun x : ℝ => {x})
      (fun x => measurableSet_singleton x) fun x y hxy => ?_)
    exact Set.disjoint_singleton.2 hxy
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), (ν.map Z) {x} = 0 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hcount.ae_notMem volume] with x hx
    exact not_not.1 fun h => hx (pos_iff_ne_zero.2 h)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx0 hx
  have h1 : TendstoInDistribution (fun (t : ℝ) => V ⌈x / t⌉₊) (𝓝[>] 0) Z (fun _ => μ) ν :=
    ⟨fun t => hV.forall_aemeasurable _, hV.aemeasurable_limit,
      hV.tendsto.comp (tendsto_ceil_div hx)⟩
  have h2 : TendstoInMeasure μ (fun (t : ℝ) (_ : Ω) => -((⌈x / t⌉₊ : ℝ) * t)) (𝓝[>] 0)
      fun _ => -x := by
    refine tendstoInMeasure_iff_norm.2 fun ε hε => tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_ceil_div_mul hx) ε hε] with t ht
    have h3 : {ω : Ω | ε ≤ ‖-((⌈x / t⌉₊ : ℝ) * t) - -x‖} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      rw [Set.mem_ofPred_eq, ← neg_sub', norm_neg, ← dist_eq_norm] at hω
      exact not_lt.2 hω ht
    rw [h3, measure_empty]
  have h3 := h1.add_of_tendstoInMeasure_const h2 fun t => aemeasurable_const
  have h4 : (ν.map fun ω => Z ω + -x) (frontier (Set.Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply_of_aemeasurable (hV.aemeasurable_limit.add_const _)
      (measurableSet_singleton _)]
    rw [Measure.map_apply_of_aemeasurable hV.aemeasurable_limit (measurableSet_singleton _)] at hx0
    refine measure_mono_null (fun ω hω => ?_) hx0
    have h5 : Z ω + -x = 0 := hω
    exact (add_neg_eq_zero.1 h5 : Z ω = x)
  have h5 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h3.tendsto h4
  simp only [Measure.coe_toProbabilityMeasure] at h5
  rw [Measure.map_apply_of_aemeasurable (hV.aemeasurable_limit.add_const _) measurableSet_Ioi] at h5
  refine (h5.congr fun t => ?_).trans_eq ?_
  · rw [Measure.map_apply_of_aemeasurable (h3.forall_aemeasurable t) measurableSet_Ioi]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, Pi.add_apply, ← sub_eq_add_neg,
      sub_pos]
  · congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, ← sub_eq_add_neg, sub_pos]

omit [IsProbabilityMeasure ν] in
 
theorem lintegral_measure_lt (hZ : AEMeasurable Z ν) (h0 : 0 ≤ᵐ[ν] Z) :
    ∫⁻ x in Set.Ioi 0, ν {ω | x < Z ω} = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂ν :=
  (lintegral_eq_lintegral_meas_lt ν h0 hZ).symm




theorem tendsto_mul_tsum_measure_lt (hV : TendstoInDistribution V atTop Z (fun _ => μ) ν)
    (h0 : 0 ≤ᵐ[ν] Z) {h : ℝ → ℝ≥0∞} (hh : ∫⁻ x in Set.Ioi 0, h x ≠ ∞)
    (hb : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 < s → μ {ω | s < V n ω} ≤ h s) :
    Tendsto (fun t : ℝ => ENNReal.ofReal t *
      ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : ℝ) * t < V (n + 1) ω}) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂ν)) := by
  rw [← lintegral_measure_lt hV.aemeasurable_limit h0]
  refine tendsto_mul_tsum (f := fun t n => μ {ω | (n : ℝ) * t < V n ω}) hh
    (fun t ht n x hx hxn => ?_) (tendsto_measure_ceil_lt hV)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul] at hxn
      exact absurd hx (not_lt.2 hxn)
    · exact hn
  exact (measure_mono fun ω hω => lt_of_le_of_lt hxn hω).trans (hb n hn x hx)

end Tails

section Counts

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {μ : Measure Ω}
  {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {e : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
  {C : ℝ}

theorem tendsto_sq_nhdsGT_zero : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (Set.mem_Ioi.1 hε) 2

 
theorem tendsto_sq_mul_lintegral_exceedances_of_tsum (he : ∀ n, Measurable (e n)) {l : ℝ≥0∞}
    (h : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∑' n : ℕ, μ {ω | ε < e (n + 1) ω})
      (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∫⁻ ω, exceedances e ε ω ∂μ) (𝓝[>] 0)
      (𝓝 l) := by
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * μ {ω | ε < e 0 ω}) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal (tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
      rwa [ENNReal.ofReal_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun ε => zero_le)
      fun ε => mul_le_of_le_one_right' prob_le_one
  have h2 := h1.add h
  rw [zero_add] at h2
  refine h2.congr fun ε => ?_
  rw [lintegral_exceedances he, tsum_eq_zero_add' (f := fun n => μ {ω | ε < e n ω})
    CompleteLattice.summable, mul_add]




theorem tendsto_sq_mul_tsum_measure_lt (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ C) (hZ : 0 ≤ᵐ[ν] Z)
    (hV : TendstoInDistribution (fun (n : ℕ) ω => n * e n ω ^ 2) atTop Z (fun _ => μ) ν) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∑' n : ℕ, μ {ω | ε < e (n + 1) ω}) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂ν)) := by
  have hset {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
      {ω | s < n * e n ω ^ 2} = {ω | √(s / n) < e n ω} := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.sqrt_lt (by positivity) (h0 n ω),
      div_lt_iff₀' hn']
  have h1 := (tendsto_mul_tsum_measure_lt hV hZ (lintegral_min_one_div_sq_ne_top C)
    fun n hn s hs => ?_).comp tendsto_sq_nhdsGT_zero
  · refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [Function.comp_apply]
    congr 1
    refine tsum_congr fun n => ?_
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
    rw [hset n.succ_pos (by positivity), mul_div_cancel_left₀ _ hn.ne', Real.sqrt_sq hε'.le]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ∫ ω, e n ω ^ 4 ∂μ ≤ C / n ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      exact h4 n hn
    have h3 := measureReal_lt_le_min (h0 n) (hi n) h2 (Real.sqrt_pos.2 (div_pos hs hn'))
    have h5 : C / n ^ 2 / √(s / n) ^ 4 = C / s ^ 2 := by
      have h6 : √(s / n) ^ 4 = (s / n) ^ 2 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [h6]
      field_simp
    rw [h5] at h3
    rw [hset hn hs, ← ofReal_measureReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    exact ENNReal.ofReal_le_ofReal h3



theorem tendsto_sq_mul_lintegral_exceedances (he : ∀ n, Measurable (e n)) (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ C) (hZ : 0 ≤ᵐ[ν] Z)
    (hV : TendstoInDistribution (fun (n : ℕ) ω => n * e n ω ^ 2) atTop Z (fun _ => μ) ν) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∫⁻ ω, exceedances e ε ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂ν)) :=
  tendsto_sq_mul_lintegral_exceedances_of_tsum he (tendsto_sq_mul_tsum_measure_lt h0 hi h4 hZ hV)

end Counts

end CovarianceLoss.ExceedanceCounts
