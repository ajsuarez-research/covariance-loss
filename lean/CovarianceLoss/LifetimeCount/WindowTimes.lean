import CovarianceLoss.LifetimeCount.CountLimit




















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Intervention CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Integral

variable {Ω : Type*} {e : ℕ → Ω → ℝ}

theorem measurableSet_ceil_section (e : ℕ → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    MeasurableSet {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} :=
  (Nat.measurable_ceil.comp (measurable_id.div_const (ε ^ 2)))
    (MeasurableSet.of_discrete (s := {n : ℕ | ε < e n ω}))



theorem sq_mul_exceedances_eq (e : ℕ → Ω → ℝ) {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    ENNReal.ofReal (ε ^ 2) * exceedances e ε ω =
      ENNReal.ofReal (ε ^ 2) * {ω | ε < e 0 ω}.indicator 1 ω +
        ∫⁻ t in Set.Ioi 0, {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω}.indicator 1 t := by
  have h1 := lintegral_comp_ceil (sq_pos_of_pos hε) fun n => {ω | ε < e n ω}.indicator 1 ω
  rw [exceedances, tsum_eq_zero_add' CompleteLattice.summable, mul_add, ← h1]
  rfl

 
theorem lintegral_Ioi_split {d D : ℝ} (hd : 0 < d) (hD : d ≤ D) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi 0, F t =
      (∫⁻ t in Set.Icc d D, F t) + ((∫⁻ t in Set.Ioo 0 d, F t) + ∫⁻ t in Set.Ioi D, F t) := by
  have h1 : Set.Ioi (0 : ℝ) = Set.Ioo 0 d ∪ Set.Icc d D ∪ Set.Ioi D := by
    rw [Set.Ioo_union_Icc_eq_Ioc hd hD, Set.Ioc_union_Ioi_eq_Ioi (hd.le.trans hD)]
  rw [h1, lintegral_union measurableSet_Ioi, lintegral_union measurableSet_Icc]
  · abel
  · exact Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx'.1 hx.2
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx
    · exact not_lt.2 (hx.2.le.trans hD) hx'
    · exact not_lt.2 hx.2 hx'

 
noncomputable def windowTime (e : ℕ → Ω → ℝ) (d D ε : ℝ) (ω : Ω) : ℝ :=
  ∫ t in Set.Icc d D, {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω}.indicator 1 t

theorem windowTime_eq (e : ℕ → Ω → ℝ) (d D ε : ℝ) (ω : Ω) :
    windowTime e d D ε ω =
      (volume.restrict (Set.Icc d D)).real {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} :=
  integral_indicator_one (measurableSet_ceil_section e ε ω)

theorem ofReal_windowTime (e : ℕ → Ω → ℝ) (d D ε : ℝ) (ω : Ω) :
    ENNReal.ofReal (windowTime e d D ε ω) =
      ∫⁻ t in Set.Icc d D, {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω}.indicator 1 t := by
  rw [windowTime_eq, ofReal_measureReal, lintegral_indicator_one (measurableSet_ceil_section e ε ω)]

end Integral

section Path

variable {Ω' H : Type*} {m' : MeasurableSpace Ω'} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] {ν : Measure Ω'} {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H}

 
noncomputable def windowOutside (B : ℝ≥0 → Ω' → H) (d D : ℝ) (ω : Ω') : ℝ :=
  ∫ t in Set.Icc d D, {t : ℝ | t < ‖B t.toNNReal ω‖}.indicator 1 t

variable [BorelSpace H]

theorem IsBrownianPath.measurableSet_outside (hB : IsBrownianPath ν S B) :
    MeasurableSet {q : ℝ × Ω' | q.1 < ‖B q.1.toNNReal q.2‖} :=
  hB.measurableSet_exceedance (p := normSeminorm ℝ H) continuous_norm (r := (· < ·))
    (measurableSet_lt measurable_fst measurable_snd)

theorem IsBrownianPath.windowOutside_eq (hB : IsBrownianPath ν S B) (d D : ℝ) (ω : Ω') :
    windowOutside B d D ω =
      (volume.restrict (Set.Icc d D)).real {t : ℝ | t < ‖B t.toNNReal ω‖} :=
  integral_indicator_one (measurable_prodMk_right hB.measurableSet_outside)

theorem IsBrownianPath.ofReal_windowOutside (hB : IsBrownianPath ν S B) (d D : ℝ) (ω : Ω') :
    ENNReal.ofReal (windowOutside B d D ω) =
      ∫⁻ t in Set.Icc d D, {t : ℝ | t < ‖B t.toNNReal ω‖}.indicator 1 t := by
  rw [hB.windowOutside_eq, ofReal_measureReal]
  exact (lintegral_indicator_one (measurable_prodMk_right hB.measurableSet_outside)).symm

end Path

section Moments

variable {ι Ω Ω' X : Type*} {l : Filter ι} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]




theorem tendsto_integral_measure_section_pow [l.IsCountablyGenerated] {S : ι → Set (X × Ω)}
    {S' : Set (X × Ω')} (hS : ∀ i, MeasurableSet (S i)) (hS' : MeasurableSet S') (k : ℕ)
    (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin k => ρ),
      Tendsto (fun i => μ {ω | ∀ j, (x j, ω) ∈ S i}) l (𝓝 (ν {ω | ∀ j, (x j, ω) ∈ S'}))) :
    Tendsto (fun i => ∫ ω, ρ.real {x | (x, ω) ∈ S i} ^ k ∂μ) l
      (𝓝 (∫ ω, ρ.real {x | (x, ω) ∈ S'} ^ k ∂ν)) := by
  simp only [integral_measureReal_section_pow (hS _) k, integral_measureReal_section_pow hS' k]
  have hfin : ∫⁻ _, 1 ∂(Measure.pi fun _ : Fin k => ρ) ≠ ∞ := by
    rw [lintegral_one]
    exact measure_ne_top _ _
  refine (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hfin
    (lintegral_mono fun x => prob_le_one))).comp
      (tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun i => ?_)
        (.of_forall fun i => ae_of_all _ fun x => prob_le_one) hfin h)
  exact measurable_measure_prodMk_left (measurableSet_forall_section (hS i) k)

end Moments

section Window

variable {Ω Ω' H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H}
  {err : ℕ → Ω → H} {d D : ℝ}

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] in
theorem measurableSet_errors (herr : ∀ n, Measurable (err n)) (ε : ℝ) :
    MeasurableSet {q : ℝ × Ω | ε < ‖err ⌈q.1 / ε ^ 2⌉₊ q.2‖} :=
  measurableSet_lt measurable_const (measurable_comp_ceil herr (ε ^ 2)).norm

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] in
theorem measurable_windowTime (herr : ∀ n, Measurable (err n)) (d D ε : ℝ) :
    Measurable (windowTime (fun n ω => ‖err n ω‖) d D ε) := by
  simp only [funext (windowTime_eq (fun n ω => ‖err n ω‖) d D ε)]
  exact (measurable_measure_prodMk_right (measurableSet_errors herr ε)).ennreal_toReal

omit [IsProbabilityMeasure ν] in
theorem measurable_windowOutside (hB : IsBrownianPath ν S B) (d D : ℝ) :
    Measurable (windowOutside B d D) := by
  simp only [funext (hB.windowOutside_eq d D)]
  exact (measurable_measure_prodMk_right hB.measurableSet_outside).ennreal_toReal

omit m₀ [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
 
theorem windowTime_mem (e : ℕ → Ω → ℝ) (hD : d ≤ D) (ε : ℝ) (ω : Ω) :
    windowTime e d D ε ω ∈ Set.Icc 0 (D - d) := by
  rw [windowTime_eq]
  refine ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq ?_⟩
  rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hD]

omit [IsProbabilityMeasure ν] in
 
theorem windowOutside_mem (hB : IsBrownianPath ν S B) (hD : d ≤ D) (ω : Ω') :
    windowOutside B d D ω ∈ Set.Icc 0 (D - d) := by
  rw [hB.windowOutside_eq]
  refine ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq ?_⟩
  rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hD]

variable [SecondCountableTopology H]




theorem HasPathLimit.tendstoInDistribution_norm_sub (hF : HasPathLimit μ err ν B)
    (herr : ∀ n, Measurable (err n)) {k : ℕ} {t : Fin k → ℝ} (h0 : ∀ j, 0 < t j) :
    TendstoInDistribution
      (fun (ε : ℝ) ω (j : Fin k) =>
        ε * ⌈t j / ε ^ 2⌉₊ * ‖err ⌈t j / ε ^ 2⌉₊ ω‖ - ε ^ 2 * ⌈t j / ε ^ 2⌉₊) (𝓝[>] 0)
      (fun ω j => ‖B (t j).toNNReal ω‖ - t j) (fun _ => μ) ν := by
  have h1 := hF k (t ∘ Tuple.sort t) (Tuple.monotone_sort t) fun j => h0 _
  have h2 : TendstoInDistribution (fun (ε : ℝ) ω (j : Fin k) =>
      (√(ε ^ 2) * (⌈(t ∘ Tuple.sort t) j / ε ^ 2⌉₊ : ℝ)) •
        err ⌈(t ∘ Tuple.sort t) j / ε ^ 2⌉₊ ω) (𝓝[>] 0)
      (fun ω j => B ((t ∘ Tuple.sort t) j).toNNReal ω) (fun _ => μ) ν :=
    ⟨fun ε => h1.forall_aemeasurable (ε ^ 2), h1.aemeasurable_limit,
      h1.tendsto.comp tendsto_sq_nhdsGT_zero⟩
  have hc : TendstoInMeasure μ (fun (ε : ℝ) (_ : Ω) (j : Fin k) => (⌈t j / ε ^ 2⌉₊ : ℝ) * ε ^ 2)
      (𝓝[>] 0) fun _ => t := tendstoInMeasure_const (tendsto_pi_nhds.2 fun j =>
        (tendsto_ceil_div_mul (h0 j)).comp tendsto_sq_nhdsGT_zero)
  have hg : Continuous fun (q : (Fin k → H) × (Fin k → ℝ)) (j : Fin k) =>
      ‖q.1 ((Tuple.sort t).symm j)‖ - q.2 j := by fun_prop
  have h3 := h2.continuous_comp_prodMk_of_tendstoInMeasure_const hg hc fun ε => aemeasurable_const
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h3
  have hm (ε : ℝ) : Measurable fun ω (j : Fin k) =>
      ε * ⌈t j / ε ^ 2⌉₊ * ‖err ⌈t j / ε ^ 2⌉₊ ω‖ - ε ^ 2 * ⌈t j / ε ^ 2⌉₊ :=
    Measurable.of_eval fun j => ((herr _).norm.const_mul _).sub_const _
  refine ⟨fun ε => (hm ε).aemeasurable, h3.aemeasurable_limit, h3.tendsto.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  congr 1
  funext ω j
  have hε' : 0 < ε := hε
  rw [Real.sqrt_sq hε'.le, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm (ε ^ 2)]





theorem HasPathLimit.ae_tendsto_measure_forall_lt [CompleteSpace H] (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n)) (hd : 0 < d) (D : ℝ) (k : ℕ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin k => volume.restrict (Set.Icc d D)),
      Tendsto (fun ε : ℝ => μ {ω | ∀ j, ε < ‖err ⌈t j / ε ^ 2⌉₊ ω‖}) (𝓝[>] 0)
        (𝓝 (ν {ω | ∀ j, t j < ‖B (t j).toNNReal ω‖})) := by
  have h1 : ∀ᵐ s ∂volume.restrict (Set.Icc d D), 0 < s ∧ ν {ω | ‖B s.toNNReal ω‖ = s} = 0 := by
    refine ae_restrict_of_ae_restrict_of_subset (t := Set.Ioi 0)
      (fun s hs => hd.trans_le hs.1) ?_
    filter_upwards [hB.ae_measure_level_eq_zero (p := normSeminorm ℝ H) continuous_norm,
      ae_restrict_mem measurableSet_Ioi] with s h1 h2 using ⟨h2, h1⟩
  have h2 : ∀ᵐ t ∂(Measure.pi fun _ : Fin k => volume.restrict (Set.Icc d D)),
      ∀ j, 0 < t j ∧ ν {ω | ‖B (t j).toNNReal ω‖ = t j} = 0 :=
    eventually_all.2 fun j => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin k => volume.restrict (Set.Icc d D)) (i := j)).eventually h1
  filter_upwards [h2] with t ht
  have h3 := hF.tendstoInDistribution_norm_sub herr fun j => (ht j).1
  have hO : MeasurableSet {z : Fin k → ℝ | ∀ j, 0 < z j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  have h4 : (ν.map fun ω (j : Fin k) => ‖B (t j).toNNReal ω‖ - t j)
      (frontier {z : Fin k → ℝ | ∀ j, 0 < z j}) = 0 := by
    refine measure_mono_null (IsLevelRelation.frontier_subset (r := (· < ·)) (Or.inl rfl) k) ?_
    rw [Set.ofPred_exists]
    refine measure_iUnion_null fun j => ?_
    have h6 : MeasurableSet {z : Fin k → ℝ | z j = 0} :=
      measurable_pi_apply j (measurableSet_singleton 0)
    rw [Measure.map_apply_of_aemeasurable h3.aemeasurable_limit h6]
    exact measure_mono_null (fun ω hω => sub_eq_zero.1 hω) (ht j).2
  have h5 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h3.tendsto h4
  simp only [Measure.coe_toProbabilityMeasure] at h5
  rw [Measure.map_apply_of_aemeasurable h3.aemeasurable_limit hO] at h5
  simp only [Set.preimage_ofPred_eq, sub_pos] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [Measure.map_apply_of_aemeasurable (h3.forall_aemeasurable ε) hO]
  congr 1
  ext ω
  refine forall_congr' fun j => ?_
  have hn : (0 : ℝ) < ⌈t j / ε ^ 2⌉₊ :=
    Nat.cast_pos.2 (Nat.ceil_pos.2 (div_pos (ht j).1 (sq_pos_of_pos hε')))
  refine sub_pos.trans ?_
  rw [show ε ^ 2 * (⌈t j / ε ^ 2⌉₊ : ℝ) = ε * ⌈t j / ε ^ 2⌉₊ * ε by ring]
  exact mul_lt_mul_iff_right₀ (mul_pos hε' hn)

variable [CompleteSpace H]



theorem HasPathLimit.tendsto_integral_windowTime_pow (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n)) (hd : 0 < d) (D : ℝ) (k : ℕ) :
    Tendsto (fun ε => ∫ ω, windowTime (fun n ω => ‖err n ω‖) d D ε ω ^ k ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, windowOutside B d D ω ^ k ∂ν)) := by
  simp only [windowTime_eq, hB.windowOutside_eq]
  exact tendsto_integral_measure_section_pow (measurableSet_errors herr) hB.measurableSet_outside k
    (hF.ae_tendsto_measure_forall_lt hB herr hd D k)



theorem HasPathLimit.tendstoInDistribution_windowTime (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n)) (hd : 0 < d) (hD : d ≤ D) :
    TendstoInDistribution (windowTime (fun n ω => ‖err n ω‖) d D) (𝓝[>] 0) (windowOutside B d D)
      (fun _ => μ) ν :=
  tendstoInDistribution_of_moments (fun ε => (measurable_windowTime herr d D ε).aemeasurable)
    (measurable_windowOutside hB d D).aemeasurable (windowTime_mem _ hD) (windowOutside_mem hB hD)
    (hF.tendsto_integral_windowTime_pow hB herr hd D)

end Window

end CovarianceLoss.ExceedanceLimit
