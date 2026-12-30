import CovarianceLoss.ExceedanceCounts.Heyde
import CovarianceLoss.ExceedanceLimit.LimitLaw
















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

theorem tendsto_sqrt_nhdsGT_zero : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.2 ht

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H}
  {err M R : ℕ → Ω → H}

section Mean




theorem tendsto_lintegral_late (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n))
    (hF : HasPathLimit μ err ν B)
    (hmean : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∑' n : ℕ, μ {ω | ε < ‖err (n + 1) ω‖})
      (𝓝[>] 0) (𝓝 (∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2) ∂ν))) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun t => ∫⁻ ω, volume (Set.Ioi T ∩ {x | √t < ‖err ⌈x / t⌉₊ ω‖}) ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2 - T) ∂ν)) := by
  have hp : Continuous (normSeminorm ℝ H) := continuous_norm
  set f : ℝ → ℝ → ℝ≥0∞ := fun t x => μ {ω | √t < ‖err ⌈x / t⌉₊ ω‖} with hf
  set g : ℝ → ℝ≥0∞ := fun x => ν {ω | x < ‖B x.toNNReal ω‖} with hg
  have hS (t : ℝ) : MeasurableSet {q : ℝ × Ω | √t < ‖err ⌈q.1 / t⌉₊ q.2‖} :=
    measurableSet_lt measurable_const (measurable_comp_ceil herr t).norm
  have hS' : MeasurableSet {q : ℝ × Ω' | q.1 < ‖B q.1.toNNReal q.2‖} :=
    hB.measurableSet_exceedance hp (r := (· < ·)) (measurableSet_lt measurable_fst measurable_snd)
  have hfm (t : ℝ) : Measurable (f t) := measurable_measure_prodMk_left (hS t)
  have h1 (t T : ℝ) : ∫⁻ ω, volume (Set.Ioi T ∩ {x | √t < ‖err ⌈x / t⌉₊ ω‖}) ∂μ =
      ∫⁻ x in Set.Ioi T, f t x := by
    refine Eq.trans ?_
      (lintegral_measure_section (μ := μ) (ρ := volume.restrict (Set.Ioi T)) (hS t))
    refine lintegral_congr fun ω => ?_
    have h : MeasurableSet {x : ℝ | (x, ω) ∈ {q : ℝ × Ω | √t < ‖err ⌈q.1 / t⌉₊ q.2‖}} :=
      measurable_prodMk_right (hS t)
    rw [Measure.restrict_apply h, Set.inter_comm]
    rfl
  have h2 (T : ℝ) (hT : 0 ≤ T) :
      ∫⁻ x in Set.Ioi T, g x = ∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2 - T) ∂ν := by
    refine Eq.trans ?_ (hB.lintegral_volume_limit hp hT)
    refine (lintegral_measure_section (μ := ν) (ρ := volume.restrict (Set.Ioi T)) hS').symm.trans
      (lintegral_congr fun ω => ?_)
    have h : MeasurableSet {x : ℝ | (x, ω) ∈ {q : ℝ × Ω' | q.1 < ‖B q.1.toNNReal q.2‖}} :=
      measurable_prodMk_right hS'
    rw [Measure.restrict_apply h, Set.inter_comm]
    rfl
  have h3 : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 (g x)) := by
    filter_upwards [hB.ae_measure_level_eq_zero hp, ae_restrict_mem measurableSet_Ioi] with x hx h0
    have h := tendsto_measure_forall_level (k := 1) (Or.inl rfl) hp (x := fun _ => x)
      (fun _ => h0) (hF 1 _ monotone_const fun _ => h0) fun _ => hx
    simp only [Fin.forall_fin_one] at h
    exact h
  have h7 (F : ℝ → ℝ≥0∞) (hF : ∀ x, F x ≤ 1) : ∫⁻ x in Set.Ioc 0 T, F x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hF)
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have h4 : Tendsto (fun t => ∫⁻ x in Set.Ioc 0 T, f t x) (𝓝[>] 0)
      (𝓝 (∫⁻ x in Set.Ioc 0 T, g x)) :=
    tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (.of_forall hfm)
      (.of_forall fun t => ae_of_all _ fun x => prob_le_one) (h7 _ fun _ => le_rfl)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self h3)
  have h5 : Tendsto (fun t => ∫⁻ x in Set.Ioi 0, f t x) (𝓝[>] 0)
      (𝓝 (∫⁻ x in Set.Ioi 0, g x)) := by
    rw [h2 0 le_rfl]
    simp only [sub_zero]
    refine (hmean.comp tendsto_sqrt_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [Function.comp_apply, Real.sq_sqrt ht'.le]
    exact (lintegral_comp_ceil ht' fun n => μ {ω | √t < ‖err n ω‖}).symm
  have h6 (F : ℝ → ℝ≥0∞) : ∫⁻ x in Set.Ioi 0, F x =
      (∫⁻ x in Set.Ioc 0 T, F x) + ∫⁻ x in Set.Ioi T, F x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have h8 := ENNReal.Tendsto.sub h5 h4 (Or.inr (h7 g fun _ => prob_le_one))
  rw [h6 g, ENNReal.add_sub_cancel_left (h7 g fun _ => prob_le_one)] at h8
  rw [← h2 T hT]
  refine h8.congr fun t => ?_
  rw [h1, h6, ENNReal.add_sub_cancel_left (h7 (f t) fun _ => prob_le_one)]

 
theorem hasSmallTail_of_tendsto_mean (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n))
    (hF : HasPathLimit μ err ν B)
    (hmean : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∑' n : ℕ, μ {ω | ε < ‖err (n + 1) ω‖})
      (𝓝[>] 0) (𝓝 (∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2) ∂ν))) : HasSmallTail μ err := by
  intro L hL δ hδ
  have hL2 : 0 < L ^ 2 := by positivity
  have h1 : Tendsto (fun T : ℕ => ∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2 - T) ∂ν) atTop (𝓝 0) := by
    have hm : Measurable fun ω => ‖B 1 ω‖ ^ 2 := (hB.measurable_eval 1).norm.pow_const 2
    have h := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ => 0)
      (F := fun (T : ℕ) ω => ENNReal.ofReal (‖B 1 ω‖ ^ 2 - T))
      (fun ω => ENNReal.ofReal (‖B 1 ω‖ ^ 2)) (fun T => (hm.sub_const _).ennreal_ofReal)
      (fun T => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (sub_le_self _ T.cast_nonneg))
      (lintegral_sq_seminorm_ne_top (p := normSeminorm ℝ H) hB continuous_norm)
      (ae_of_all _ fun ω => ?_)
    · rwa [lintegral_zero] at h
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (‖B 1 ω‖ ^ 2)
      filter_upwards [eventually_ge_atTop K] with T hT
      refine (ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hK.trans ?_))).symm
      exact_mod_cast hT
  obtain ⟨T, hT⟩ := (h1.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < δ ^ 2 / L ^ 2)))).exists
  refine ⟨L ^ 2 * T, ?_⟩
  have h2 := ((tendsto_lintegral_late hB herr hF hmean T.cast_nonneg).comp
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 hL2))).eventually (gt_mem_nhds hT)
  filter_upwards [h2, self_mem_nhdsWithin] with t h3 ht
  rw [Function.comp_apply] at h3
  set G : Ω → ℝ≥0∞ := fun ω => volume (Set.Ioi (T : ℝ) ∩
    {x | √((L ^ 2)⁻¹ * t) < ‖err ⌈x / ((L ^ 2)⁻¹ * t)⌉₊ ω‖}) with hG
  have hGm : Measurable G := measurable_volume_section
    (measurableSet_lt measurable_const (measurable_comp_ceil herr _).norm) _
  have h5 (ω : Ω) : volume (Set.Ioi (L ^ 2 * T) ∩ {x | √t < L * ‖err ⌈x / t⌉₊ ω‖}) =
      ENNReal.ofReal (L ^ 2) * G ω := by
    have h6 : Set.Ioi (L ^ 2 * T) ∩ {x | √t < L * ‖err ⌈x / t⌉₊ ω‖} =
        ((L ^ 2)⁻¹ * ·) ⁻¹' (Set.Ioi (T : ℝ) ∩
          {x | √((L ^ 2)⁻¹ * t) < ‖err ⌈x / ((L ^ 2)⁻¹ * t)⌉₊ ω‖}) := by
      ext x
      rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioi,
        Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_inv_mul_iff₀ hL2,
        mul_div_mul_left _ _ (inv_pos.2 hL2).ne', Real.sqrt_mul (inv_pos.2 hL2).le, Real.sqrt_inv,
        Real.sqrt_sq hL.le, inv_mul_lt_iff₀ hL]
    rw [h6, Real.volume_preimage_mul_left (inv_pos.2 hL2).ne', inv_inv, abs_of_pos hL2]
  simp only [h5]
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have h6 : {ω | ENNReal.ofReal δ < ENNReal.ofReal (L ^ 2) * G ω} ⊆
      {ω | ENNReal.ofReal δ ≤ ENNReal.ofReal (L ^ 2) * G ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  refine (measure_mono h6).trans ((meas_ge_le_lintegral_div (hGm.const_mul _).aemeasurable hδ'
    ENNReal.ofReal_ne_top).trans ?_)
  refine ENNReal.div_le_of_le_mul ?_
  rw [lintegral_const_mul _ hGm, ← ENNReal.ofReal_mul hδ.le]
  refine (mul_le_mul_right h3.le _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hL2.le]
  congr 1
  field_simp

end Mean

section Remainder




def IsUniformRemainder (μ : Measure Ω) (R : ℕ → Ω → H) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun m : ℕ => μ {ω | ∃ n, m ≤ n ∧ δ < √(m : ℝ) * ‖R n ω‖}) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem IsUniformRemainder.tendstoInMeasure (hR : IsUniformRemainder μ R) :
    TendstoInMeasure μ (fun (n : ℕ) ω => √(n : ℝ) • R n ω) atTop 0 := by
  refine tendstoInMeasure_iff_norm.2 fun δ hδ => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR (δ / 2) (half_pos hδ))
    (fun n => zero_le) fun n => measure_mono fun ω hω => ⟨n, le_rfl, ?_⟩
  rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hω
  exact (half_lt_self hδ).trans_le hω

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] in
 
theorem HasSmallTail.add (hM : HasSmallTail μ M) (hR : IsUniformRemainder μ R) :
    HasSmallTail μ fun n ω => M n ω + R n ω := by
  intro L hL δ hδ
  obtain ⟨T, hT⟩ := hM (2 * L) (by positivity) (δ / 2) (half_pos hδ)
  have hT0 : 0 < max T 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨max T 1, ?_⟩
  have h1 := ((hR (1 / (2 * L)) (by positivity)).comp (tendsto_ceil_div hT0)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hδ)))
  filter_upwards [hT, h1, self_mem_nhdsWithin] with t h2 h3 ht
  have ht' : 0 < t := ht
  have hsub : {ω | ENNReal.ofReal δ < volume (Set.Ioi (max T 1) ∩
      {x | √t < L * ‖M ⌈x / t⌉₊ ω + R ⌈x / t⌉₊ ω‖})} ⊆
        {ω | ENNReal.ofReal (δ / 2) < volume (Set.Ioi T ∩ {x | √t < 2 * L * ‖M ⌈x / t⌉₊ ω‖})} ∪
          {ω | ∃ n, ⌈max T 1 / t⌉₊ ≤ n ∧ 1 / (2 * L) < √(⌈max T 1 / t⌉₊ : ℝ) * ‖R n ω‖} := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt] at hcon
    obtain ⟨h4, h5⟩ := hcon
    rw [Set.mem_ofPred_eq] at hω
    refine absurd hω (not_lt.2 ((measure_mono ?_).trans
      (h4.trans (ENNReal.ofReal_le_ofReal (half_le_self hδ.le)))))
    rintro x ⟨hx, hx2⟩
    have hx' : max T 1 < x := hx
    refine ⟨(le_max_left _ _).trans_lt hx', ?_⟩
    have h6 : ¬ 1 / (2 * L) < √(⌈max T 1 / t⌉₊ : ℝ) * ‖R ⌈x / t⌉₊ ω‖ := fun h =>
      h5 ⟨_, Nat.ceil_mono (div_le_div_of_nonneg_right hx'.le ht'.le), h⟩
    have h7 : 1 / √t ≤ √(⌈max T 1 / t⌉₊ : ℝ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (le_max_right _ _) ht'.le).trans
        (Nat.le_ceil _))
    have hs : 0 < √t := Real.sqrt_pos.2 ht'
    have h8 : 2 * L * ‖R ⌈x / t⌉₊ ω‖ ≤ √t := by
      have h9 := (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans (not_lt.1 h6)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hs (by positivity)] at h9
      linarith
    have h10 : √t < L * ‖M ⌈x / t⌉₊ ω + R ⌈x / t⌉₊ ω‖ := hx2
    have h11 := mul_le_mul_of_nonneg_left (norm_add_le (M ⌈x / t⌉₊ ω) (R ⌈x / t⌉₊ ω)) hL.le
    change √t < 2 * L * ‖M ⌈x / t⌉₊ ω‖
    linarith
  refine (measure_mono hsub).trans
    ((measure_union_le _ _).trans ((add_le_add h2 h3.le).trans_eq ?_))
  rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

omit [CompleteSpace H] in
 
theorem HasPathLimit.add (hM : HasPathLimit μ M ν B) (hMm : ∀ n, Measurable (M n))
    (hRm : ∀ n, Measurable (R n))
    (hR : TendstoInMeasure μ (fun (n : ℕ) ω => √(n : ℝ) • R n ω) atTop 0) :
    HasPathLimit μ (fun n ω => M n ω + R n ω) ν B := by
  intro k x hx h0
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hM k x hx h0) ?_ fun t =>
    (Measurable.of_eval fun j => ((hMm _).add (hRm _)).const_smul _).aemeasurable
  refine tendstoInMeasure_iff_norm.2 fun δ hδ => ?_
  have hj (j : Fin k) : Tendsto (fun t : ℝ =>
      μ {ω | δ ≤ ‖(√t * (⌈x j / t⌉₊ : ℝ)) • R ⌈x j / t⌉₊ ω‖}) (𝓝[>] 0) (𝓝 0) := by
    have hK : 0 < x j + 1 := by linarith [h0 j]
    have h1 := (tendstoInMeasure_iff_norm.1 hR (δ / √(x j + 1))
      (div_pos hδ (Real.sqrt_pos.2 hK))).comp (tendsto_ceil_div (h0 j))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun t => zero_le) ?_
    filter_upwards [(tendsto_ceil_div_mul (h0 j)).eventually (gt_mem_nhds (lt_add_one (x j))),
      self_mem_nhdsWithin] with t h2 ht
    refine measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [Pi.zero_apply, sub_zero, div_le_iff₀' (Real.sqrt_pos.2 hK)]
    have h3 : √t * (⌈x j / t⌉₊ : ℝ) = √((⌈x j / t⌉₊ : ℝ) * t) * √(⌈x j / t⌉₊ : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_right_comm,
        Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
    rw [h3, mul_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hω
    exact hω.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2.le) (norm_nonneg _))
  have h4 := tendsto_finsetSum Finset.univ fun j _ => hj j
  rw [Finset.sum_const_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun t => zero_le)
    fun t => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  rw [Set.mem_iUnion]
  by_contra hcon
  rw [not_exists] at hcon
  refine absurd hω (not_le.2 ((pi_norm_lt_iff hδ).2 fun j => ?_))
  have h5 := hcon j
  rw [Set.mem_ofPred_eq, not_le] at h5
  have h6 : (√t * (⌈x j / t⌉₊ : ℝ)) • (M ⌈x j / t⌉₊ ω + R ⌈x j / t⌉₊ ω) -
      (√t * (⌈x j / t⌉₊ : ℝ)) • M ⌈x j / t⌉₊ ω = (√t * (⌈x j / t⌉₊ : ℝ)) • R ⌈x j / t⌉₊ ω := by
    rw [smul_add, add_sub_cancel_left]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [h6]
  exact h5

end Remainder

end CovarianceLoss.ExceedanceLimit
