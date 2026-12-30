import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.GaussianInterval.Wasserstein
import CovarianceLoss.Interior.GaussianNorm
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure














namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology Pointwise

section Radius

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]



noncomputable def ballRadius (M : Measure H) (c : H) (α : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ 1 - α ≤ M.real {z | ‖z - c‖ ≤ r}}

 
noncomputable def normQuantile (L : Measure H) (α : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ 1 - α ≤ normCDF L r}

theorem normCDF_of_neg {L : Measure H} {r : ℝ} (hr : r < 0) : normCDF L r = 0 := by
  have h : {x : H | ‖x‖ ≤ r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => not_le.2 hr ((norm_nonneg x).trans hx)
  rw [normCDF, h, measureReal_empty]

variable [BorelSpace H] {α : ℝ}

 
theorem normQuantile_le_iff {L : Measure H} [IsProbabilityMeasure L]
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) : normQuantile L α ≤ t ↔ 1 - α ≤ normCDF L t := by
  have hm : Measurable fun x : H => ‖x‖ := by fun_prop
  have : IsProbabilityMeasure (L.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hiff (t : ℝ) : lawQuantile (L.map fun x => ‖x‖) (1 - α) ≤ t ↔ 1 - α ≤ normCDF L t := by
    rw [lawQuantile_le_iff _ (by linarith [hα.2]) (by linarith [hα.1]), normCDF_eq_real_map]
  have h0 : 0 ≤ lawQuantile (L.map fun x => ‖x‖) (1 - α) := by
    by_contra! h
    have h1 := (hiff _).1 le_rfl
    rw [normCDF_of_neg h] at h1
    linarith [hα.2]
  have h1 : {r : ℝ | 0 ≤ r ∧ 1 - α ≤ normCDF L r} =
      Set.Ici (lawQuantile (L.map fun x => ‖x‖) (1 - α)) := by
    ext r
    rw [Set.mem_ofPred_eq, Set.mem_Ici, hiff]
    exact ⟨fun h => h.2, fun h => ⟨h0.trans ((hiff r).2 h), h⟩⟩
  rw [normQuantile, h1, csInf_Ici, hiff]



theorem normQuantile_map [NormedSpace ℝ H] {M : Measure H} {c : H} {s : ℝ} (hs : 0 < s)
    [IsProbabilityMeasure M] : normQuantile (M.map fun z => s • (z - c)) α =
      s * ballRadius M c α := by
  have hm : Measurable fun z : H => s • (z - c) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have h1 (r : ℝ) : normCDF (M.map fun z => s • (z - c)) (s * r) =
      M.real {z | ‖z - c‖ ≤ r} := by
    rw [normCDF, map_measureReal_apply hm (measurableSet_le (by fun_prop) (by fun_prop))]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_iff_right₀ hs
  have h2 : {r : ℝ | 0 ≤ r ∧ 1 - α ≤ normCDF (M.map fun z => s • (z - c)) r} =
      s • {r : ℝ | 0 ≤ r ∧ 1 - α ≤ M.real {z | ‖z - c‖ ≤ r}} := by
    ext r
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      smul_eq_mul, ← h1, mul_inv_cancel_left₀ hs.ne', mul_nonneg_iff_of_pos_left (inv_pos.2 hs)]
  rw [normQuantile, h2, Real.sInf_smul_of_nonneg hs.le, smul_eq_mul, ballRadius]

end Radius

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]

section Quantile

variable [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] {γ : Measure H}
  [IsGaussian γ] {α : ℝ}

omit [CompleteSpace H] [SecondCountableTopology H] in
 
theorem normCDF_lt (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t < normQuantile γ α) :
    normCDF γ t < 1 - α :=
  not_le.1 fun h => not_lt.2 ((normQuantile_le_iff hα t).2 h) ht

 
theorem normCDF_normQuantile (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : normCDF γ (normQuantile γ α) = 1 - α := by
  refine le_antisymm ?_ ((normQuantile_le_iff hα _).1 le_rfl)
  have h1 : Tendsto (normCDF γ) (𝓝[<] (normQuantile γ α)) (𝓝 (normCDF γ (normQuantile γ α))) :=
    ((continuous_normCDF hγ hγ0).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (normCDF_lt hα ht).le

 
theorem normQuantile_pos (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < normQuantile γ α := by
  by_contra! h
  have h1 := (normQuantile_le_iff hα 0).1 h
  rw [normCDF_zero hγ hγ0] at h1
  linarith [hα.2]

 
theorem lt_normCDF (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : normQuantile γ α < t) : 1 - α < normCDF γ t := by
  have h0 := normQuantile_pos hγ hγ0 hα
  rw [← normCDF_normQuantile hγ hγ0 hα]
  exact strictMonoOn_normCDF hγ hγ0 h0.le (h0.trans ht).le ht

 
theorem normCDF_eq_iff (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} : normCDF γ t = 1 - α ↔ t = normQuantile γ α := by
  refine ⟨fun h => ?_, fun h => h ▸ normCDF_normQuantile hγ hγ0 hα⟩
  rcases lt_trichotomy t (normQuantile γ α) with h1 | h1 | h1
  · exact absurd h (normCDF_lt hα h1).ne
  · exact h1
  · exact absurd h (lt_normCDF hγ hγ0 hα h1).ne'

end Quantile

section Conditional

variable {μ ν : Measure H} {t ε : ℝ}

 
theorem measure_norm_le_of_transport [SecondCountableTopology H] (hε : 0 < ε) {c : ℝ≥0∞}
    (h : quadraticTransportSq μ ν < c) :
    μ {x | ‖x‖ ≤ t} ≤ ν {x | ‖x‖ ≤ t + ε} + c / ENNReal.ofReal (ε ^ 2) ∧
      ν {x | ‖x‖ ≤ t} ≤ μ {x | ‖x‖ ≤ t + ε} + c / ENNReal.ofReal (ε ^ 2) := by
  simp only [quadraticTransportSq, iInf_lt_iff] at h
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  have hball (r : ℝ) : MeasurableSet {x : H | ‖x‖ ≤ r} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hd : π {z | ε ≤ ‖z.1 - z.2‖} ≤ c / ENNReal.ofReal (ε ^ 2) := by
    refine (measure_mono fun z hz => ?_).trans ((meas_ge_le_lintegral_div
      (((measurable_edist (α := H)).pow_const 2).aemeasurable (μ := π)) h0
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h3.le _))
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hz 2)
  constructor
  · calc μ {x | ‖x‖ ≤ t} = π {z | ‖z.1‖ ≤ t} := by
          rw [← h1, Measure.map_apply measurable_fst (hball t)]
          rfl
      _ ≤ π ({z | ‖z.2‖ ≤ t + ε} ∪ {z | ε ≤ ‖z.1 - z.2‖}) := measure_mono fun z hz => by
          by_contra h4
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h4 hz
          linarith [norm_sub_norm_le z.2 z.1, norm_sub_rev z.1 z.2, h4.1, h4.2]
      _ ≤ π {z | ‖z.2‖ ≤ t + ε} + π {z | ε ≤ ‖z.1 - z.2‖} := measure_union_le _ _
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) hd
          rw [← h2, Measure.map_apply measurable_snd (hball _)]
          rfl
  · calc ν {x | ‖x‖ ≤ t} = π {z | ‖z.2‖ ≤ t} := by
          rw [← h2, Measure.map_apply measurable_snd (hball t)]
          rfl
      _ ≤ π ({z | ‖z.1‖ ≤ t + ε} ∪ {z | ε ≤ ‖z.1 - z.2‖}) := measure_mono fun z hz => by
          by_contra h4
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h4 hz
          linarith [norm_sub_norm_le z.1 z.2, h4.1, h4.2]
      _ ≤ π {z | ‖z.1‖ ≤ t + ε} + π {z | ε ≤ ‖z.1 - z.2‖} := measure_union_le _ _
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) hd
          rw [← h1, Measure.map_apply measurable_fst (hball _)]
          rfl

 
theorem normCDF_le_of_boundedLipschitz [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hε : 0 < ε) (hε1 : ε ≤ 1) {D : ℝ} (h : ∀ f : H → ℝ, (∀ x, |f x| ≤ 1) → LipschitzWith 1 f →
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ D) :
    normCDF μ t ≤ normCDF ν (t + ε) + D / ε ∧ normCDF ν t ≤ normCDF μ (t + ε) + D / ε := by
  set f : H → ℝ := fun x => max 0 (min ε (t + ε - ‖x‖)) with hf
  have hball (r : ℝ) : MeasurableSet {x : H | ‖x‖ ≤ r} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hf0 (x : H) : 0 ≤ f x := le_max_left _ _
  have hf1 (x : H) : f x ≤ ε := max_le hε.le (min_le_left _ _)
  have habs (x : H) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (hf0 x)]
    exact (hf1 x).trans hε1
  have hlip : LipschitzWith 1 f := by
    refine ((LipschitzWith.of_le_add fun x y => ?_).const_min ε).const_max 0
    linarith [norm_sub_norm_le y x, dist_eq_norm x y, norm_sub_rev x y]
  have hfm : Measurable f := hlip.continuous.measurable
  have hint (ρ : Measure H) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ habs)
  have hlow (ρ : Measure H) [IsProbabilityMeasure ρ] : ε * normCDF ρ t ≤ ∫ x, f x ∂ρ := by
    have h1 : ∫ x, {x : H | ‖x‖ ≤ t}.indicator (fun _ => ε) x ∂ρ = ε * normCDF ρ t := by
      rw [integral_indicator_const _ (hball t), smul_eq_mul, mul_comm]
      rfl
    rw [← h1]
    refine integral_mono ((integrable_const _).indicator (hball t)) (hint ρ) fun x => ?_
    by_cases hx : ‖x‖ ≤ t
    · rw [Set.indicator_of_mem (by exact hx)]
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · rw [Set.indicator_of_notMem (by exact hx)]
      exact hf0 x
  have hupp (ρ : Measure H) [IsProbabilityMeasure ρ] : ∫ x, f x ∂ρ ≤ ε * normCDF ρ (t + ε) := by
    have h1 : ∫ x, {x : H | ‖x‖ ≤ t + ε}.indicator (fun _ => ε) x ∂ρ =
        ε * normCDF ρ (t + ε) := by
      rw [integral_indicator_const _ (hball _), smul_eq_mul, mul_comm]
      rfl
    rw [← h1]
    refine integral_mono (hint ρ) ((integrable_const _).indicator (hball _)) fun x => ?_
    by_cases hx : ‖x‖ ≤ t + ε
    · rw [Set.indicator_of_mem (by exact hx)]
      exact hf1 x
    · rw [Set.indicator_of_notMem (by exact hx)]
      exact max_le le_rfl ((min_le_right _ _).trans (by linarith [not_le.1 hx]))
  have h2 := abs_le.1 (h f habs hlip)
  have h3 (u v : ℝ) (huv : ε * u ≤ ε * v + D) : u ≤ v + D / ε := by
    have h4 : v + D / ε = (ε * v + D) / ε := by field_simp
    rw [h4, le_div_iff₀ hε]
    linarith
  exact ⟨h3 _ _ (by linarith [hlow μ, hupp ν, h2.2]), h3 _ _ (by linarith [hlow ν, hupp μ, h2.1])⟩

end Conditional

section Transfer

variable [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] {γ : Measure H}
  [IsGaussian γ] {α : ℝ} {Ω : Type*} {m : MeasurableSpace Ω} {S : Measure Ω}
  {L : ℕ → Ω → Measure H}



theorem tendstoInMeasure_normCDF_of_forall_le (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (h : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ A : ℕ → Set Ω, Tendsto (fun n => S (A n)) atTop (𝓝 0) ∧
      ∀ n ω, ω ∉ A n → ∀ t, normCDF (L n ω) t ≤ normCDF γ (t + ε) + η ∧
        normCDF γ t ≤ normCDF (L n ω) (t + ε) + η) (t : ℝ) :
    TendstoInMeasure S (fun n ω => normCDF (L n ω) t) atTop fun _ => normCDF γ t := by
  rw [tendstoInMeasure_iff_norm]
  intro τ hτ
  obtain ⟨ε, hε, hc⟩ := Metric.continuous_iff.1 (continuous_normCDF hγ hγ0) t (τ / 2) (half_pos hτ)
  obtain ⟨A, hA, hAL⟩ := h (ε / 2) (τ / 2) (half_pos hε) (half_pos hτ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra hω'
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
  have h1 := (hAL n ω hω' t).1
  have h2 := (hAL n ω hω' (t - ε / 2)).2
  rw [sub_add_cancel] at h2
  have h3 := hc (t + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h4 := hc (t - ε / 2) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  rw [Real.dist_eq, abs_lt] at h3 h4
  refine absurd hω (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith [h3.1, h3.2, h4.1, h4.2]



theorem tendstoInMeasure_normCDF_of_wasserstein [∀ n ω, IsProbabilityMeasure (L n ω)]
    (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hW : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => S {ω | ε ≤ wassersteinTwo (L n ω) γ}) atTop (𝓝 0))
    (t : ℝ) : TendstoInMeasure S (fun n ω => normCDF (L n ω) t) atTop fun _ => normCDF γ t := by
  refine tendstoInMeasure_normCDF_of_forall_le hγ hγ0 (fun ε η hε hη => ?_) t
  have hc : 0 < ENNReal.ofReal (ε ^ 2 * η) := ENNReal.ofReal_pos.2 (by positivity)
  refine ⟨fun n => {ω | ENNReal.ofReal (ε ^ 2 * η) ^ (1 / 2 : ℝ) ≤ wassersteinTwo (L n ω) γ},
    hW _ (ENNReal.rpow_pos hc ENNReal.ofReal_ne_top), fun n ω hω t => ?_⟩
  rw [Set.mem_ofPred_eq, not_le, wassersteinTwo,
    ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hω
  have h1 : ENNReal.ofReal (ε ^ 2 * η) / ENNReal.ofReal (ε ^ 2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨h2, h3⟩ := measure_norm_le_of_transport (t := t) hε hω
  rw [h1] at h2 h3
  have h4 {u v : ℝ≥0∞} (hu : u ≠ ∞) (hv : v ≠ ∞) (huv : u ≤ v + ENNReal.ofReal η) :
      u.toReal ≤ v.toReal + η := by
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hv, ENNReal.ofReal_ne_top⟩) huv
    rwa [ENNReal.toReal_add hv ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h5
  exact ⟨h4 (measure_ne_top _ _) (measure_ne_top _ _) h2,
    h4 (measure_ne_top _ _) (measure_ne_top _ _) h3⟩



theorem tendstoInMeasure_normCDF_of_boundedLipschitz [∀ n ω, IsProbabilityMeasure (L n ω)]
    (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) {D : ℕ → Ω → ℝ}
    (hD : TendstoInMeasure S D atTop 0)
    (hL : ∀ n ω, ∀ f : H → ℝ, (∀ x, |f x| ≤ 1) → LipschitzWith 1 f →
      |∫ x, f x ∂(L n ω) - ∫ x, f x ∂γ| ≤ D n ω) (t : ℝ) :
    TendstoInMeasure S (fun n ω => normCDF (L n ω) t) atTop fun _ => normCDF γ t := by
  refine tendstoInMeasure_normCDF_of_forall_le hγ hγ0 (fun ε η hε hη => ?_) t
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  rw [tendstoInMeasure_iff_norm] at hD
  refine ⟨_, hD (δ * η) (by positivity), fun n ω hω t => ?_⟩
  simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, not_le, Real.norm_eq_abs] at hω
  have h1 : D n ω / δ ≤ η := by
    rw [div_le_iff₀ hδ0, mul_comm]
    exact (le_abs_self _).trans hω.le
  obtain ⟨h2, h3⟩ := normCDF_le_of_boundedLipschitz (t := t) hδ0 (min_le_right _ _) (hL n ω)
  have h4 : t + δ ≤ t + ε := by linarith [min_le_left ε 1]
  exact ⟨h2.trans (add_le_add (monotone_normCDF h4) h1),
    h3.trans (add_le_add (monotone_normCDF h4) h1)⟩

 
theorem tendstoInMeasure_normQuantile [∀ n ω, IsProbabilityMeasure (L n ω)]
    (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL : ∀ t, TendstoInMeasure S (fun n ω => normCDF (L n ω) t) atTop fun _ => normCDF γ t) :
    TendstoInMeasure S (fun n ω => normQuantile (L n ω) α) atTop fun _ => normQuantile γ α := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 := lt_normCDF hγ hγ0 hα (lt_add_of_pos_right (normQuantile γ α) (half_pos hε))
  have h2 := normCDF_lt (γ := γ) hα (sub_lt_self (normQuantile γ α) hε)
  have h3 := (tendstoInMeasure_iff_norm.1 (hL (normQuantile γ α + ε / 2)) _ (sub_pos.2 h1)).add
    (tendstoInMeasure_iff_norm.1 (hL (normQuantile γ α - ε)) _ (sub_pos.2 h2))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, le_abs] at hω
  rcases hω with h | h
  · left
    have h4 : ¬ 1 - α ≤ normCDF (L n ω) (normQuantile γ α + ε / 2) := fun h5 => by
      linarith [(normQuantile_le_iff hα _).2 h5]
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · right
    have h4 := (normQuantile_le_iff (L := L n ω) hα (normQuantile γ α - ε)).1 (by linarith)
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)

variable [IsProbabilityMeasure S] {Z : ℕ → Ω → H}

 
theorem tendsto_measure_norm_le (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hZ : TendstoInDistribution Z atTop id (fun _ => S) γ) (t : ℝ) :
    Tendsto (fun n => S.real {ω | ‖Z n ω‖ ≤ t}) atTop (𝓝 (normCDF γ t)) := by
  have hball : MeasurableSet {x : H | ‖x‖ ≤ t} := measurableSet_le (by fun_prop) (by fun_prop)
  have h1 : γ (frontier {x : H | ‖x‖ ≤ t}) = 0 := by
    have h2 : {x : H | ‖x‖ ≤ t} = Metric.closedBall 0 t := by
      ext x
      simp
    rw [h2]
    refine measure_mono_null (Metric.frontier_closedBall_subset_sphere.trans fun x hx => ?_)
      (measure_norm_eq hγ hγ0 t)
    simpa using hx
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hZ.tendsto
    (E := {x : H | ‖x‖ ≤ t}) (by simpa using h1)
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h3
  have h4 := (ENNReal.tendsto_toReal (measure_ne_top γ _)).comp h3
  refine h4.congr fun n => ?_
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n) hball]
  rfl

 
theorem tendsto_measure_norm_le_radius (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hZ : TendstoInDistribution Z atTop id (fun _ => S) γ) {ρ : ℕ → Ω → ℝ} {q : ℝ}
    (hρ : TendstoInMeasure S ρ atTop fun _ => q) :
    Tendsto (fun n => S.real {ω | ‖Z n ω‖ ≤ ρ n ω}) atTop (𝓝 (normCDF γ q)) := by
  have hc := (continuous_normCDF hγ hγ0).tendsto q
  rw [Metric.tendsto_nhds_nhds] at hc
  rw [Metric.tendsto_atTop]
  intro τ hτ
  obtain ⟨ε, hε, hF⟩ := hc (τ / 2) (half_pos hτ)
  have h1 := tendsto_measure_norm_le hγ hγ0 hZ (q + ε / 2)
  have h2 := tendsto_measure_norm_le hγ hγ0 hZ (q - ε / 2)
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendstoInMeasure_iff_norm.1 hρ (ε / 2) (half_pos hε))
  rw [ENNReal.toReal_zero] at h3
  have h4 := hF (x := q + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h5 := hF (x := q - ε / 2) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  rw [Real.dist_eq, abs_lt] at h4 h5
  have hq1 : normCDF γ (q + ε / 2) < normCDF γ q + τ / 2 := by linarith
  have hq2 : normCDF γ q - τ / 2 < normCDF γ (q - ε / 2) := by linarith
  have h6 := (h1.eventually_lt_const hq1).and
    ((h2.eventually_const_lt hq2).and (h3.eventually_lt_const (half_pos hτ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h6
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h7, h8, h9⟩ := hN n hn
  rw [Function.comp_apply, ← measureReal_def] at h9
  have h10 : S.real {ω | ‖Z n ω‖ ≤ ρ n ω} ≤
      S.real {ω | ‖Z n ω‖ ≤ q + ε / 2} + S.real {ω | ε / 2 ≤ ‖ρ n ω - q‖} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at h hω
    linarith [h.1, le_abs_self (ρ n ω - q)]
  have h11 : S.real {ω | ‖Z n ω‖ ≤ q - ε / 2} ≤
      S.real {ω | ‖Z n ω‖ ≤ ρ n ω} + S.real {ω | ε / 2 ≤ ‖ρ n ω - q‖} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at h hω
    linarith [h.1, neg_abs_le (ρ n ω - q)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith







theorem gaussian_coverage_limit {γ' : Measure H} [IsGaussian γ'] (hγ : ∫ x, x ∂γ = 0)
    (hγ0 : γ ≠ Measure.dirac 0) (hγ' : ∫ x, x ∂γ' = 0) (hγ0' : γ' ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ → Ω → Measure H} [∀ n ω, IsProbabilityMeasure (M n ω)]
    {θ : ℕ → Ω → H} {θ₀ : H} {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hL : ∀ t, TendstoInMeasure S
      (fun n ω => normCDF ((M n ω).map fun z => s n • (z - θ n ω)) t) atTop fun _ => normCDF γ t)
    (hZ : TendstoInDistribution (fun n ω => s n • (θ n ω - θ₀)) atTop id (fun _ => S) γ') :
    TendstoInMeasure S (fun n ω => s n * ballRadius (M n ω) (θ n ω) α) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => S.real {ω | ‖θ n ω - θ₀‖ ≤ ballRadius (M n ω) (θ n ω) α}) atTop
        (𝓝 (normCDF γ' (normQuantile γ α))) := by
  have hm (n : ℕ) (ω : Ω) : Measurable fun z : H => s n • (z - θ n ω) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hprob (n : ℕ) (ω : Ω) : IsProbabilityMeasure ((M n ω).map fun z => s n • (z - θ n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n ω).aemeasurable).2 inferInstance
  have h1 := tendstoInMeasure_normQuantile hγ hγ0 hα hL
  have h2 : TendstoInMeasure S (fun n ω => s n * ballRadius (M n ω) (θ n ω) α) atTop
      fun _ => normQuantile γ α := by
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr' ?_
    filter_upwards [hs] with n hn
    simp only [normQuantile_map hn]
  refine ⟨h2, (tendsto_measure_norm_le_radius hγ' hγ0' hZ h2).congr' ?_⟩
  filter_upwards [hs] with n hn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hn.le]
  exact mul_le_mul_iff_right₀ hn








theorem gaussian_coverage_transfer (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ → Ω → Measure H} [∀ n ω, IsProbabilityMeasure (M n ω)]
    {θ : ℕ → Ω → H} {θ₀ : H} {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hL : ∀ t, TendstoInMeasure S
      (fun n ω => normCDF ((M n ω).map fun z => s n • (z - θ n ω)) t) atTop fun _ => normCDF γ t)
    (hZ : TendstoInDistribution (fun n ω => s n • (θ n ω - θ₀)) atTop id (fun _ => S) γ) :
    TendstoInMeasure S (fun n ω => s n * ballRadius (M n ω) (θ n ω) α) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => S.real {ω | ‖θ n ω - θ₀‖ ≤ ballRadius (M n ω) (θ n ω) α}) atTop
        (𝓝 (1 - α)) := by
  have h := gaussian_coverage_limit hγ hγ0 hγ hγ0 hα hs hL hZ
  rwa [normCDF_normQuantile hγ hγ0 hα] at h

end Transfer

end CovarianceLoss.Interior
