import CovarianceLoss.GaussianInterval.LocalCoverage








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology



theorem exists_abs_lawQuantile_sub_lt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      wassersteinTwo ρ (gaussianReal 0 1) < δ → |lawQuantile ρ p - normalQuantile p| < η := by
  set z := normalQuantile p with hz
  have hpz : stdCDF z = p := stdCDF_normalQuantile hp.1 hp.2
  set p₁ := stdCDF (z + η / 2) with hp₁
  set p₀ := stdCDF (z - η / 2) with hp₀
  have h1 : p < p₁ := by
    rw [← hpz]
    exact strictMono_stdCDF (by linarith)
  have h0 : p₀ < p := by
    rw [← hpz]
    exact strictMono_stdCDF (by linarith)
  set k := min (p₁ - p) (p - p₀) with hk
  have hk0 : 0 < k := lt_min (sub_pos.mpr h1) (sub_pos.mpr h0)
  refine ⟨ENNReal.ofReal (k * (η / 2) ^ 2) ^ (1 / 2 : ℝ),
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top,
    fun ρ _ hρ => ?_⟩
  by_contra hcon
  rw [not_lt, le_abs] at hcon
  refine absurd hρ (not_lt.mpr ?_)
  rw [wassersteinTwo]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [quadraticTransportSq_eq_lintegral_lawQuantile, lawQuantile_gaussianReal]
  have hbound : ∀ a b : ℝ, k ≤ b - a → Icc a b ⊆ Ioo (0 : ℝ) 1 →
      (∀ q ∈ Icc a b, (η / 2) ^ 2 ≤ (lawQuantile ρ q - normalQuantile q) ^ 2) →
      ENNReal.ofReal (k * (η / 2) ^ 2) ≤ ∫⁻ q in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((lawQuantile ρ q - normalQuantile q) ^ 2) := by
    intro a b hab hsub hq
    calc ENNReal.ofReal (k * (η / 2) ^ 2)
        ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal ((η / 2) ^ 2) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
            mul_comm ((η / 2) ^ 2)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab (by positivity))
      _ ≤ ∫⁻ q in Icc a b, ENNReal.ofReal ((lawQuantile ρ q - normalQuantile q) ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun q hq' => ENNReal.ofReal_le_ofReal (hq q hq')
      _ ≤ _ := lintegral_mono_set hsub
  rcases hcon with hcon | hcon
  · refine hbound p p₁ (min_le_left _ _)
      (fun q hq => ⟨hp.1.trans_le hq.1, hq.2.trans_lt (stdCDF_lt_one _)⟩) fun q hq => ?_
    have hq0 : 0 < q := hp.1.trans_le hq.1
    have hq1 : q < 1 := hq.2.trans_lt (stdCDF_lt_one _)
    have h2 : lawQuantile ρ p ≤ lawQuantile ρ q := lawQuantile_mono ρ hp.1 hq.1 hq1
    have h3 : normalQuantile q ≤ z + η / 2 := (normalQuantile_le_iff hq0 hq1).mpr hq.2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine hbound p₀ p (min_le_right _ _)
      (fun q hq => ⟨(stdCDF_pos _).trans_le hq.1, hq.2.trans_lt hp.2⟩) fun q hq => ?_
    have hq0 : 0 < q := (stdCDF_pos _).trans_le hq.1
    have hq1 : q < 1 := hq.2.trans_lt hp.2
    have h2 : lawQuantile ρ q ≤ lawQuantile ρ p := lawQuantile_mono ρ hq0 hq.2 hp.2
    have h3 : z - η / 2 ≤ normalQuantile q := by
      rw [← strictMono_stdCDF.le_iff_le, stdCDF_normalQuantile hq0 hq1]
      exact hq.1
    rw [← neg_sq (lawQuantile ρ q - normalQuantile q)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

 
theorem exists_halfWidthSq_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧ ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      wassersteinTwo ρ (gaussianReal 0 1) < δ → halfWidthSq ρ < 1 + ε := by
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e : ℝ≥0∞) ≤ ε := by
    obtain ⟨e, he0, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    exact ⟨e, by exact_mod_cast he0, heε.le⟩
  set d : ℝ≥0 := min 1 (e / 4) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  refine ⟨d, by exact_mod_cast hd0, ENNReal.coe_ne_top, fun ρ _ hρ => ?_⟩
  have h1 := halfWidthSq_rpow_le ρ (gaussianReal 0 1)
  rw [halfWidthSq_gaussianReal, ENNReal.one_rpow] at h1
  have h2 : halfWidthSq ρ ≤ (1 + (d : ℝ≥0∞)) ^ 2 := by
    have h3 := ENNReal.rpow_le_rpow (h1.trans (add_le_add_right hρ.le 1)) (zero_le_two (α := ℝ))
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_ofNat] at h3
  refine h2.trans_lt (lt_of_lt_of_le ?_ (add_le_add_right heε 1))
  have h4 : (1 + d) ^ 2 < 1 + e := by
    have h5 : (d : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℝ≥0) (e / 4)
    have h6 : (d : ℝ) ≤ e / 4 := by exact_mod_cast min_le_right (1 : ℝ≥0) (e / 4)
    have h7 : (0 : ℝ) < d := by exact_mod_cast hd0
    rw [← NNReal.coe_lt_coe]
    push_cast
    nlinarith
  exact_mod_cast h4

variable {E : Type*} [MeasurableSpace E]

section Reverse

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]

omit [IsProbabilityMeasure P] in
theorem measurable_empiricalErrorLaw_dist (κ : ∀ n, Kernel (Fin n → E) ℝ)
    [∀ n, IsMarkovKernel (κ n)] (hf : Measurable f) (v : ℝ≥0) (n : ℕ) :
    Measurable fun x => wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 v) :=
  Measurable.comp
    (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ))
    (f := fun x => (((κ n x).map fun y => √n * (y - empMean f n x)).toProbabilityMeasure,
      (gaussianReal 0 v).toProbabilityMeasure))
    measurable_wassersteinTwo
    ((measurable_rescale (κ n) (√n) (measurable_empMean hf n)).prodMk measurable_const)

omit [IsProbabilityMeasure P] in
 
theorem vanishes_width (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1) := by
  intro ε hε
  obtain ⟨δ, hδ0, hδt, hδ⟩ := exists_halfWidthSq_lt hε
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hσ0 : ENNReal.ofReal √Var[f; P] ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlim (ENNReal.ofReal √Var[f; P] * δ) (ENNReal.mul_pos hσ0 hδ0.ne'))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hpos
  refine measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  rw [wassersteinTwo_empiricalErrorLaw hv]
  refine mul_le_mul_right ?_ _
  by_contra hcon
  have h1 := not_le.mp hcon
  have ha : 0 < √(n : ℝ) / √Var[f; P] :=
    div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hpos)) hs
  have hp : IsProbabilityMeasure ((κ n (samplePrefix n ω)).map fun y =>
      √n / √Var[f; P] * (y - empMean f n (samplePrefix n ω))) := inferInstance
  have h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂((κ n (samplePrefix n ω)).map fun y =>
      √n / √Var[f; P] * (y - empMean f n (samplePrefix n ω))) ≠ ∞ := by
    have h3 := second_moment_rpow_le ((κ n (samplePrefix n ω)).map fun y =>
      √n / √Var[f; P] * (y - empMean f n (samplePrefix n ω))) (gaussianReal 0 1)
    have h4 : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 1)) ≠ ∞ := by
      have h5 : ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have h6 := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral (by fun_prop)] at h6
        simpa using h6
      have h7 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal h7 (ae_of_all _ fun y => sq_nonneg y)]
      exact ENNReal.ofReal_ne_top
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), top_le_iff, ENNReal.add_eq_top] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
    · exact absurd h3 (h1.trans hδt.lt_top).ne
  have h3 := hδ _ h1
  rw [halfWidthSq_rescale_eq_reportedWidth _ hv hpos _
    (lintegral_sq_ne_top_of_rescale _ ha _ h2)] at h3
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, le_tsub_one_iff hε] at hω
  exact absurd hω (not_le.mpr h3)



theorem tendsto_coverageProb (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal))
    {h : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |h n| ≤ M) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f κ n (h n) α) atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
  have hg := isBoundedScore_score hf hB hv
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hσ0 : ENNReal.ofReal √Var[f; P] ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  set z := normalQuantile (1 - α / 2) with hz
  have hz' : normalQuantile (α / 2) = -z := by
    rw [hz, normalQuantile_one_sub (by linarith [hα.1]) (by linarith [hα.2]), neg_neg]
  have hzF : stdCDF z = 1 - α / 2 :=
    stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])
  have hz0 : 0 < z := by
    rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_zero, hzF]
    linarith [hα.2]
  set ρ : ∀ n, (Fin n → E) → Measure ℝ := fun n x =>
    (κ n x).map fun y => √n / √Var[f; P] * (y - empMean f n x) with hρ
  have hρp : ∀ n x, IsProbabilityMeasure (ρ n x) := fun n x => by
    rw [hρ]
    infer_instance
  set Q : ∀ n, Measure (Fin n → E) := fun n =>
    Measure.pi fun _ : Fin n => localTilt P (score P f) n (h n) with hQ
  have hmass : ∀ c : ℝ, 0 ≤ c → gaussianReal 0 1 (Icc (-c) c) = ENNReal.ofReal (2 * stdCDF c - 1) :=
    fun c hc => by
      have h1 := gaussianReal_real_Icc_centered 0 one_ne_zero hc
      rw [zero_sub, zero_add] at h1
      rw [← ofReal_measureReal (measure_ne_top _ _), h1]
      simp
  have hsum : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n =>
      Q n {x | scoreSum (score P f) n x - h n ∈ Icc (-c) c}) atTop
      (𝓝 (ENNReal.ofReal (2 * stdCDF c - 1))) := fun c hc => by
    rw [← hmass c hc]
    refine hg.tendsto_measure_scoreSum hM measurableSet_Icc ?_
    rw [frontier_Icc (by linarith)]
    have hna := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact (Set.toFinite _).measure_zero _
  have hcover : ∀ᶠ n in atTop, ∀ x : Fin n → E,
      (∫ y, f y ∂(localTilt P (score P f) n (h n)) ∈ equalTailed (κ n x) α ↔
        lawQuantile (ρ n x) (α / 2) ≤ h n - scoreSum (score P f) n x ∧
          h n - scoreSum (score P f) n x ≤ lawQuantile (ρ n x) (1 - α / 2)) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (M ^ 2 * (2 * B / √Var[f; P]) ^ 2), eventually_gt_atTop 0] with n hn hpos x
    have hhn : h n ^ 2 * (2 * B / √Var[f; P]) ^ 2 ≤ n := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hn
      rw [← sq_abs (h n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
    have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    have ha : 0 < √(n : ℝ) / √Var[f; P] := div_pos hn0 hs
    have he : h n - scoreSum (score P f) n x = √n / √Var[f; P] *
        (∫ y, f y ∂(localTilt P (score P f) n (h n)) - empMean f n x) := by
      rw [integral_localTilt hf hB hv hhn, scoreSum_score hpos]
      field_simp
      ring
    rw [he, hρ, lawQuantile_rescale _ ha _ ⟨by linarith [hα.1], by linarith [hα.2]⟩,
      lawQuantile_rescale _ ha _ ⟨by linarith [hα.2], by linarith [hα.1]⟩,
      mul_le_mul_iff_right₀ ha, mul_le_mul_iff_right₀ ha, sub_le_sub_iff_right,
      sub_le_sub_iff_right, equalTailed, mem_Icc]
  have hexc : ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n =>
      Q n {x | δ ≤ wassersteinTwo (ρ n x) (gaussianReal 0 1)}) atTop (𝓝 0) := by
    intro δ hδ
    refine hg.tendsto_measure_localTilt_zero hM ?_
    have h1 := (vanishesInProbability_iff
      (measurable_empiricalErrorLaw_dist κ hf Var[f; P].toNNReal)).mp hlim
      (ENNReal.ofReal √Var[f; P] * δ) (ENNReal.mul_pos hσ0 hδ.ne')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    rw [mem_ofPred_eq] at hx ⊢
    rw [wassersteinTwo_empiricalErrorLaw hv]
    exact mul_le_mul_right hx _
  have hsand : ∀ η : ℝ, 0 < η → ∃ A : ∀ n, Set (Fin n → E),
      Tendsto (fun n => Q n (A n)) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        Q n {x | scoreSum (score P f) n x - h n ∈ Icc (-(z - η)) (z - η)} ≤
          coverageProb P f κ n (h n) α + Q n (A n) ∧
        coverageProb P f κ n (h n) α ≤
          Q n {x | scoreSum (score P f) n x - h n ∈ Icc (-(z + η)) (z + η)} + Q n (A n) := by
    intro η hη
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_abs_lawQuantile_sub_lt (p := α / 2)
      ⟨by linarith [hα.1], by linarith [hα.2]⟩ hη
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_abs_lawQuantile_sub_lt (p := 1 - α / 2)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩ hη
    refine ⟨fun n => {x | min δ₁ δ₂ ≤ wassersteinTwo (ρ n x) (gaussianReal 0 1)},
      hexc _ (lt_min hδ₁ hδ₂), ?_⟩
    filter_upwards [hcover] with n hn
    have hq : ∀ x, x ∉ {x | min δ₁ δ₂ ≤ wassersteinTwo (ρ n x) (gaussianReal 0 1)} →
        |lawQuantile (ρ n x) (α / 2) + z| < η ∧ |lawQuantile (ρ n x) (1 - α / 2) - z| < η := by
      intro x hx
      rw [mem_ofPred_eq, not_le] at hx
      have h3 := h1 (ρ n x) (hx.trans_le (min_le_left _ _))
      rw [hz', sub_neg_eq_add] at h3
      exact ⟨h3, h2 (ρ n x) (hx.trans_le (min_le_right _ _))⟩
    constructor
    · refine le_trans (measure_mono fun x hx => ?_) (measure_union_le _ _)
      by_cases hA : x ∈ {x | min δ₁ δ₂ ≤ wassersteinTwo (ρ n x) (gaussianReal 0 1)}
      · exact Or.inr hA
      · refine Or.inl ((hn x).mpr ?_)
        obtain ⟨h3, h4⟩ := hq x hA
        rw [abs_lt] at h3 h4
        rw [mem_ofPred_eq, mem_Icc] at hx
        constructor <;> linarith [hx.1, hx.2, h3.1, h3.2, h4.1, h4.2]
    · refine le_trans (measure_mono fun x hx => ?_) (measure_union_le _ _)
      by_cases hA : x ∈ {x | min δ₁ δ₂ ≤ wassersteinTwo (ρ n x) (gaussianReal 0 1)}
      · exact Or.inr hA
      · refine Or.inl ?_
        obtain ⟨h3, h4⟩ := hq x hA
        have h5 := (hn x).mp hx
        rw [abs_lt] at h3 h4
        rw [mem_ofPred_eq, mem_Icc]
        constructor <;> linarith [h5.1, h5.2, h3.1, h3.2, h4.1, h4.2]
  have hlimz : ENNReal.ofReal (1 - α) = ENNReal.ofReal (2 * stdCDF z - 1) := by
    rw [hzF]
    congr 1
    ring
  have hcont : Continuous fun c => ENNReal.ofReal (2 * stdCDF c - 1) :=
    ENNReal.continuous_ofReal.comp ((continuous_stdCDF.const_mul 2).sub continuous_const)
  rw [hlimz]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), b < ENNReal.ofReal (2 * stdCDF (z - η) - 1) := by
      have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (2 * stdCDF (z - η) - 1)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (2 * stdCDF z - 1))) := by
        have h3 := (hcont.comp (continuous_const.sub continuous_id)).tendsto (0 : ℝ)
          (f := fun η : ℝ => ENNReal.ofReal (2 * stdCDF (z - η) - 1))
        simp only [sub_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact h2.eventually (lt_mem_nhds hb)
    obtain ⟨η, ⟨hηb, hη0⟩, hηz⟩ := ((h1.and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hz0))).exists
    obtain ⟨A, hA, hsw⟩ := hsand η hη0
    have h4 := hsum (z - η) (by linarith)
    have h5 := ENNReal.Tendsto.sub h4 hA (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at h5
    filter_upwards [h5.eventually (lt_mem_nhds hηb), hsw] with n h6 h7
    exact h6.trans_le (tsub_le_iff_right.mpr h7.1)
  · have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ENNReal.ofReal (2 * stdCDF (z + η) - 1) < b := by
      have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (2 * stdCDF (z + η) - 1)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (2 * stdCDF z - 1))) := by
        have h3 := (hcont.comp (continuous_const.add continuous_id)).tendsto (0 : ℝ)
          (f := fun η : ℝ => ENNReal.ofReal (2 * stdCDF (z + η) - 1))
        simp only [add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact h2.eventually (gt_mem_nhds hb)
    obtain ⟨η, hηb, hη0⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨A, hA, hsw⟩ := hsand η hη0
    have h4 := hsum (z + η) (by linarith)
    have h5 := h4.add hA
    rw [add_zero] at h5
    filter_upwards [h5.eventually (gt_mem_nhds hηb), hsw] with n h6 h7
    exact h7.2.trans_lt h6



theorem localCoverage_of_vanishes (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    LocalCoverage P f κ (Ioo 0 1) := fun h _ hα =>
  (tendsto_coverageProb hf hB hv hlim (h := fun _ => h) (fun _ => le_rfl) hα).liminf_eq.ge

 
theorem tendsto_iSup_of_forall_seq {S : Set ℝ} {F : ℕ → ℝ → ℝ≥0∞}
    (hseq : ∀ h : ℕ → ℝ, (∀ n, h n ∈ S) → Tendsto (fun n => F n (h n)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ h ∈ S, F n h) atTop (𝓝 0) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set h : ℕ → ℝ := fun n => if hn : ∃ s ∈ S, ε < F n s then hn.choose else s₀ with hh
  have hS : ∀ n, h n ∈ S := fun n => by
    by_cases hn : ∃ s ∈ S, ε < F n s
    · simp only [hh, hn, dite_true]
      exact hn.choose_spec.1
    · simp only [hh, hn, dite_false]
      exact hs₀
  filter_upwards [(hseq h hS).eventually (gt_mem_nhds hε)] with n hn
  refine iSup₂_le fun s hs => ?_
  by_contra hcon
  have hex : ∃ s ∈ S, ε < F n s := ⟨s, hs, not_le.mp hcon⟩
  have h1 : ε < F n (h n) := by
    simp only [hh, hex, dite_true]
    exact hex.choose_spec.2
  exact absurd hn (not_lt.mpr h1.le)



theorem tendsto_iSup_abs_coverageProb_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    Tendsto (fun n => ⨆ h ∈ Icc (-M) M,
      ENNReal.ofReal |(coverageProb P f κ n h α).toReal - (1 - α)|) atTop (𝓝 0) := by
  refine tendsto_iSup_of_forall_seq fun h hh => ?_
  have h1 := tendsto_coverageProb hf hB hv hlim (fun n => abs_le.mpr (hh n)) hα
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  rw [ENNReal.toReal_ofReal (by linarith [hα.2])] at h2
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp ((h2.sub_const (1 - α)).abs)
  rw [sub_self, abs_zero, ENNReal.ofReal_zero] at h3
  exact h3




theorem localCoverage_and_width_iff {K : ℝ≥0}
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1)
    (hdense : Ioo 0 1 ⊆ closure D) :
    (LocalCoverage P f κ D ∧ VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1)) ↔
    VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) :=
  ⟨fun h => vanishes_of_localCoverage hK hf hB hv hD hdense h.1 h.2, fun h =>
    ⟨fun t α hα => localCoverage_of_vanishes hf hB hv h t α (hD hα), vanishes_width hv h⟩⟩

end Reverse

end CovarianceLoss.GaussianInterval
