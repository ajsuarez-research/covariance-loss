import CovarianceLoss.SpectralCollapse.StepSamplingLimit











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Normal

 
theorem mul_stdPDF_le_one (u : ℝ) : u * stdPDF u ≤ 1 := by
  have h1 : u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
    have h2 : u ≤ Real.exp (u ^ 2 / 2) := by
      nlinarith [Real.add_one_le_exp (u ^ 2 / 2), sq_nonneg (u - 1)]
    calc u * Real.exp (-u ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by gcongr
      _ = 1 := by
        rw [← Real.exp_add]
        simp [neg_div]
  have h3 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  rw [stdPDF_eq, mul_left_comm]
  calc (√(2 * Real.pi))⁻¹ * (u * Real.exp (-u ^ 2 / 2)) ≤ (√(2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 := by rwa [mul_one]

 
theorem stdCDF_mul_sub_le {κ y : ℝ} (hκ : 1 ≤ κ) (hy : 0 ≤ y) :
    stdCDF (κ * y) - stdCDF y ≤ κ - 1 := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp
  rcases hy.eq_or_lt with rfl | hy
  · simp only [mul_zero, sub_self]
    linarith
  have hlt : y < κ * y := by nlinarith
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope stdCDF stdPDF hlt continuous_stdCDF.continuousOn
    fun x _ => hasDerivAt_stdCDF x
  have h1 : stdPDF c < stdPDF y := stdPDF_lt_of_sq_lt (by nlinarith [hc.1])
  rw [eq_div_iff (by linarith)] at h
  have h2 := mul_le_mul_of_nonneg_right h1.le (sub_nonneg.2 hlt.le)
  have h3 := mul_le_mul_of_nonneg_left (mul_stdPDF_le_one y) (sub_nonneg.2 hκ.le)
  nlinarith



theorem abs_measureReal_Icc_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {ε : ℝ} (h : ∀ x, |cdf μ x - cdf ν x| ≤ ε)
    {a b : ℝ} (hab : a ≤ b) :
    |μ.real (Set.Icc a b) - ν.real (Set.Icc a b)| ≤ 2 * ε := by
  have hIoc (m : Measure ℝ) [IsProbabilityMeasure m] {s t : ℝ} (hst : s ≤ t) :
      m.real (Set.Ioc s t) = cdf m t - cdf m s := by
    rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 hst) measurableSet_Iic]
  have hν : ν.real (Set.Icc a b) = cdf ν b - cdf ν a := by
    rw [← hIoc ν hab]
    exact measureReal_congr Ioc_ae_eq_Icc.symm
  rw [hν, abs_le]
  constructor
  · have h1 := measureReal_mono (μ := μ) (Set.Ioc_subset_Icc_self (a := a) (b := b))
    rw [hIoc μ hab] at h1
    linarith [(abs_le.1 (h b)).1, (abs_le.1 (h a)).2]
  · have h1 : Tendsto (fun s => cdf ν b - cdf ν s + 2 * ε) (𝓝[<] a)
        (𝓝 (cdf ν b - cdf ν a + 2 * ε)) :=
      (((continuous_const.sub (continuous_cdf_of_nullSingletonClass ν)).add
        continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[<] a, μ.real (Set.Icc a b) ≤ cdf ν b - cdf ν s + 2 * ε := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h3 := measureReal_mono (μ := μ)
        (show Set.Icc a b ⊆ Set.Ioc s b from fun x hx => ⟨lt_of_lt_of_le hs hx.1, hx.2⟩)
      rw [hIoc μ (le_of_lt (lt_of_lt_of_le hs hab))] at h3
      linarith [(abs_le.1 (h b)).2, (abs_le.1 (h s)).1]
    linarith [ge_of_tendsto h1 h2]

end Normal

namespace StepWeights

 
noncomputable def benchmark (w : StepWeights) (α : ℝ) (n : ℕ) : ℝ :=
  2 * stdCDF (normalQuantile (1 - α / 2) * √(w.tailFactor n / w.sampleFactor n)) - 1

theorem normalQuantile_upper_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < normalQuantile (1 - α / 2) := by
  have h1 := centralQuantile_pos (u := 1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rwa [centralQuantile, show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at h1

 
def quantileBand (σz κ α : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {ν | (-(σz * κ) < lawQuantile (ν : Measure ℝ) (α / 2) ∧
      lawQuantile (ν : Measure ℝ) (α / 2) ≤ -(σz / κ)) ∧
    σz / κ < lawQuantile (ν : Measure ℝ) (1 - α / 2) ∧
      lawQuantile (ν : Measure ℝ) (1 - α / 2) ≤ σz * κ}

theorem quantileBand_mem_nhds {v : ℝ≥0} (hv : v ≠ 0) {α κ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : 1 < κ) : quantileBand (√v * normalQuantile (1 - α / 2)) κ α ∈
      𝓝 (gaussianReal 0 v).toProbabilityMeasure := by
  have hp1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz' : normalQuantile (α / 2) = -normalQuantile (1 - α / 2) := by
    rw [normalQuantile_one_sub hp1.1 hp1.2, neg_neg]
  have hσz : 0 < √v * normalQuantile (1 - α / 2) :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)) (normalQuantile_upper_pos hα)
  have hdiv := div_lt_self hσz hκ
  have hmul := lt_mul_of_one_lt_right hσz hκ
  have h1 := eventually_lt_lawQuantile (νs := id) (ν := (gaussianReal 0 v).toProbabilityMeasure)
    tendsto_id hp1.1 hp1.2 (x := -(√v * normalQuantile (1 - α / 2) * κ)) (by
      rw [Measure.coe_toProbabilityMeasure, lawQuantile_gaussianReal_var hv hp1, hz']
      linarith)
  have h2 := eventually_lawQuantile_le (νs := id) (ν := (gaussianReal 0 v).toProbabilityMeasure)
    tendsto_id hp1.1 hp1.2 (x := -(√v * normalQuantile (1 - α / 2) / κ)) (by
      rw [Measure.coe_toProbabilityMeasure]
      refine lt_gaussianReal_real_Iio hv hp1 ?_
      rw [hz']
      linarith)
  have h3 := eventually_lt_lawQuantile (νs := id) (ν := (gaussianReal 0 v).toProbabilityMeasure)
    tendsto_id hp2.1 hp2.2 (x := √v * normalQuantile (1 - α / 2) / κ) (by
      rw [Measure.coe_toProbabilityMeasure, lawQuantile_gaussianReal_var hv hp2]
      exact hdiv)
  have h4 := eventually_lawQuantile_le (νs := id) (ν := (gaussianReal 0 v).toProbabilityMeasure)
    tendsto_id hp2.1 hp2.2 (x := √v * normalQuantile (1 - α / 2) * κ) (by
      rw [Measure.coe_toProbabilityMeasure]
      exact lt_gaussianReal_real_Iio hv hp2 hmul)
  filter_upwards [h1, h2, h3, h4] with ν h5 h6 h7 h8
  exact ⟨⟨h5, h6⟩, h7, h8⟩

 
theorem benchmark_stable {z R r κ : ℝ} (hz : 0 < z) (hκ : 1 < κ) (hR : 0 ≤ R) (h1 : R ≤ r)
    (h2 : r ≤ κ * R) :
    stdCDF (r * z * κ) ≤ stdCDF (z * R) + (κ ^ 2 - 1) ∧
      stdCDF (z * R) - (κ - 1) ≤ stdCDF (r * z / κ) := by
  have hκ0 : 0 < κ := by linarith
  constructor
  · have h4 := stdCDF_mul_sub_le (κ := κ ^ 2) (y := z * R) (by nlinarith) (by positivity)
    have h5 : stdCDF (r * z * κ) ≤ stdCDF (κ ^ 2 * (z * R)) := by
      refine strictMono_stdCDF.monotone ?_
      calc r * z * κ ≤ κ * R * z * κ := by gcongr
        _ = κ ^ 2 * (z * R) := by ring
    linarith
  · have h5 := stdCDF_mul_sub_le (κ := κ) (y := z * R / κ) hκ.le (by positivity)
    rw [mul_div_cancel₀ _ hκ0.ne'] at h5
    have h6 : stdCDF (z * R / κ) ≤ stdCDF (r * z / κ) := by
      refine strictMono_stdCDF.monotone (div_le_div_of_nonneg_right ?_ hκ0.le)
      rw [mul_comm z R]
      exact mul_le_mul_of_nonneg_right h1 hz.le
    linarith

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ P : Measure E)
  [IsProbabilityMeasure Q₀]

 
noncomputable def coverage (f : E → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => P).real
    {ω | ∫ y, f y ∂P ∈ equalTailed (w.terminalLaw Q₀ f n (samplePrefix n ω)) α}

variable [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}



theorem coverage_between {n : ℕ} (hT : 0 < w.tailSum n) (hs : 0 < w.sampleFactor n) {α κ c σ z : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hκ : 1 < κ) (hc : c = √(w.tailSum n) / √(w.sampleFactor n)) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | |(√(w.sampleFactor n))⁻¹ *
        (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤ c * z / κ * σ} ≤ w.coverage Q₀ P f α n +
      (Measure.infinitePi fun _ : ℕ => P).real {ω | (w.scaledLaw Q₀ f n
        (samplePrefix n ω)).toProbabilityMeasure ∉ quantileBand (σ * z) κ α} ∧
    w.coverage Q₀ P f α n ≤ (Measure.infinitePi fun _ : ℕ => P).real {ω |
        |(√(w.sampleFactor n))⁻¹ * (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤ c * z * κ * σ} +
      (Measure.infinitePi fun _ : ℕ => P).real {ω | (w.scaledLaw Q₀ f n
        (samplePrefix n ω)).toProbabilityMeasure ∉ quantileBand (σ * z) κ α} := by
  have hp1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hκ0 : κ ≠ 0 := by linarith
  have hb0 : 0 < √(w.tailSum n) := Real.sqrt_pos.2 hT
  have hs0 : 0 < √(w.sampleFactor n) := Real.sqrt_pos.2 hs
  have hquant (ω : ℕ → E) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
      lawQuantile (w.scaledLaw Q₀ f n (samplePrefix n ω)) p = (√(w.tailSum n))⁻¹ *
        (lawQuantile (w.terminalLaw Q₀ f n (samplePrefix n ω)) p - w.sampleMean Q₀ f n ω) := by
    rw [scaledLaw, lawQuantile_rescale _ (inv_pos.2 hb0) _ hp, sampleMean]
  constructor
  · refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hG : (w.scaledLaw Q₀ f n (samplePrefix n ω)).toProbabilityMeasure ∈
        quantileBand (σ * z) κ α
    · left
      obtain ⟨⟨-, h1⟩, h2, -⟩ := hG
      rw [Measure.coe_toProbabilityMeasure, hquant ω hp1, inv_mul_le_iff₀ hb0] at h1
      rw [Measure.coe_toProbabilityMeasure, hquant ω hp2, lt_inv_mul_iff₀ hb0] at h2
      have h3 : |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P| ≤ √(w.tailSum n) * (σ * z / κ) := by
        rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, hc] at hω
        refine hω.trans (le_of_eq ?_)
        field_simp
      obtain ⟨h5, h6⟩ := abs_le.1 h3
      rw [Set.mem_ofPred_eq, equalTailed, Set.mem_Icc]
      constructor <;> linarith
    · exact Or.inr hG
  · refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hG : (w.scaledLaw Q₀ f n (samplePrefix n ω)).toProbabilityMeasure ∈
        quantileBand (σ * z) κ α
    · left
      obtain ⟨⟨h1, -⟩, -, h2⟩ := hG
      rw [Measure.coe_toProbabilityMeasure, hquant ω hp1, lt_inv_mul_iff₀ hb0] at h1
      rw [Measure.coe_toProbabilityMeasure, hquant ω hp2, inv_mul_le_iff₀ hb0] at h2
      rw [Set.mem_ofPred_eq, equalTailed, Set.mem_Icc] at hω
      have h3 : |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P| ≤ √(w.tailSum n) * (σ * z * κ) :=
        abs_le.2 ⟨by linarith [hω.2], by linarith [hω.1]⟩
      rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, hc]
      refine h3.trans (le_of_eq ?_)
      field_simp
    · exact Or.inr hG

omit [IsProbabilityMeasure Q₀] in
 
theorem abs_measureReal_sampleError_sub_le (hf : Measurable f) {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {ε : ℝ} (h : ∀ x, |cdf (w.sampleLaw Q₀ P f n) x - cdf (gaussianReal 0 v) x| ≤ ε) {c : ℝ}
    (hc : 0 ≤ c) :
    |(Measure.infinitePi fun _ : ℕ => P).real {ω | |(√(w.sampleFactor n))⁻¹ *
      (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤ c * √v} - (2 * stdCDF c - 1)| ≤ 2 * ε := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have h1 : (Measure.infinitePi fun _ : ℕ => P).real {ω | |(√(w.sampleFactor n))⁻¹ *
      (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤ c * √v} =
        (w.sampleLaw Q₀ P f n).real (Set.Icc (-(c * √v)) (c * √v)) := by
    have h2 := w.measurable_sampleMean Q₀ hf n
    rw [sampleLaw, rescaledLaw, map_measureReal_apply (by fun_prop) measurableSet_Icc]
    congr 1
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
  have h2 : (gaussianReal 0 v).real (Set.Icc (-(c * √v)) (c * √v)) = 2 * stdCDF c - 1 := by
    have h3 := gaussianReal_real_Icc_centered 0 hv (r := c * √v) (mul_nonneg hc hσ.le)
    rwa [zero_sub, zero_add, mul_div_cancel_right₀ _ hσ.ne'] at h3
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have := w.isProbabilityMeasure_sampleLaw Q₀ P hf n
  rw [h1, ← h2]
  exact abs_measureReal_Icc_sub_le h (by linarith [mul_nonneg hc hσ.le])





theorem tendsto_coverage_sub_benchmark (h : w.IsRegular) (h' : w.IsSamplingRegular)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.coverage Q₀ P f α n - w.benchmark α n) atTop (𝓝 0) := by
  obtain ⟨k, -, hk⟩ := h.exists_pos 0
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = featureVariance P f := ⟨⟨_, hσ.le⟩, rfl⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [← hv] at hσ
    simp at hσ
  have hs0 : Tendsto w.sampleFactor atTop (𝓝 0) := h'.tendsto_sampleFactor h
  have hβ0 : Tendsto w.biasFactor atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (w.biasFactor_mem n).1) ?_
      (h'.tendsto_bias hk)
    filter_upwards [eventually_gt_atTop k] with n hn
    exact le_mul_of_one_le_left (w.biasFactor_mem n).1
      ((one_le_inv₀ (Real.sqrt_pos.2 (sampleFactor_pos hk hn))).2
        (Real.sqrt_le_one.2 (w.sampleFactor_mem n).2))
  have hcons := w.converges_featureVariance Q₀ (P := P) hf hB hβ0 hs0
  rw [← hv] at hcons
  have hz := normalQuantile_upper_pos hα
  have hprob (n : ℕ) := w.isProbabilityMeasure_sampleLaw Q₀ P hf n
  have hnull : NullSingletonClass (gaussianReal 0 v).toProbabilityMeasure.toMeasure := by
    rw [Measure.coe_toProbabilityMeasure]
    exact nullSingletonClass_gaussianReal hv0
  have hunif := tendstoUniformly_cdf (h'.tendsto_toProbabilityMeasure Q₀ P hk hf hB hv)
  rw [Metric.tendstoUniformly_iff] at hunif
  simp only [Measure.coe_toProbabilityMeasure] at hunif
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 9 * ε < δ :=
    ⟨min 1 (δ / 10), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 10)]⟩
  have hκ : (1 : ℝ) < 1 + ε := by linarith
  have hbad := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (w.tendsto_measure_scaledLaw_notMem Q₀ P h hf hB hcons (quantileBand_mem_nhds hv0 hα hκ))
  rw [ENNReal.toReal_zero] at hbad
  have hTsmall : ∀ᶠ n in atTop, w.tailSum n ≤ (1 + ε) ^ 2 * w.tailFactor n := by
    have h1 : Tendsto (fun n => (1 + ε) ^ 2 * (1 - w.tailSum n)) atTop
        (𝓝 ((1 + ε) ^ 2 * (1 - 0))) := (w.tendsto_tailSum.const_sub 1).const_mul _
    rw [sub_zero, mul_one] at h1
    filter_upwards [h1.eventually_const_le (show (1 : ℝ) < (1 + ε) ^ 2 by nlinarith)] with n hn
    have h2 := (w.tailFactor_bounds (h.summable_tail n)).1
    calc w.tailSum n ≤ (1 + ε) ^ 2 * (1 - w.tailSum n) * w.tailSum n :=
          le_mul_of_one_le_left (w.tailSum_nonneg n) hn
      _ = (1 + ε) ^ 2 * (w.tailSum n - w.tailSum n ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hunif ε hε0).and
    ((hbad.eventually_lt_const hε0).and (hTsmall.and (eventually_gt_atTop k))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hcdf, hbadn, hTn, hkn⟩ := hN n hn
  have hbadn : (Measure.infinitePi fun _ : ℕ => P).real {ω | (w.scaledLaw Q₀ f n
      (samplePrefix n ω)).toProbabilityMeasure ∉
        quantileBand (√v * normalQuantile (1 - α / 2)) (1 + ε) α} < ε := hbadn
  have hsn : 0 < w.sampleFactor n := sampleFactor_pos hk hkn
  obtain ⟨c, hc⟩ : ∃ c, c = √(w.tailSum n) / √(w.sampleFactor n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRb : √(w.tailFactor n / w.sampleFactor n) ≤ c := by
    rw [hc, ← Real.sqrt_div (w.tailSum_nonneg n)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (w.tailFactor_bounds (h.summable_tail n)).2 hsn.le)
  have hbR : c ≤ (1 + ε) * √(w.tailFactor n / w.sampleFactor n) := by
    have h1 : (1 + ε) * √(w.tailFactor n / w.sampleFactor n) =
        √((1 + ε) ^ 2 * (w.tailFactor n / w.sampleFactor n)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, hc, ← Real.sqrt_div (w.tailSum_nonneg n), ← mul_div_assoc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hTn hsn.le)
  have hcdf' (x : ℝ) : |cdf (w.sampleLaw Q₀ P f n) x - cdf (gaussianReal 0 v) x| ≤ ε := by
    have h3 := hcdf x
    rw [Real.dist_eq, abs_sub_comm] at h3
    exact h3.le
  obtain ⟨hlow, hupp⟩ := w.coverage_between Q₀ P (f := f) (h.pos n) hsn hα hκ hc (σ := √v)
    (z := normalQuantile (1 - α / 2))
  have h1 := (abs_le.1 (w.abs_measureReal_sampleError_sub_le Q₀ P hf hv0 hcdf'
    (c := c * normalQuantile (1 - α / 2) / (1 + ε)) (by positivity))).1
  have h2 := (abs_le.1 (w.abs_measureReal_sampleError_sub_le Q₀ P hf hv0 hcdf'
    (c := c * normalQuantile (1 - α / 2) * (1 + ε)) (by positivity))).2
  obtain ⟨h3, h4⟩ := benchmark_stable hz hκ (Real.sqrt_nonneg _) hRb hbR
  rw [Real.dist_eq, sub_zero, benchmark]
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hεδ
  · linarith
  · nlinarith

 
theorem tendsto_coverage_of_ratio (h : w.IsRegular) (h' : w.IsSamplingRegular)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : Tendsto (fun n => w.tailFactor n / w.sampleFactor n) atTop (𝓝 ρ)) :
    Tendsto (fun n => w.coverage Q₀ P f α n) atTop
      (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √ρ) - 1)) := by
  have h1 : Tendsto (fun n => w.benchmark α n) atTop
      (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √ρ) - 1)) := by
    have h2 : Continuous fun r : ℝ => 2 * stdCDF (normalQuantile (1 - α / 2) * √r) - 1 :=
      ((continuous_stdCDF.comp (continuous_const.mul Real.continuous_sqrt)).const_mul 2).sub
        continuous_const
    exact (h2.tendsto ρ).comp hρ
  have h3 := (w.tendsto_coverage_sub_benchmark Q₀ P h h' hf hB hσ hα).add h1
  rw [zero_add] at h3
  exact h3.congr fun n => by ring

end StepWeights

end CovarianceLoss.SpectralCollapse
