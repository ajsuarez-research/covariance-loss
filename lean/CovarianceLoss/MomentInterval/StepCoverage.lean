import CovarianceLoss.SpectralCollapse.ScheduleCoverage













namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

 
noncomputable def momentInterval (ν : Measure ℝ) (α : ℝ) : Set ℝ :=
  Set.Icc (∫ z, z ∂ν - normalQuantile (1 - α / 2) * √(Var[id; ν]))
    (∫ z, z ∂ν + normalQuantile (1 - α / 2) * √(Var[id; ν]))

theorem mem_momentInterval_iff {ν : Measure ℝ} {α y : ℝ} :
    y ∈ momentInterval ν α ↔ |∫ z, z ∂ν - y| ≤ normalQuantile (1 - α / 2) * √(Var[id; ν]) := by
  rw [momentInterval, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

 
theorem sqrt_mem_Icc_of_abs_sub_lt {v V κ : ℝ} (hv : 0 < v) (hκ : 1 < κ)
    (h : |V - v| < v * (1 - (κ ^ 2)⁻¹)) : √V ∈ Set.Icc (√v / κ) (√v * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hx : 1 < κ ^ 2 := by nlinarith
  have ht1 : (κ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
  have hxt : κ ^ 2 * (κ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h3 : 1 - (κ ^ 2)⁻¹ ≤ κ ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 ht1)]
  have h4 := mul_le_mul_of_nonneg_left h3 hv.le
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e1 : √v / κ = √(v / κ ^ 2) := by rw [Real.sqrt_div hv.le, Real.sqrt_sq hκ0.le]
  have e2 : √v * κ = √(v * κ ^ 2) := by rw [Real.sqrt_mul hv.le, Real.sqrt_sq hκ0.le]
  rw [Set.mem_Icc, e1, e2]
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · rw [div_eq_mul_inv]
    linarith
  · linarith

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ P : Measure E)
  [IsProbabilityMeasure Q₀] {f : E → ℝ} {B : ℝ}

 
theorem integral_terminalLaw (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ) (x : Fin n → E) :
    ∫ z, z ∂(w.terminalLaw Q₀ f n x) = ∫ z, f z ∂(w.opinion Q₀ n x) := by
  have h1 : ∫ z, z ∂(w.terminalLaw Q₀ f n x) =
      ∫ y, pathTerminal (w.future Q₀ n) f x y ∂(w.continuationLaw Q₀ n x) :=
    integral_map (measurable_pathTerminal_right _ hf x).aemeasurable aestronglyMeasurable_id
  rw [h1]
  exact (w.featureVariance_terminal Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)
    (w.ae_tendsto_pathTerminal Q₀ hf hB n x)).2.1

 
theorem variance_terminalLaw (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ) (x : Fin n → E) :
    Var[id; w.terminalLaw Q₀ f n x] = w.tailFactor n * featureVariance (w.opinion Q₀ n x) f := by
  obtain ⟨h2, -, h3⟩ := w.featureVariance_terminal Q₀ n x hf.stronglyMeasurable
    (memLp_of_bound hf hB) (w.ae_tendsto_pathTerminal Q₀ hf hB n x)
  have h1 : Var[id; w.terminalLaw Q₀ f n x] =
      Var[pathTerminal (w.future Q₀ n) f x; w.continuationLaw Q₀ n x] :=
    variance_map measurable_id.aemeasurable (measurable_pathTerminal_right _ hf x).aemeasurable
  rw [h1, ← h3, featureVariance_eq_variance h2]



noncomputable def momentCoverage (f : E → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => P).real
    {ω | ∫ y, f y ∂P ∈ momentInterval (w.terminalLaw Q₀ f n (samplePrefix n ω)) α}

 
theorem momentCoverage_eq (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (α : ℝ) (n : ℕ) :
    w.momentCoverage Q₀ P f α n = (Measure.infinitePi fun _ : ℕ => P).real
      {ω | |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P| ≤ normalQuantile (1 - α / 2) *
        √(w.tailFactor n * featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f)} := by
  rw [momentCoverage]
  congr 1
  ext ω
  change ∫ y, f y ∂P ∈ momentInterval (w.terminalLaw Q₀ f n (samplePrefix n ω)) α ↔
    |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P| ≤ normalQuantile (1 - α / 2) *
      √(w.tailFactor n * featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f)
  rw [mem_momentInterval_iff, w.integral_terminalLaw Q₀ hf hB, w.variance_terminalLaw Q₀ hf hB,
    sampleMean]

variable [IsProbabilityMeasure P]



theorem momentCoverage_between (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {n : ℕ}
    (hs : 0 < w.sampleFactor n) {α κ c σ : ℝ} (hz : 0 ≤ normalQuantile (1 - α / 2))
    (hc : c = √(w.tailFactor n / w.sampleFactor n)) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | |(√(w.sampleFactor n))⁻¹ *
        (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤ c * normalQuantile (1 - α / 2) / κ * σ} ≤
      w.momentCoverage Q₀ P f α n + (Measure.infinitePi fun _ : ℕ => P).real {ω |
        √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f) ∉ Set.Icc (σ / κ) (σ * κ)} ∧
    w.momentCoverage Q₀ P f α n ≤ (Measure.infinitePi fun _ : ℕ => P).real {ω |
        |(√(w.sampleFactor n))⁻¹ * (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)| ≤
          c * normalQuantile (1 - α / 2) * κ * σ} +
      (Measure.infinitePi fun _ : ℕ => P).real {ω |
        √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f) ∉ Set.Icc (σ / κ) (σ * κ)} := by
  have hs0 : 0 < √(w.sampleFactor n) := Real.sqrt_pos.2 hs
  have hT : 0 ≤ w.tailFactor n := (w.tailFactor_mem n).1
  have hcs : c * √(w.sampleFactor n) = √(w.tailFactor n) := by
    rw [hc, Real.sqrt_div hT, div_mul_cancel₀ _ hs0.ne']
  rw [w.momentCoverage_eq Q₀ P hf hB]
  constructor
  · refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hG : √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f) ∈
        Set.Icc (σ / κ) (σ * κ)
    · left
      rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0] at hω
      rw [Set.mem_ofPred_eq, Real.sqrt_mul hT]
      calc |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P|
          ≤ √(w.sampleFactor n) * (c * normalQuantile (1 - α / 2) / κ * σ) := hω
        _ = c * √(w.sampleFactor n) * normalQuantile (1 - α / 2) * (σ / κ) := by ring
        _ = normalQuantile (1 - α / 2) * (√(w.tailFactor n) * (σ / κ)) := by
          rw [hcs]
          ring
        _ ≤ normalQuantile (1 - α / 2) * (√(w.tailFactor n) *
            √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG.1 (Real.sqrt_nonneg _)) hz
    · exact Or.inr hG
  · refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hG : √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f) ∈
        Set.Icc (σ / κ) (σ * κ)
    · left
      rw [Set.mem_ofPred_eq, Real.sqrt_mul hT] at hω
      rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]
      calc |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P|
          ≤ normalQuantile (1 - α / 2) * (√(w.tailFactor n) *
            √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f)) := hω
        _ ≤ normalQuantile (1 - α / 2) * (√(w.tailFactor n) * (σ * κ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG.2 (Real.sqrt_nonneg _)) hz
        _ = c * √(w.sampleFactor n) * normalQuantile (1 - α / 2) * κ * σ := by
          rw [hcs]
          ring
        _ = √(w.sampleFactor n) * (c * normalQuantile (1 - α / 2) * κ * σ) := by ring
    · exact Or.inr hG




theorem tendsto_momentCoverage_sub_benchmark (h : w.IsRegular) (h' : w.IsSamplingRegular)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.momentCoverage Q₀ P f α n - w.benchmark α n) atTop (𝓝 0) := by
  obtain ⟨k, -, hk⟩ := h.exists_pos 0
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = featureVariance P f := ⟨⟨_, hσ.le⟩, rfl⟩
  have hvpos : (0 : ℝ) < v := by
    rw [hv]
    exact hσ
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hvpos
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
  have hθ : 0 < (v : ℝ) * (1 - ((1 + ε) ^ 2)⁻¹) :=
    mul_pos hvpos (sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith)))
  have hbad := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hcons (ENNReal.ofReal ((v : ℝ) * (1 - ((1 + ε) ^ 2)⁻¹))) (ENNReal.ofReal_pos.2 hθ))
  rw [ENNReal.toReal_zero] at hbad
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hunif ε hε0).and
    ((hbad.eventually_lt_const hε0).and (eventually_gt_atTop k)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hcdf, hbadn, hkn⟩ := hN n hn
  have hbadn : (Measure.infinitePi fun _ : ℕ => P).real {ω |
      ENNReal.ofReal ((v : ℝ) * (1 - ((1 + ε) ^ 2)⁻¹)) ≤ ENNReal.ofReal
        |featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f - v|} < ε := hbadn
  have hband : (Measure.infinitePi fun _ : ℕ => P).real {ω |
      √(featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f) ∉
        Set.Icc (√(v : ℝ) / (1 + ε)) (√(v : ℝ) * (1 + ε))} < ε := by
    refine lt_of_le_of_lt (measureReal_mono fun ω hω => ?_) hbadn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal
      (not_lt.1 fun hlt => hω (sqrt_mem_Icc_of_abs_sub_lt hvpos hκ hlt))
  have hsn : 0 < w.sampleFactor n := sampleFactor_pos hk hkn
  obtain ⟨c, hc⟩ : ∃ c, c = √(w.tailFactor n / w.sampleFactor n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  have hcdf' (x : ℝ) : |cdf (w.sampleLaw Q₀ P f n) x - cdf (gaussianReal 0 v) x| ≤ ε := by
    have h3 := hcdf x
    rw [Real.dist_eq, abs_sub_comm] at h3
    exact h3.le
  obtain ⟨hlow, hupp⟩ := w.momentCoverage_between Q₀ P hf hB hsn (α := α) (κ := 1 + ε)
    (σ := √(v : ℝ)) hz.le hc
  have h1 := (abs_le.1 (w.abs_measureReal_sampleError_sub_le Q₀ P hf hv0 hcdf'
    (c := c * normalQuantile (1 - α / 2) / (1 + ε)) (by positivity))).1
  have h2 := (abs_le.1 (w.abs_measureReal_sampleError_sub_le Q₀ P hf hv0 hcdf'
    (c := c * normalQuantile (1 - α / 2) * (1 + ε)) (by positivity))).2
  obtain ⟨h3, h4⟩ := benchmark_stable hz hκ (Real.sqrt_nonneg _) hc.ge (by
    rw [hc]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hκ.le)
  rw [Real.dist_eq, sub_zero, benchmark]
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hεδ
  · linarith
  · nlinarith

 
theorem tendsto_momentCoverage_sub_coverage (h : w.IsRegular) (h' : w.IsSamplingRegular)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.momentCoverage Q₀ P f α n - w.coverage Q₀ P f α n) atTop (𝓝 0) := by
  have h1 := (w.tendsto_momentCoverage_sub_benchmark Q₀ P h h' hf hB hσ hα).sub
    (w.tendsto_coverage_sub_benchmark Q₀ P h h' hf hB hσ hα)
  rw [sub_zero] at h1
  exact h1.congr fun n => by ring



theorem tendsto_momentCoverage_of_coverage (h : w.IsRegular) (h' : w.IsSamplingRegular)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ}
    (hL : Tendsto (fun n => w.coverage Q₀ P f α n) atTop (𝓝 L)) :
    Tendsto (fun n => w.momentCoverage Q₀ P f α n) atTop (𝓝 L) := by
  have h1 := (w.tendsto_momentCoverage_sub_coverage Q₀ P h h' hf hB hσ hα).add hL
  rw [zero_add] at h1
  exact h1.congr fun n => by ring

variable {w} {a g : ℝ}

 
theorem gain_momentCoverage (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.momentCoverage Q₀ P f α n) atTop
      (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √(2 * g - 1)) - 1)) :=
  w.tendsto_momentCoverage_of_coverage Q₀ P (gain_isRegular ha.le (by linarith) hw)
    (gain_isSamplingRegular ha hg hw) hf hB hσ hα (gain_coverage Q₀ P ha hg hw hf hB hσ hα)

 
theorem identity_momentCoverage (ha : 0 < a) (hw : ∀ i, w i = 1 / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.momentCoverage Q₀ P f α n) atTop (𝓝 (1 - α)) := by
  have h1 := gain_momentCoverage Q₀ P ha (g := 1) (by norm_num) hw hf hB hσ hα
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.sqrt_one, mul_one,
    stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])] at h1
  convert h1 using 2
  ring

variable {u : ℕ → ℝ}

 
theorem sparse_momentCoverage (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (ofRefresh ha.le u h0 h1).momentCoverage Q₀ P f α n) atTop (𝓝 (1 - α)) :=
  (ofRefresh ha.le u h0 h1).tendsto_momentCoverage_of_coverage Q₀ P
    (sparse_isRegular ha h0 h1 hu) (sparse_isSamplingRegular ha h0 h1 hu) hf hB hσ hα
    (sparse_coverage Q₀ P ha h0 h1 hu hf hB hσ hα)

 
theorem freeze_momentCoverage (ha : 0 < a) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n =>
      (ofRefresh ha.le freeze freeze_nonneg freeze_le_one).momentCoverage Q₀ P f α n)
      atTop (𝓝 (1 - α)) :=
  sparse_momentCoverage Q₀ P ha freeze_nonneg freeze_le_one tendsto_freezeCount_div hf hB hσ hα

end StepWeights

end CovarianceLoss.SpectralCollapse
