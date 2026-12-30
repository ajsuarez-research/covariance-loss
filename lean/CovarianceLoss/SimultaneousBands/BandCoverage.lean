import CovarianceLoss.GaussianInterval.UniformBridgeLimit
import CovarianceLoss.GaussianInterval.WassersteinLine
import CovarianceLoss.SimultaneousBands.EmpiricalLimit
import CovarianceLoss.SimultaneousBands.SupremumQuantile
import CovarianceLoss.UniformLoss.BridgeSupremum
import CovarianceLoss.UniformLoss.Sampling


























namespace CovarianceLoss.UniformLoss

open MeasureTheory

variable {E : Type*} [MeasurableSpace E]

 
theorem thresholdDist_le_iff (f : E → ℝ) (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r : ℝ} :
    thresholdDist f P Q ≤ r ↔ ∀ t, |P.real {x | f x ≤ t} - Q.real {x | f x ≤ t}| ≤ r :=
  ⟨fun h t => (le_thresholdDist f P Q t).trans h, fun h => ciSup_le h⟩

end CovarianceLoss.UniformLoss

namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.UniformLoss CovarianceLoss.UniformPredictive
open CovarianceLoss.DistributionLimit CovarianceLoss.Intervention
open scoped ENNReal Topology unitInterval

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {P : Measure E} [IsProbabilityMeasure P] {p : ℝ}

section Radius

theorem measurable_limitThresholdDist (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    Measurable fun y => thresholdDist f (R.posteriorMean ha n x y) (R.opinion n x) :=
  measurable_thresholdDist hf (R.posteriorMean ha n x) (Kernel.const _ (R.opinion n x))



noncomputable def bandRadius (n : ℕ) (x : Fin n → E) (f : E → ℝ) (p : ℝ) : ℝ :=
  lawQuantile ((continuation (R.future n) x).map fun y =>
    thresholdDist f (R.posteriorMean ha n x y) (R.opinion n x)) p



theorem bandRadius_le_iff (hf : Measurable f) (n : ℕ) (x : Fin n → E) (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℝ} : R.bandRadius ha n x f p ≤ r ↔ p ≤ (continuation (R.future n) x).real {y | ∀ t,
      |(R.posteriorMean ha n x y).real {z | f z ≤ t} - (R.opinion n x).real {z | f z ≤ t}| ≤
        r} := by
  have hm := R.measurable_limitThresholdDist ha hf n x
  have := (Measure.isProbabilityMeasure_map_iff (μ := continuation (R.future n) x)
    hm.aemeasurable).2 inferInstance
  rw [bandRadius, lawQuantile_le_iff _ hp0 hp1, map_measureReal_apply hm measurableSet_Iic]
  simp only [← thresholdDist_le_iff]
  rfl

 
theorem le_real_band (hf : Measurable f) (n : ℕ) (x : Fin n → E) (hp0 : 0 < p) (hp1 : p < 1) :
    p ≤ (continuation (R.future n) x).real {y | ∀ t,
      |(R.posteriorMean ha n x y).real {z | f z ≤ t} - (R.opinion n x).real {z | f z ≤ t}| ≤
        R.bandRadius ha n x f p} :=
  (R.bandRadius_le_iff ha hf n x hp0 hp1).1 le_rfl

 
theorem lawQuantile_pathSup_limitPath (hf : Measurable f) {n : ℕ} (hn : 0 < n) (x : Fin n → E)
    (hp0 : 0 < p) (hp1 : p < 1) :
    lawQuantile ((continuation (R.future n) x).map fun y => pathSup (R.limitPath ha n x f y)) p =
      √n * R.bandRadius ha n x f p := by
  have hm := R.measurable_limitThresholdDist ha hf n x
  have := (Measure.isProbabilityMeasure_map_iff (μ := continuation (R.future n) x)
    hm.aemeasurable).2 inferInstance
  simp only [R.pathSup_limitPath ha hf]
  rw [bandRadius, ← lawQuantile_map_const_mul _ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)) ⟨hp0, hp1⟩,
    Measure.map_map (measurable_const_mul _) hm]
  rfl

end Radius

section Sampling

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} [IsProbabilityMeasure Pβ]
  {β : I → Ω → ℝ}




theorem eventually_opinionPath_within (hβ : IsBridge β Pβ) (hf : Measurable f)
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < √n * thresholdDist f (R.opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω))}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
      (Measure.infinitePi fun _ : ℕ => P)
        (fun ω => thresholdValue √n (R.opinion n (samplePrefix n ω)) P f) ε := by
  filter_upwards [eventually_empiricalPath_within (P := P) hβ hf (half_pos hε),
    (hC (ε / 2) (half_pos hε)).eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hε)),
    eventually_gt_atTop 0] with n h1 h2 hn
  have : NeZero n := ⟨hn.ne'⟩
  have h3 : {ω : ℕ → E | ∃ t, ε / 2 < |thresholdValue √n (R.opinion n (samplePrefix n ω)) P f t -
      empiricalPath P f n ω t|} ⊆ {ω | ε / 2 < √n * thresholdDist f (R.opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω))} := by
    rintro ω ⟨t, ht⟩
    have h4 := le_thresholdDist f (R.opinion n (samplePrefix n ω))
      (empiricalLaw (samplePrefix n ω)) t
    have h5 : thresholdValue √n (R.opinion n (samplePrefix n ω)) P f t - empiricalPath P f n ω t =
        √n * ((R.opinion n (samplePrefix n ω)).real {x | f x ≤ t} -
          (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}) := by
      rw [thresholdValue, empiricalPath, thresholdValue]
      ring
    rw [h5, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at ht
    exact ht.trans_le (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  have h4 := h1.perturb (half_pos hε).le (half_pos hε).le ((measure_mono h3).trans h2)
  rwa [add_halves] at h4

omit [StandardBorelSpace E] [Nonempty E] in


theorem tendsto_measure_thresholdDist (hf : Measurable f)
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < √n * thresholdDist f (R.opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω))}) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < thresholdDist f (R.opinion n (samplePrefix n ω)) P}) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (ℕ → E), A = fun n : ℕ =>
      {ω | √(n : ℝ) * (δ / 2) < pathSup (empiricalPath P f n ω)} := ⟨_, rfl⟩
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    rw [hA]
    exact measurableSet_lt measurable_const (measurable_pathSup.comp
      (Measurable.of_eval fun t => measurable_empiricalPath hf n t))
  have hAn {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
      ω ∈ A n ↔ δ / 2 < thresholdDist f (empiricalLaw (samplePrefix n ω)) P := by
    have : NeZero n := ⟨hn.ne'⟩
    have h1 : pathSup (empiricalPath P f n ω) =
        √n * thresholdDist f (empiricalLaw (samplePrefix n ω)) P :=
      (pathSup_thresholdValue hf _ _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [hA, Set.mem_ofPred_eq, h1]
    exact mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  have h2 : Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) (A n)) atTop (𝓝 0) := by
    have h3 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (L := atTop)
      (μ := Measure.infinitePi fun _ : ℕ => P) (A := ∅) (As := A) MeasurableSet.empty hAm (by
        filter_upwards [ae_uniform_frequencies P hf] with ω hω
        filter_upwards [hω (δ / 2) (half_pos hδ), eventually_gt_atTop 0] with n h4 hn
        simp only [Set.mem_empty_iff_false, iff_false, hAn hn, not_lt]
        exact ciSup_le h4)
    rwa [measure_empty] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hC (δ / 2) (half_pos hδ)).add h2) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, hAn hn] at hcon
  have h3 := thresholdDist_triangle f (R.opinion n (samplePrefix n ω)) P
    (empiricalLaw (samplePrefix n ω))
  have h4 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have h5 := thresholdDist_nonneg f (R.opinion n (samplePrefix n ω))
    (empiricalLaw (samplePrefix n ω))
  have h6 : δ < thresholdDist f (R.opinion n (samplePrefix n ω)) P := hω
  nlinarith [hcon.1, hcon.2]

end Sampling






theorem tendsto_band_coverage (hf : Measurable f) {t₀ : ℝ} (h0 : 0 < P.real {x | f x ≤ t₀})
    (h1 : P.real {x | f x ≤ t₀} < 1)
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < √n * thresholdDist f (R.opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω))}) atTop (𝓝 0)) {S : Set ℝ} (hS : Dense S)
    (hΩ : ∀ t ∈ S, ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < R.featureLoss (thresholdFeature f t) n (samplePrefix n ω)}) atTop (𝓝 0))
    (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∀ t,
      |P.real {x | f x ≤ t} - (R.opinion n (samplePrefix n ω)).real {x | f x ≤ t}| ≤
        R.bandRadius ha n (samplePrefix n ω) f p}) atTop (𝓝 p) := by
  obtain ⟨Ω, _, Pβ, β, hβ⟩ := exists_isBridge
  have := hβ.isProbabilityMeasure
  have hY : Measurable fun (ω : Ω) (t : ℝ) => β (featureLevel P f t) ω :=
    Measurable.of_eval fun t => hβ.measurable _
  have hG : Continuous fun c => Pβ.real
      {ω | pathSup (fun t => β (featureLevel P f t) ω) ≤ c} := by
    have hm : Measurable fun ω => pathSup fun t => β (featureLevel P f t) ω :=
      measurable_pathSup.comp hY
    have h2 := continuous_cdf_iSup_bridge hβ hf P h0 h1
    simp only [← pathSup_bridge hβ hf] at h2
    have := (Measure.isProbabilityMeasure_map_iff (μ := Pβ) hm.aemeasurable).2 inferInstance
    refine h2.congr fun c => ?_
    rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    rfl
  have hX (n : ℕ) : Measurable fun ω : ℕ → E =>
      thresholdValue √n (R.opinion n (samplePrefix n ω)) P f :=
    Measurable.of_eval fun t => ((((R.opinion n).measurable_coe (measurableSet_le hf
      measurable_const)).comp (measurable_samplePrefix n)).ennreal_toReal.sub_const _).const_mul _
  have h2 := tendsto_measure_pathSup_le_lawQuantile hY hG hX
    (fun ε hε => R.eventually_opinionPath_within hβ hf hC hε)
    (κ := fun n ω => continuation (R.future n) (samplePrefix n ω))
    (Z := fun n ω => R.limitPath ha n (samplePrefix n ω) f)
    (fun n ω => R.measurable_limitPath ha n _ hf)
    ((R.tendsto_measure_limitPath_iff ha hβ hf (fun δ hδ =>
      R.tendsto_measure_thresholdDist hf hC hδ) hS).2 hΩ) hp0 hp1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, R.lawQuantile_pathSup_limitPath ha hf hn _ hp0 hp1,
    pathSup_thresholdValue hf, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_le_mul_iff_right₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)), thresholdDist_comm,
    thresholdDist_le_iff]

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.Intervention.Mixture

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.UniformLoss
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} {f : E → ℝ} {P : Measure E}
  [IsProbabilityMeasure P] {p : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in


theorem thresholdDist_opinion_empiricalLaw_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hf : Measurable f) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    thresholdDist f (R.opinion n x) (empiricalLaw x) ≤ (a + m n) / (a + n) :=
  ciSup_le fun t => by
    rw [real_empiricalLaw _ (measurableSet_le hf measurable_const)]
    exact M.abs_measureReal_sub_le ha hm (measurableSet_le hf measurable_const) hn x



theorem tendsto_band_coverage (ha : 0 < a) (hm : M.WithinBudget m)
    (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hf : Measurable f) {t₀ : ℝ}
    (h0 : 0 < P.real {x | f x ≤ t₀}) (h1 : P.real {x | f x ≤ t₀} < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∀ t,
      |P.real {x | f x ≤ t} - (R.opinion n (samplePrefix n ω)).real {x | f x ≤ t}| ≤
        R.bandRadius ha n (samplePrefix n ω) f p}) atTop (𝓝 p) := by
  refine R.tendsto_band_coverage ha hf h0 h1 (fun δ hδ => ?_) dense_univ (fun t _ δ hδ => ?_)
    hp0 hp1
  · have h2 : Tendsto (fun n : ℕ => a / √n + m n / √n) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => a / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h3.add hmr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h2.eventually_le_const hδ, eventually_gt_atTop 0] with n h3 hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
    have h4 := M.thresholdDist_opinion_empiricalLaw_le ha.le hm hf hn (samplePrefix n ω)
    have h5 : √(n : ℝ) * ((a + m n) / (a + n)) ≤ a / √n + m n / √n := by
      rw [← add_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hs, mul_right_comm,
        Real.mul_self_sqrt hn0.le, mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg ha.le (hm.nonneg n))
    have h6 : δ < √n * thresholdDist f (R.opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω)) := hω
    linarith [mul_le_mul_of_nonneg_left h4 hs.le]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_budget_le (tendsto_div_of_sqrt hmr) ha.le
      (by positivity : 0 < δ / 8)] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    have h2 := M.featureLoss_le ha.le hm (stronglyMeasurable_thresholdFeature hf t)
      (norm_thresholdFeature_le f t) (by positivity : 0 ≤ δ / 8) hn (samplePrefix n ω)
    have h3 : δ < R.featureLoss (thresholdFeature f t) n (samplePrefix n ω) := hω
    linarith

end CovarianceLoss.Intervention.Mixture
