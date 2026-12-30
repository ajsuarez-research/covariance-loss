import CovarianceLoss.SimultaneousBands.BandCoverage
import CovarianceLoss.SimultaneousBands.SupremumSupport






















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology unitInterval



theorem PathsWithin.exists_abs_lawQuantile_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ → ℝ} (hY : Measurable Y) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hG : ∀ x, lawQuantile (P.map fun ω => pathSup (Y ω)) p < x →
      p < P.real {ω | pathSup (Y ω) ≤ x}) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {A : Type*} [MeasurableSpace A] (μ : Measure A) (X : A → ℝ → ℝ),
      Measurable X → PathsWithin P Y μ X ε →
        |lawQuantile (μ.map fun a => pathSup (X a)) p -
          lawQuantile (P.map fun ω => pathSup (Y ω)) p| ≤ η := by
  have hm : Measurable fun ω => pathSup (Y ω) := measurable_pathSup.comp hY
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 inferInstance
  obtain ⟨c, hc⟩ : ∃ c, c = lawQuantile (P.map fun ω => pathSup (Y ω)) p := ⟨_, rfl⟩
  rw [← hc] at hG ⊢
  have hle (x : ℝ) : c ≤ x ↔ p ≤ P.real {ω | pathSup (Y ω) ≤ x} := by
    rw [hc, lawQuantile_le_iff _ hp0 hp1, map_measureReal_apply hm measurableSet_Iic]
    rfl
  have hmono {x y : ℝ} (h : x ≤ y) :
      P.real {ω | pathSup (Y ω) ≤ x} ≤ P.real {ω | pathSup (Y ω) ≤ y} :=
    measureReal_mono fun ω (hω : pathSup (Y ω) ≤ x) => hω.trans h
  have h1 := hG (c + η / 2) (by linarith)
  have h2 : P.real {ω | pathSup (Y ω) ≤ c - η / 2} < p := by
    rw [← not_le, ← hle, not_le]
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (η / 2) (min (P.real {ω | pathSup (Y ω) ≤ c + η / 2} - p)
      ((p - P.real {ω | pathSup (Y ω) ≤ c - η / 2}) / 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (half_pos hη) (lt_min (sub_pos.2 h1) (half_pos (sub_pos.2 h2)))
  have hε1 : ε ≤ η / 2 := hε ▸ min_le_left _ _
  have hε2 : ε ≤ P.real {ω | pathSup (Y ω) ≤ c + η / 2} - p :=
    hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (p - P.real {ω | pathSup (Y ω) ≤ c - η / 2}) / 2 :=
    hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun μ X hX h => ?_⟩
  have h3 := h.lawQuantile_pathSup_le hε0.le hX hY hp0 hp1 (c := c + η) (by
    have := hmono (show c + η / 2 ≤ c + η - ε by linarith)
    linarith)
  have h4 := h.lt_lawQuantile_pathSup hε0.le hX hY hp0 hp1 (c := c - η) (by
    have := hmono (show c - η + ε ≤ c - η / 2 by linarith)
    linarith)
  rw [abs_le]
  constructor <;> linarith

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {f : E → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ} {p : ℝ}

 
theorem lt_real_iSup_bridge (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] {t₀ : ℝ} (h0 : 0 < P.real {x | f x ≤ t₀})
    (h1 : P.real {x | f x ≤ t₀} < 1) (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ}
    (hx : lawQuantile (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) p < x) :
    p < (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).real (Set.Iic x) := by
  have := hβ.isProbabilityMeasure
  have hm : Measurable fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω| := by
    have h5 : Measurable fun ω => pathSup fun t => β (featureLevel P f t) ω :=
      measurable_pathSup.comp (Measurable.of_eval fun t => hβ.measurable _)
    simpa only [pathSup_bridge hβ hf] using h5
  have := (Measure.isProbabilityMeasure_map_iff (μ := Pβ) hm.aemeasurable).2 inferInstance
  obtain ⟨c, hc⟩ : ∃ c, c = lawQuantile (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) p :=
    ⟨_, rfl⟩
  rw [← hc] at hx
  have h2 : p ≤ (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).real (Set.Iic c) :=
    (lawQuantile_le_iff _ hp0 hp1).1 hc.ge
  have h3 : 0 ≤ c := by
    by_contra h4
    rw [map_measureReal_apply hm measurableSet_Iic] at h2
    have h5 : (fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) ⁻¹' Set.Iic c = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hω : ⨆ t : ℝ, |β (featureLevel P f t) ω| ≤ c) =>
        h4 ((Real.iSup_nonneg fun t => abs_nonneg _).trans hω)
    rw [h5, measureReal_empty] at h2
    linarith
  exact h2.trans_lt (real_iSup_bridge_lt hβ hf P h0 h1 h3 hx)

end CovarianceLoss.UniformLoss

namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.UniformLoss CovarianceLoss.UniformPredictive
open CovarianceLoss.DistributionLimit CovarianceLoss.Intervention
open scoped ENNReal Topology unitInterval

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {P : Measure E} [IsProbabilityMeasure P] {p : ℝ}
  {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}



theorem exists_abs_bandRadius_sub_le (hβ : IsBridge β Pβ) (hf : Measurable f) {t₀ : ℝ}
    (h0 : 0 < P.real {x | f x ≤ t₀}) (h1 : P.real {x | f x ≤ t₀} < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E),
      0 < n → PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω) (continuation (R.future n) x)
        (R.limitPath ha n x f) ε → |√n * R.bandRadius ha n x f p -
          lawQuantile (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) p| ≤ η := by
  have := hβ.isProbabilityMeasure
  have hY : Measurable fun (ω : Ω) (t : ℝ) => β (featureLevel P f t) ω :=
    Measurable.of_eval fun t => hβ.measurable _
  have hm : Measurable fun ω => pathSup fun t => β (featureLevel P f t) ω :=
    measurable_pathSup.comp hY
  obtain ⟨ε, hε, H⟩ := PathsWithin.exists_abs_lawQuantile_sub_le (P := Pβ) hY hp0 hp1
    (fun x hx => by
      simp only [pathSup_bridge hβ hf] at hx hm
      have h2 := lt_real_iSup_bridge hβ hf P h0 h1 hp0 hp1 hx
      rw [map_measureReal_apply hm measurableSet_Iic] at h2
      simp only [pathSup_bridge hβ hf]
      exact h2) hη
  refine ⟨ε, hε, fun R n x hn h => ?_⟩
  have h2 := H _ _ (R.measurable_limitPath ha n x hf) h
  rw [R.lawQuantile_pathSup_limitPath ha hf hn x hp0 hp1] at h2
  simpa only [pathSup_bridge hβ hf] using h2

 
theorem tendsto_measure_bandRadius (hβ : IsBridge β Pβ) (hf : Measurable f) {t₀ : ℝ}
    (h0 : 0 < P.real {x | f x ≤ t₀}) (h1 : P.real {x | f x ≤ t₀} < 1)
    (hP : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < thresholdDist f (R.opinion n (samplePrefix n ω)) P}) atTop (𝓝 0))
    {S : Set ℝ} (hS : Dense S)
    (hΩ : ∀ t ∈ S, ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | δ < R.featureLoss (thresholdFeature f t) n (samplePrefix n ω)}) atTop (𝓝 0))
    (hp0 : 0 < p) (hp1 : p < 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | η < |√n * R.bandRadius ha n (samplePrefix n ω) f p -
        lawQuantile (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) p|}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, H⟩ := exists_abs_bandRadius_sub_le ha hβ hf h0 h1 hp0 hp1 hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((R.tendsto_measure_limitPath_iff ha hβ hf hP hS).2 hΩ ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact measure_mono fun ω hω h => absurd (H R n _ hn h) (not_le.2 hω)

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.Intervention.Mixture

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.UniformLoss
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology unitInterval

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} {f : E → ℝ} (P : Measure E)
  [IsProbabilityMeasure P] {p : ℝ} {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω}
  {β : I → Ω → ℝ}

 
theorem ae_tendsto_bandRadius (hβ : IsBridge β Pβ) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hf : Measurable f) {t₀ : ℝ}
    (h0 : 0 < P.real {x | f x ≤ t₀}) (h1 : P.real {x | f x ≤ t₀} < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => √n * R.bandRadius ha n (samplePrefix n ω) f p) atTop
        (𝓝 (lawQuantile (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) p)) := by
  filter_upwards [M.ae_limitPath_within hβ ha hm hmn P hf] with ω hω
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ε, hε, H⟩ := exists_abs_bandRadius_sub_le ha hβ hf h0 h1 hp0 hp1 (half_pos hη)
  filter_upwards [hω ε hε, eventually_gt_atTop 0] with n h2 hn
  rw [Real.dist_eq]
  exact (H R n _ hn h2).trans_lt (half_lt_self hη)



theorem ae_tendsto_bandRadius_of_noAtoms (hβ : IsBridge β Pβ) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hf : Measurable f)
    (h0 : ∀ t, P {x | f x = t} = 0) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => √n * R.bandRadius ha n (samplePrefix n ω) f p) atTop
        (𝓝 (lawQuantile (Pβ.map fun ω => ⨆ u : I, |β u ω|) p)) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hf.aemeasurable).2 inferInstance
  have : NullSingletonClass (P.map f) := ⟨fun t => by
    rw [Measure.map_apply hf (measurableSet_singleton t)]
    exact h0 t⟩
  have h1 (t : ℝ) : cdf (P.map f) t = P.real {x | f x ≤ t} := by
    rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]
    rfl
  obtain ⟨t₀, ht₀⟩ : (1 / 2 : ℝ) ∈ Set.range (cdf (P.map f)) :=
    mem_range_of_exists_le_of_exists_ge
      (SpectralCollapse.continuous_cdf_of_nullSingletonClass (P.map f))
      ((tendsto_cdf_atBot (P.map f)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
      ((tendsto_cdf_atTop (P.map f)).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)).exists
  rw [h1] at ht₀
  have h2 := M.ae_tendsto_bandRadius P hβ ha hm hmn hf (t₀ := t₀) (by rw [ht₀]; norm_num)
    (by rw [ht₀]; norm_num) hp0 hp1
  simpa only [iSup_abs_bridge_level hβ hf P h0] using h2

end CovarianceLoss.Intervention.Mixture
