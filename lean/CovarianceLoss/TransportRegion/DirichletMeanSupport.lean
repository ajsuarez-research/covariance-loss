import CovarianceLoss.FeatureKernel
import CovarianceLoss.StickFeatureMoments
import CovarianceLoss.TransportRegion.DirichletSupport
import Mathlib.Analysis.Convex.Integral
























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion



theorem betaMeasure_ball_pos {s : ℝ} (hs : 0 < s) {w ε : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) : 0 < betaMeasure s 1 (Metric.ball w ε) := by
  have hm : Measurable (betaPDF s 1) := (measurable_betaPDFReal _ _).ennreal_ofReal
  have hsub : Set.Ioo (max 0 (w - ε)) (min 1 (w + ε)) ⊆
      Function.support (betaPDF s 1) ∩ Metric.ball w ε := by
    intro x hx
    have hx1 : 0 < x := (le_max_left _ _).trans_lt hx.1
    have hx2 : x < 1 := hx.2.trans_le (min_le_left _ _)
    refine ⟨?_, ?_⟩
    · rw [Function.mem_support, betaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact betaPDFReal_pos hx1 hx2 hs one_pos
    · rw [Real.ball_eq_Ioo]
      exact ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩
  rw [betaMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet, setLIntegral_pos_iff hm]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  simp only [max_lt_iff, lt_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hw.1, hw.2]

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y]



theorem mk_mem_support_prod {μ : Measure X} {ν : Measure Y} [SFinite ν] {x : X} {y : Y}
    (hx : x ∈ μ.support) (hy : y ∈ ν.support) : (x, y) ∈ (μ.prod ν).support := by
  rw [Measure.mem_support_iff_forall] at hx hy ⊢
  intro U hU
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hU
  have h1 : 0 < μ u * ν v := ENNReal.mul_pos (hx u hu).ne' (hy v hv).ne'
  rw [← Measure.prod_prod] at h1
  exact h1.trans_le (measure_mono huv)



theorem exists_seq_tendsto_of_mem_support [FrechetUrysohnSpace X] {μ : Measure X} {x : X}
    (hx : x ∈ μ.support) {F : Set X} (hF : F ∈ ae μ) :
    ∃ u : ℕ → X, (∀ k, u k ∈ F) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.1
    (Measure.support_subset_of_isClosed isClosed_closure (mem_of_superset hF subset_closure) hx)

end Product

section Stick

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B s : ℝ}

omit [CompleteSpace H] [SecondCountableTopology H] in
 
theorem measurable_featureMean (hΦ : StronglyMeasurable Φ) :
    Measurable fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E) :=
  (stronglyMeasurable_feature_mean (Q := evaluation E) (evaluation E).measurable hΦ).measurable

omit [SecondCountableTopology H] in


theorem featureMean_stickLaw_fixed (hs : 0 < s) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ x, ‖Φ x‖ ≤ B) :
    (stickLaw s hs q).map (fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) =
      (((betaMeasure s 1).prod q).prod (stickLaw s hs q)).map
        fun z : (ℝ × E) × ProbabilityMeasure E ↦
          z.1.1 • (∫ x, Φ x ∂(z.2 : Measure E)) + (1 - z.1.1) • Φ z.1.2 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have h1 : ∀ᵐ z ∂(betaMeasure s 1).prod q, 0 < z.1 ∧ z.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
  have h2 : ∀ᵐ z ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      0 < z.1.1 ∧ z.1.1 < 1 := Measure.quasiMeasurePreserving_fst.ae h1
  conv_lhs => rw [← stickLaw_refresh hs q]
  rw [Measure.map_map (measurable_featureMean hΦ) measurable_refresh]
  refine Measure.map_congr ?_
  filter_upwards [h2] with z hz
  exact refresh_feature hΦ hb z.1.1 hz z.1.2 z.2



theorem smul_add_mem_support_featureMean (hs : 0 < s) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ x, ‖Φ x‖ ≤ B) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {y t : H}
    (hy : y ∈ (q.map Φ).support)
    (ht : t ∈ ((stickLaw s hs q).map
      fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support) :
    w • t + (1 - w) • y ∈ ((stickLaw s hs q).map
      fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hmean := measurable_featureMean (E := E) hΦ
  have hg : Measurable fun z : (ℝ × E) × ProbabilityMeasure E ↦
      z.1.1 • (∫ x, Φ x ∂(z.2 : Measure E)) + (1 - z.1.1) • Φ z.1.2 :=
    (measurable_fst.fst.smul (hmean.comp measurable_snd)).add
      ((measurable_const.sub measurable_fst.fst).smul (hΦ.measurable.comp measurable_fst.snd))
  refine Metric.nhds_basis_ball.mem_measureSupport.2 fun r hr ↦ ?_
  have hG : Continuous fun z : ℝ × H × H ↦ z.1 • z.2.2 + (1 - z.1) • z.2.1 := by fun_prop
  have hpre : (fun z : ℝ × H × H ↦ z.1 • z.2.2 + (1 - z.1) • z.2.1) ⁻¹'
      Metric.ball (w • t + (1 - w) • y) r ∈ 𝓝 (w, y, t) :=
    hG.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hβ := betaMeasure_ball_pos hs hw hε
  have hq : 0 < q (Φ ⁻¹' Metric.ball y ε) := by
    rw [← Measure.map_apply hΦ.measurable Metric.isOpen_ball.measurableSet]
    exact Metric.nhds_basis_ball.mem_measureSupport.1 hy ε hε
  have hL : 0 < stickLaw s hs q ((fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) ⁻¹'
      Metric.ball t ε) := by
    rw [← Measure.map_apply hmean Metric.isOpen_ball.measurableSet]
    exact Metric.nhds_basis_ball.mem_measureSupport.1 ht ε hε
  have hrect : (Metric.ball w ε ×ˢ (Φ ⁻¹' Metric.ball y ε)) ×ˢ
      ((fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) ⁻¹' Metric.ball t ε) ⊆
      (fun z : (ℝ × E) × ProbabilityMeasure E ↦
        z.1.1 • (∫ x, Φ x ∂(z.2 : Measure E)) + (1 - z.1.1) • Φ z.1.2) ⁻¹'
        Metric.ball (w • t + (1 - w) • y) r := by
    rintro ⟨⟨w', x⟩, p⟩ ⟨⟨h1, h2⟩, h3⟩
    have hmem : (w', Φ x, ∫ x, Φ x ∂(p : Measure E)) ∈ Metric.ball (w, y, t) ε := by
      rw [← ball_prod_same, ← ball_prod_same]
      exact ⟨h1, h2, h3⟩
    exact hball hmem
  rw [featureMean_stickLaw_fixed hs hΦ hb, Measure.map_apply hg Metric.isOpen_ball.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hrect)
  rw [Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.mul_pos hβ.ne' hq.ne').ne' hL.ne'



theorem support_featureMean_stickLaw (hs : 0 < s) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ x, ‖Φ x‖ ≤ B) :
    ((stickLaw s hs q).map fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support =
      closure (convexHull ℝ (q.map Φ).support) := by
  have hmean := measurable_featureMean (E := E) hΦ
  refine Set.Subset.antisymm ?_ ?_
  · have hae : ∀ᵐ t ∂(stickLaw s hs q).map
        (fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)),
        t ∈ closure (convexHull ℝ (q.map Φ).support) := by
      refine (ae_map_iff hmean.aemeasurable isClosed_closure.measurableSet).2 ?_
      filter_upwards [ae_support_map_eq (stickLaw_beta hs q) hΦ.measurable] with p hp
      have h1 : ∀ᵐ x ∂(p : Measure E), Φ x ∈ ((p : Measure E).map Φ).support :=
        ae_of_ae_map hΦ.measurable.aemeasurable Measure.support_mem_ae
      have h2 : ∀ᵐ x ∂(p : Measure E), Φ x ∈ closure (convexHull ℝ (q.map Φ).support) := by
        filter_upwards [h1] with x hx
        exact subset_closure (subset_convexHull ℝ _ (hp ▸ hx))
      exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure h2
        (Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))
    exact Measure.support_subset_of_isClosed isClosed_closure hae
  · have hne : ((stickLaw s hs q).map
        fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) ≠ 0 := by
      have : IsProbabilityMeasure ((stickLaw s hs q).map
          fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) :=
        (Measure.isProbabilityMeasure_map_iff hmean.aemeasurable).2 inferInstance
      exact IsProbabilityMeasure.ne_zero _
    obtain ⟨t₀, ht₀⟩ := Measure.nonempty_support hne
    have hP : Convex ℝ {c : H | ∀ t ∈ ((stickLaw s hs q).map
        fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support,
        ∀ w ∈ Set.Icc (0 : ℝ) 1, w • t + (1 - w) • c ∈ ((stickLaw s hs q).map
          fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support} := by
      intro c₁ hc₁ c₂ hc₂ a b ha hb' hab t ht w hw
      have hwb : 0 ≤ (1 - w) * b := mul_nonneg (sub_nonneg.2 hw.2) hb'
      have hwa : 0 ≤ (1 - w) * a := mul_nonneg (sub_nonneg.2 hw.2) ha
      by_cases h0 : w + (1 - w) * b = 0
      · have hw0 : w = 0 := by linarith [hw.1]
        have hb0 : b = 0 := by
          rw [hw0] at h0
          linarith
        have ha1 : a = 1 := by linarith
        have h := hc₁ t ht 0 ⟨le_rfl, zero_le_one⟩
        simpa [hw0, hb0, ha1] using h
      · have hpos : 0 < w + (1 - w) * b := lt_of_le_of_ne (by linarith [hw.1]) (Ne.symm h0)
        have hle : w + (1 - w) * b ≤ 1 := by
          have hb1 : b = 1 - a := by linarith
          have : (1 - w) * b = (1 - w) - (1 - w) * a := by
            rw [hb1]
            ring
          linarith
        have h1 := hc₂ t ht (w / (w + (1 - w) * b))
          ⟨div_nonneg hw.1 hpos.le, (div_le_one hpos).2 (by linarith)⟩
        have h2 := hc₁ _ h1 (w + (1 - w) * b) ⟨hpos.le, hle⟩
        have e1 : (w + (1 - w) * b) * (w / (w + (1 - w) * b)) = w := by
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ h0]
        have e2 : (w + (1 - w) * b) * (1 - w / (w + (1 - w) * b)) = (1 - w) * b := by
          rw [mul_sub, mul_one, e1]
          ring
        have e3 : 1 - (w + (1 - w) * b) = (1 - w) * a := by
          have ha1 : a = 1 - b := by linarith
          rw [ha1]
          ring
        have e : (w + (1 - w) * b) • ((w / (w + (1 - w) * b)) • t +
            (1 - w / (w + (1 - w) * b)) • c₂) + (1 - (w + (1 - w) * b)) • c₁ =
            w • t + (1 - w) • (a • c₁ + b • c₂) := by
          rw [smul_add, smul_smul, smul_smul, e1, e2, e3, smul_add, smul_smul, smul_smul]
          abel
        rwa [e] at h2
    have hS : (q.map Φ).support ⊆ {c : H | ∀ t ∈ ((stickLaw s hs q).map
        fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support,
        ∀ w ∈ Set.Icc (0 : ℝ) 1, w • t + (1 - w) • c ∈ ((stickLaw s hs q).map
          fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)).support} :=
      fun y hy t ht w hw ↦ smul_add_mem_support_featureMean hs hΦ hb hw hy ht
    refine closure_minimal (fun c hc ↦ ?_) Measure.isClosed_support
    have h := convexHull_min hS hP hc t₀ ht₀ 0 ⟨le_rfl, zero_le_one⟩
    simpa using h



theorem mem_support_beta_prod_featureMean (hs : 0 < s) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ x, ‖Φ x‖ ≤ B) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {c : H}
    (hc : c ∈ closure (convexHull ℝ (q.map Φ).support)) :
    (w, c) ∈ ((betaMeasure s 1).prod ((stickLaw s hs q).map
      fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E))).support := by
  have hmean := measurable_featureMean (E := E) hΦ
  have : IsProbabilityMeasure ((stickLaw s hs q).map
      fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E)) :=
    (Measure.isProbabilityMeasure_map_iff hmean.aemeasurable).2 inferInstance
  refine mk_mem_support_prod ?_ ?_
  · exact Metric.nhds_basis_ball.mem_measureSupport.2 fun ε hε ↦ betaMeasure_ball_pos hs hw hε
  · rwa [support_featureMean_stickLaw hs hΦ hb]

end Stick

end CovarianceLoss.TransportRegion
