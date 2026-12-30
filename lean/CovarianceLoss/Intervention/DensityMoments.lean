import CovarianceLoss.Intervention.UniformDensities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen


















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology



theorem uniformIntegrable_of_lintegral_rpow {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {g : ℕ → S → ℝ} (hg : ∀ n, Measurable (g n)) (h0 : ∀ n y, 0 ≤ g n y)
    {r : ℝ} (hr : 1 < r) (hb : ⨆ n, ∫⁻ y, ENNReal.ofReal (g n y) ^ r ∂μ < ∞) :
    UniformIntegrable g 1 μ := by
  have hr0 : 0 < r := one_pos.trans hr
  have hq1 : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hqt : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  set C : ℝ≥0∞ := (⨆ n, ∫⁻ y, ENNReal.ofReal (g n y) ^ r ∂μ) ^ (1 / r) with hC
  have hCt : C ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hb.ne).ne
  have h1 (n : ℕ) : eLpNorm (g n) (ENNReal.ofReal r) μ ≤ C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top (hg n).aestronglyMeasurable, hqt]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (le_iSup (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ^ r ∂μ) n)
    exact lintegral_congr fun y => by rw [Real.eNorm_of_nonneg (h0 n y)]
  have h2 (n : ℕ) (s : Set S) : eLpNorm (g n) 1 (μ.restrict s) ≤ C * μ s ^ (1 - 1 / r) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 (hg n).aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ, hqt, ENNReal.toReal_one, div_one]
    exact mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (h1 n)) le_rfl
  have h3 : 0 < 1 - 1 / r := sub_pos.2 ((div_lt_one hr0).2 hr)
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hCt h3) (fun _ => bot_le) fun δ => ?_
    exact iSup_le fun n => iSup₂_le fun s hs => (h2 n s).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs h3.le))
  · refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.mul_lt_top hCt.lt_top
      (ENNReal.rpow_lt_top_of_nonneg h3.le (measure_ne_top μ Set.univ)))
    have h4 := h2 n Set.univ
    rwa [Measure.restrict_univ] at h4

section Moments

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {p : ℕ → Ω → Measure S} {α : Kernel Ω S}
  [IsProbabilityMeasure P] [IsMarkovKernel α] [∀ n ω, IsProbabilityMeasure (p n ω)]
  {ν : Measure S} {f : ℕ → Ω × S → ℝ}




theorem PredictiveLimit.ae_absolutelyContinuous_of_moments [TopologicalSpace S] [PolishSpace S]
    [BorelSpace S] [SigmaFinite ν] (h : PredictiveLimit P ℱ p α) (hf : IsPredictiveDensity P p ν f)
    (hb : ∀ K : Set S, IsCompact K → ν K < ∞ → ∃ r : ℝ, 1 < r ∧
      ∀ᵐ ω ∂P, ⨆ n, ∫⁻ y in K, ENNReal.ofReal (f n (ω, y)) ^ r ∂ν < ∞) :
    ∀ᵐ ω ∂P, α ω ≪ ν := by
  refine (h.ae_absolutelyContinuous_iff_uniformIntegrable hf).2 fun K hK hνK => ?_
  obtain ⟨r, hr, h1⟩ := hb K hK hνK
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  filter_upwards [h1] with ω hω
  exact uniformIntegrable_of_lintegral_rpow
    (fun n => (hf.measurable n).comp measurable_prodMk_left) (fun n y => hf.nonneg n (ω, y)) hr hω

omit [IsMarkovKernel α] in
theorem IsPredictiveDensity.integrable (hf : IsPredictiveDensity P p ν f) {K : Set S}
    (hK : MeasurableSet K) (hνK : ν K < ∞) (n : ℕ) : Integrable (f n) (P.prod (ν.restrict K)) := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine ⟨(hf.measurable n).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf.nonneg n))).2 ?_⟩
  rw [lintegral_prod _ (hf.measurable n).ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) ?_
  · filter_upwards [hf.eq_withDensity n] with ω hω
    rw [← withDensity_apply _ hK, ← hω]
    exact prob_le_one
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top

omit [IsMarkovKernel α] in


theorem PredictiveLimit.density_ae_eq_condExp [MeasurableSpace.CountablyGenerated S]
    (h : PredictiveLimit P ℱ p α) (hf : IsPredictiveDensity P p ν f) {K : Set S}
    (hK : MeasurableSet K) (hνK : ν K < ∞) {n j : ℕ} (hnj : n ≤ j) : f n =ᵐ[P.prod (ν.restrict K)]
      (P.prod (ν.restrict K))[f j | (ℱ n).prod mS] := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfi := hf.integrable hK hνK j
  have h1 (B : Set S) (hB : MeasurableSet B) : (fun ω => ((p n ω).restrict K).real B) =ᵐ[P]
      P[fun ω => ∫ y in B, f j (ω, y) ∂(ν.restrict K) | ℱ n] := by
    have h2 : (fun ω => ((p n ω).restrict K).real B) = fun ω => (p n ω).real (B ∩ K) :=
      funext fun ω => measureReal_restrict_apply hB
    have h3 : (fun ω => (p j ω).real (B ∩ K)) =ᵐ[P]
        fun ω => ∫ y in B, f j (ω, y) ∂(ν.restrict K) := by
      filter_upwards [hf.eq_withDensity j] with ω hω
      rw [Measure.restrict_restrict hB, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun y => hf.nonneg j (ω, y))
        ((hf.measurable j).comp measurable_prodMk_left).aestronglyMeasurable,
        ← withDensity_apply _ (hB.inter hK), ← hω, measureReal_def]
    rw [h2]
    exact (h.condExp n (hB.inter hK)).trans
      ((condExp_condExp_of_le (ℱ.mono hnj) (ℱ.le j)).symm.trans
        (condExp_congr_ae ((h.condExp j (hB.inter hK)).symm.trans h3)))
  have h2 := ae_eq_withDensity_condExp (ℱ.le n) hfi (hf.nonneg j) (κ := fun ω => (p n ω).restrict K)
    (fun ω => inferInstance) h1
  have hcm : Measurable ((P.prod (ν.restrict K))[f j | (ℱ n).prod mS]) :=
    ((stronglyMeasurable_condExp (μ := P.prod (ν.restrict K)) (m := (ℱ n).prod mS) (f := f j)).mono
      (prod_sigma_le (ℱ.le n))).measurable
  have h3 : ∀ᵐ ω ∂P, ∀ᵐ y ∂(ν.restrict K),
      0 ≤ ((P.prod (ν.restrict K))[f j | (ℱ n).prod mS]) (ω, y) :=
    Measure.ae_ae_of_ae_prod (condExp_nonneg (ae_of_all _ (hf.nonneg j)))
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hf.measurable n) hcm)).2 ?_
  filter_upwards [h2, h3, hf.eq_withDensity n] with ω h4 h5 h6
  rw [h6, restrict_withDensity hK] at h4
  have h7 := (withDensity_eq_iff_of_sigmaFinite (μ := ν.restrict K)
    (f := fun y => ENNReal.ofReal (f n (ω, y)))
    (g := fun y => ENNReal.ofReal (((P.prod (ν.restrict K))[f j | (ℱ n).prod mS]) (ω, y)))
    ((hf.measurable n).comp measurable_prodMk_left).ennreal_ofReal.aemeasurable
    (hcm.comp measurable_prodMk_left).ennreal_ofReal.aemeasurable).1 h4
  filter_upwards [h7, h5] with y h8 h9
  exact (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg n _) h9).1 h8

omit [IsProbabilityMeasure P] [IsMarkovKernel α] [∀ n ω, IsProbabilityMeasure (p n ω)] in


theorem submartingale_partial_moment [IsFiniteMeasure P] [IsFiniteMeasure ν] {F : ℕ → Ω × S → ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hF : ∀ n, StronglyMeasurable[(ℱ n).prod mS] (F n))
    (hi : ∀ n, Integrable (fun z => ‖F n z‖ ^ r) (P.prod ν))
    (hm : ∀ n, F n =ᵐ[P.prod ν] (P.prod ν)[F (n + 1) | (ℱ n).prod mS]) :
    Submartingale (fun n ω => ∫ y, ‖F n (ω, y)‖ ^ r ∂ν) ℱ P := by
  refine submartingale_nat (fun n => ?_) (fun n => (hi n).integral_prod_left) fun n => ?_
  · have h1 : StronglyMeasurable[(ℱ n).prod mS] fun z => ‖F n z‖ ^ r :=
      (Real.continuous_rpow_const (zero_le_one.trans hr)).comp_stronglyMeasurable (hF n).norm
    have h2 := stronglyMeasurable_partial_integral (ν := ν) h1
    exact h2
  · have h1 := setIntegral_condExp_prod (ℱ.le n) (hi (n + 1)) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h1
    have h2 : ∀ᵐ z ∂(P.prod ν), ‖F n z‖ ^ r ≤
        ((P.prod ν)[fun z => ‖F (n + 1) z‖ ^ r | (ℱ n).prod mS]) z := by
      filter_upwards [hm n, Integrable.norm_condExp_rpow_le (m := (ℱ n).prod mS) hr
        (hi (n + 1))] with z h3 h4
      rw [h3]
      exact h4
    filter_upwards [h1, Measure.ae_ae_of_ae_prod h2, (hi n).prod_right_ae,
      (integrable_condExp (μ := P.prod ν) (m := (ℱ n).prod mS)
        (f := fun z => ‖F (n + 1) z‖ ^ r)).prod_right_ae] with ω h3 h4 h5 h6
    rw [← h3]
    exact integral_mono_ae h5 h6 h4

omit [IsMarkovKernel α] in


theorem PredictiveLimit.ae_iSup_lintegral_rpow_lt_top [MeasurableSpace.CountablyGenerated S]
    (h : PredictiveLimit P ℱ p α) (hf : IsPredictiveDensity P p ν f) {K : Set S}
    (hK : MeasurableSet K) (hνK : ν K < ∞) {r : ℝ} (hr : 1 ≤ r)
    (hb : ⨆ n, ∫⁻ ω, ∫⁻ y in K, ENNReal.ofReal (f n (ω, y)) ^ r ∂ν ∂P < ∞) :
    ∀ᵐ ω ∂P, ⨆ n, ∫⁻ y in K, ENNReal.ofReal (f n (ω, y)) ^ r ∂ν < ∞ := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set μ := P.prod (ν.restrict K) with hμ
  set F : ℕ → Ω × S → ℝ := fun n => μ[f n | (ℱ n).prod mS] with hF
  have hFf (n : ℕ) : f n =ᵐ[μ] F n := h.density_ae_eq_condExp hf hK hνK le_rfl
  have hstep (n : ℕ) : F n =ᵐ[μ] μ[F (n + 1) | (ℱ n).prod mS] :=
    (hFf n).symm.trans ((h.density_ae_eq_condExp hf hK hνK n.le_succ).trans
      (condExp_congr_ae (hFf (n + 1))))
  have hint (n : ℕ) : Integrable (fun z => ‖F n z‖ ^ r) μ := by
    have h1 : Integrable (fun z => f n z ^ r) μ := by
      refine ⟨((hf.measurable n).pow_const r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun z => Real.rpow_nonneg (hf.nonneg n z) r)).2 ?_⟩
      rw [lintegral_prod _ ((hf.measurable n).pow_const r).ennreal_ofReal.aemeasurable]
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (le_iSup (fun n => ∫⁻ ω, ∫⁻ y in K,
        ENNReal.ofReal (f n (ω, y)) ^ r ∂ν ∂P) n) hb)
      exact lintegral_congr fun ω => lintegral_congr fun y =>
        (ENNReal.ofReal_rpow_of_nonneg (hf.nonneg n _) hr0).symm
    refine h1.congr ?_
    filter_upwards [hFf n] with z hz
    rw [← hz, Real.norm_of_nonneg (hf.nonneg n z)]
  set X : ℕ → Ω → ℝ := fun n ω => ∫ y, ‖F n (ω, y)‖ ^ r ∂(ν.restrict K) with hX
  have hX0 (n : ℕ) (ω : Ω) : 0 ≤ X n ω :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) r
  have hG (n : ℕ) : ∀ᵐ ω ∂P, ∫⁻ y in K, ENNReal.ofReal (f n (ω, y)) ^ r ∂ν =
      ENNReal.ofReal (X n ω) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hFf n), (hint n).prod_right_ae] with ω h1 h2
    rw [hX, ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) r)]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with y hy
    rw [← hy, Real.norm_of_nonneg (hf.nonneg n _),
      ENNReal.ofReal_rpow_of_nonneg (hf.nonneg n _) hr0]
  have hsub : Submartingale X ℱ P :=
    submartingale_partial_moment hr (fun n => stronglyMeasurable_condExp) hint hstep
  have hbdd : ⨆ n, eLpNorm (X n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_mono fun n => le_of_eq ?_) hb
    rw [eLpNorm_one_eq_lintegral_eNorm (hint n).integral_prod_left.aestronglyMeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hG n] with ω hω
    rw [hω, Real.eNorm_of_nonneg (hX0 n ω)]
  filter_upwards [hsub.ae_tendsto_limitProcess hbdd, ae_all_iff.2 hG] with ω h1 h2
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  simp_rw [h2]
  exact lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩))
    ENNReal.ofReal_lt_top




theorem PredictiveLimit.ae_absolutelyContinuous_of_expected_moments [TopologicalSpace S]
    [PolishSpace S] [BorelSpace S] [SigmaFinite ν] (h : PredictiveLimit P ℱ p α)
    (hf : IsPredictiveDensity P p ν f)
    (hb : ∀ K : Set S, IsCompact K → ν K < ∞ → ∃ r : ℝ, 1 < r ∧
      ⨆ n, ∫⁻ ω, ∫⁻ y in K, ENNReal.ofReal (f n (ω, y)) ^ r ∂ν ∂P < ∞) :
    ∀ᵐ ω ∂P, α ω ≪ ν := by
  refine h.ae_absolutelyContinuous_of_moments hf fun K hK hνK => ?_
  obtain ⟨r, hr, h1⟩ := hb K hK hνK
  exact ⟨r, hr, h.ae_iSup_lintegral_rpow_lt_top hf hK.measurableSet hνK hr.le h1⟩

end Moments

end CovarianceLoss.Intervention
