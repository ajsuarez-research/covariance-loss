import CovarianceLoss.GaussianInterval.ContinuousMapping
import CovarianceLoss.GaussianInterval.LimitIdentification
import StatLean.AsymptoticStatistics.ForMathlib.Contiguity











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter AsymptoticStatistics
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Slutsky

variable {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)] {E : Type*} [PseudoMetricSpace E]
  [MeasurableSpace E] [BorelSpace E] {P : ∀ k, Measure (𝒳 k)} [∀ k, IsProbabilityMeasure (P k)]
  {X Y : ∀ k, 𝒳 k → E} {ρ : ProbabilityMeasure E}



theorem tendsto_map_of_tendsto_dist (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hlim : Tendsto (fun k => ((P k).map (X k)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hd : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k => P k {x | δ ≤ dist (X k x) (Y k x)}) atTop (𝓝 0)) :
    Tendsto (fun k => ((P k).map (Y k)).toProbabilityMeasure) atTop (𝓝 ρ) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun A hA => ?_
  have h1 : ∀ δ : ℝ, 0 < δ → limsup (fun k => (P k).map (Y k) A) atTop ≤
      (ρ : Measure E) (Metric.cthickening δ A) := by
    intro δ hδ
    have hc := Metric.isClosed_cthickening (δ := δ) (E := A)
    calc limsup (fun k => (P k).map (Y k) A) atTop
        ≤ limsup ((fun k => (P k).map (X k) (Metric.cthickening δ A)) +
            fun k => P k {x | δ ≤ dist (X k x) (Y k x)}) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
          rw [Pi.add_apply, Measure.map_apply (hY k) hA.measurableSet,
            Measure.map_apply (hX k) hc.measurableSet]
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          rcases le_or_gt δ (dist (X k x) (Y k x)) with h | h
          · exact Or.inr h
          · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hx h.le)
      _ = limsup (fun k => (P k).map (X k) (Metric.cthickening δ A)) atTop :=
          ENNReal.limsup_add_of_right_tendsto_zero (hd δ hδ) _
      _ ≤ (ρ : Measure E) (Metric.cthickening δ A) :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hc
  have h2 : Tendsto (fun r => (ρ : Measure E) (Metric.cthickening r A)) (𝓝[>] 0)
      (𝓝 ((ρ : Measure E) A)) :=
    (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hA).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun r hr => h1 r hr)

end Slutsky

section LeCam

variable {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)] {E : Type*} [MeasurableSpace E]
  [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
  {P Q : ∀ k, Measure (𝒳 k)} [∀ k, IsProbabilityMeasure (P k)] {X : ∀ k, 𝒳 k → E}
  {ℓ : ∀ k, 𝒳 k → ℝ} {φ : E → ℝ} {ρ : ProbabilityMeasure E}



theorem weakConverges_prodMk_log (hX : ∀ k, Measurable (X k)) (hℓ : ∀ k, Measurable (ℓ k))
    (hφ : Continuous φ)
    (hlim : Tendsto (fun k => ((P k).map (X k)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hlog : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k => P k {x | δ ≤ |ℓ k x - φ (X k x)|}) atTop (𝓝 0)) :
    WeakConverges (fun k => (P k).map fun x => (X k x, ℓ k x))
      ((ρ : Measure E).map fun z => (z, φ z)) := by
  let : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hg : Continuous fun z : E => (z, φ z) := continuous_id.prodMk hφ
  have hXφ : ∀ k, Measurable fun x => (X k x, φ (X k x)) := fun k => hg.measurable.comp (hX k)
  have h1 : Tendsto (fun k => ((P k).map fun x => (X k x, φ (X k x))).toProbabilityMeasure) atTop
      (𝓝 (ρ.map fun z => (z, φ z))) := by
    have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hg
    refine h2.congr fun k => Subtype.ext ?_
    exact Measure.map_map hg.measurable (hX k)
  have h3 := tendsto_map_of_tendsto_dist hXφ (fun k => (hX k).prodMk (hℓ k)) h1 fun δ hδ => by
    refine (hlog δ hδ).congr fun k => ?_
    congr 1
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm,
      Real.dist_eq]
  exact fun F => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 F

 
theorem integral_exp_sub_min_le {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {ℓ : Ω → ℝ}
    (hℓ : Measurable ℓ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hsq : ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x) ^ 2) ∂m ≤ ENNReal.ofReal C) :
    ∫ x, (Real.exp (ℓ x) - min (Real.exp (ℓ x)) M) ∂m ≤ C / M := by
  have hme : Measurable fun x => Real.exp (ℓ x) ^ 2 := (Real.measurable_exp.comp hℓ).pow_const 2
  have hint : Integrable (fun x => Real.exp (ℓ x) ^ 2) m := by
    refine ⟨hme.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact hsq.trans_lt ENNReal.ofReal_lt_top
  have hle : ∫ x, Real.exp (ℓ x) ^ 2 ∂m ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      hme.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC hsq
  calc ∫ x, (Real.exp (ℓ x) - min (Real.exp (ℓ x)) M) ∂m
      ≤ ∫ x, Real.exp (ℓ x) ^ 2 / M ∂m := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hint.div_const M)
          (Eventually.of_forall fun x => ?_)
        · exact sub_nonneg.2 (min_le_left _ _)
        · change Real.exp (ℓ x) - min (Real.exp (ℓ x)) M ≤ Real.exp (ℓ x) ^ 2 / M
          rw [le_div_iff₀ hM]
          have h1 := Real.exp_pos (ℓ x)
          rcases le_total (Real.exp (ℓ x)) M with h | h
          · rw [min_eq_left h, sub_self, zero_mul]
            positivity
          · rw [min_eq_right h]
            nlinarith
    _ = (∫ x, Real.exp (ℓ x) ^ 2 ∂m) / M := integral_div _ _
    _ ≤ C / M := div_le_div_of_nonneg_right hle hM.le





theorem weakConverges_tilted [∀ k, IsProbabilityMeasure (Q k)] (hX : ∀ k, Measurable (X k))
    (hℓ : ∀ k, Measurable (ℓ k)) (hφ : Continuous φ)
    (hlim : Tendsto (fun k => ((P k).map (X k)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hlog : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k => P k {x | δ ≤ |ℓ k x - φ (X k x)|}) atTop (𝓝 0))
    (hQ : ∀ k, Q k = (P k).withDensity fun x => ENNReal.ofReal (Real.exp (ℓ k x))) {C : ℝ}
    (hC : 0 ≤ C)
    (hsq : ∀ k, ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ k x) ^ 2) ∂(P k) ≤ ENNReal.ofReal C)
    (hone : ∫⁻ z, ENNReal.ofReal (Real.exp (φ z)) ∂(ρ : Measure E) = 1) :
    WeakConverges (fun k => (Q k).map (X k))
      ((ρ : Measure E).withDensity fun z => ENNReal.ofReal (Real.exp (φ z))) := by
  have hg : Measurable fun z : E => (z, φ z) := measurable_id.prodMk hφ.measurable
  have hes : Measurable fun p : E × ℝ => Real.exp p.2 := Real.measurable_exp.comp measurable_snd
  have hexp : Measurable fun z : E => Real.exp (φ z) := Real.measurable_exp.comp hφ.measurable
  have hint : Integrable (fun z : E => Real.exp (φ z)) (ρ : Measure E) := by
    refine ⟨hexp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le), hone]
    exact ENNReal.one_lt_top
  have h1 := Contiguity.weak_limit_under_Q_of_lecam_third P Q X ℓ hX hℓ hQ
    ((ρ : Measure E).map fun z => (z, φ z)) (weakConverges_prodMk_log hX hℓ hφ hlim hlog)
    (fun ε hε => ⟨C / ε + 1, by positivity, 0, fun k _ => by
      refine (integral_exp_sub_min_le (hℓ k) hC (by positivity) (hsq k)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h2 : ε * (C / ε + 1) = C + ε := by field_simp
      linarith⟩)
    ((integrable_map_measure hes.aestronglyMeasurable hg.aemeasurable).2 hint)
    (by
      rw [integral_map hg.aemeasurable hes.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (Real.exp_pos _).le)
          hexp.aestronglyMeasurable, hone, ENNReal.toReal_one])
  have h2 : (((ρ : Measure E).map fun z => (z, φ z)).withDensity
      fun p => ENNReal.ofReal (Real.exp p.2)).map Prod.fst =
        (ρ : Measure E).withDensity fun z => ENNReal.ofReal (Real.exp (φ z)) := by
    rw [Measure.withDensity_map_eq_map_withDensity _ _ hg _ hes.ennreal_ofReal,
      Measure.map_map measurable_fst hg]
    exact Measure.map_id
  rwa [h2] at h1

end LeCam

section Mapping

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X] {μs : ℕ → Measure X} {μ : Measure X} [IsProbabilityMeasure μ]



theorem weakConverges_map_of_ae_continuousAt [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (hp : ∀ᶠ k in atTop, IsProbabilityMeasure (μs k)) (h : WeakConverges μs μ)
    {f : X → Y} (hf : Measurable f) (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    WeakConverges (fun k => (μs k).map f) (μ.map f) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hp
  have : ∀ k, IsProbabilityMeasure (μs (k + k₀)) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have h1 : Tendsto (fun k => (μs (k + k₀)).toProbabilityMeasure) atTop
      (𝓝 μ.toProbabilityMeasure) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F =>
      (tendsto_add_atTop_iff_nat k₀).2 (h F)
  have h2 := tendsto_map_of_ae_continuousAt h1 hf hc
  intro F
  exact (tendsto_add_atTop_iff_nat k₀).1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2 F)



theorem limsup_measure_le_of_weakConverges (hp : ∀ᶠ k in atTop, IsProbabilityMeasure (μs k))
    (h : WeakConverges μs μ) {F : Set X} (hF : IsClosed F) :
    limsup (fun k => μs k F) atTop ≤ μ F := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hp
  have : ∀ k, IsProbabilityMeasure (μs (k + k₀)) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have h1 : Tendsto (fun k => (μs (k + k₀)).toProbabilityMeasure) atTop
      (𝓝 μ.toProbabilityMeasure) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun G =>
      (tendsto_add_atTop_iff_nat k₀).2 (h G)
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1 hF
  rwa [← limsup_nat_add (fun k => μs k F) k₀]

end Mapping

section Interval

variable {K : ℝ≥0}



noncomputable def intervalPair (K : ℝ≥0) (h u : ℝ) (z : ℝ × ℝ × fourthMomentBall K) : ℝ × ℝ :=
  (z.2.1 + lawMidpoint ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u - h,
    lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u)

theorem measurable_intervalPair (h u : ℝ) : Measurable (intervalPair K h u) := by
  have hp : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      ((z.2.2 : ProbabilityMeasure ℝ), u) :=
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
  have h1 : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      lawMidpoint ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
      (f := fun z : ℝ × ℝ × fourthMomentBall K => ((z.2.2 : ProbabilityMeasure ℝ), u))
      measurable_lawMidpoint hp
  have h2 : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
      (f := fun z : ℝ × ℝ × fourthMomentBall K => ((z.2.2 : ProbabilityMeasure ℝ), u))
      measurable_lawHalfWidth hp
  exact (((measurable_fst.comp measurable_snd).add h1).sub_const h).prodMk h2



theorem continuousAt_intervalPair {h u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {z : ℝ × ℝ × fourthMomentBall K}
    (hc1 : ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2))
    (hc2 : ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 - u) / 2)) :
    ContinuousAt (intervalPair K h u) z := by
  refine tendsto_of_seq_tendsto fun zs hlim => ?_
  have hy : Tendsto (fun n => (zs n).2.1) atTop (𝓝 z.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto z).comp hlim
  have hν : Tendsto (fun n => ((zs n).2.2 : ProbabilityMeasure ℝ)) atTop
      (𝓝 (z.2.2 : ProbabilityMeasure ℝ)) :=
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).tendsto z).comp hlim
  have h1 := tendsto_lawQuantile_of_continuousAt hν
    (p := (1 + u) / 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩ hc1
  have h2 := tendsto_lawQuantile_of_continuousAt hν
    (p := (1 - u) / 2) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hc2
  exact ((hy.add ((h1.add h2).div_const 2)).sub_const h).prodMk_nhds ((h1.sub h2).div_const 2)

 
theorem isClosed_abs_le : IsClosed {p : ℝ × ℝ | |p.1| ≤ p.2} :=
  isClosed_le (continuous_abs.comp continuous_fst) continuous_snd

theorem preimage_intervalPair (h u : ℝ) :
    intervalPair K h u ⁻¹' {p : ℝ × ℝ | |p.1| ≤ p.2} = coverEvent K h u := rfl

variable {R : ℕ → Measure (ℝ × ℝ × fourthMomentBall K)} {S : Measure (ℝ × ℝ × fourthMomentBall K)}
  [IsProbabilityMeasure S]



theorem weakConverges_intervalPair (hp : ∀ᶠ k in atTop, IsProbabilityMeasure (R k))
    (hR : WeakConverges R S) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ᵐ z ∂S,
      ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2) ∧
        ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 - u) / 2))
    (h : ℝ) :
    WeakConverges (fun k => (R k).map (intervalPair K h u)) (S.map (intervalPair K h u)) :=
  weakConverges_map_of_ae_continuousAt hp hR (measurable_intervalPair h u)
    (hc.mono fun _ hz => continuousAt_intervalPair hu hz.1 hz.2)



theorem limsup_coverEvent_le (hp : ∀ᶠ k in atTop, IsProbabilityMeasure (R k))
    (hR : WeakConverges R S) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ᵐ z ∂S,
      ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2) ∧
        ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 - u) / 2))
    (h : ℝ) :
    limsup (fun k => R k (coverEvent K h u)) atTop ≤ S (coverEvent K h u) := by
  have hm := measurable_intervalPair (K := K) h u
  have h1 := limsup_measure_le_of_weakConverges
    (hp.mono fun k _ => inferInstance)
    (weakConverges_intervalPair hp hR hu hc h) isClosed_abs_le
  simpa only [Measure.map_apply hm isClosed_abs_le.measurableSet, preimage_intervalPair] using h1

end Interval

end CovarianceLoss.GaussianInterval
