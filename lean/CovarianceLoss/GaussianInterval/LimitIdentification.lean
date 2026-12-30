import CovarianceLoss.GaussianInterval.RandomLaw
import CovarianceLoss.GaussianInterval.TiltTransfer
import CovarianceLoss.GaussianInterval.WassersteinLine











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem continuousAt_lawQuantile_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : ℝ) :
    (p ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile ν) p) ↔
      ∀ m : ℕ, ∃ n : ℕ, 0 < p - 1 / ((n : ℝ) + 1) ∧ p + 1 / ((n : ℝ) + 1) < 1 ∧
        lawQuantile ν (p + 1 / ((n : ℝ) + 1)) <
          lawQuantile ν (p - 1 / ((n : ℝ) + 1)) + 1 / ((m : ℝ) + 1) := by
  constructor
  · rintro ⟨hp, hc⟩ m
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun n : ℕ => p - 1 / ((n : ℝ) + 1)) atTop (𝓝 p) := by
      simpa using hinv.const_sub p
    have hadd : Tendsto (fun n : ℕ => p + 1 / ((n : ℝ) + 1)) atTop (𝓝 p) := by
      simpa using hinv.const_add p
    have h1 := hsub.eventually (lt_mem_nhds hp.1)
    have h2 := hadd.eventually (gt_mem_nhds hp.2)
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h3 : Tendsto (fun n : ℕ => lawQuantile ν (p + 1 / ((n : ℝ) + 1)) -
        lawQuantile ν (p - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (hc.tendsto.comp hadd).sub (hc.tendsto.comp hsub)
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((h1.and h2).and (h3.eventually (gt_mem_nhds hm))).exists
    exact ⟨n, hn1, hn2, by linarith⟩
  · intro h
    have hp : p ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨n, h1, h2, _⟩ := h 0
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
    refine ⟨hp, Metric.continuousAt_iff.mpr fun ε hε => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, h1, h2, h3⟩ := h m
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨1 / ((n : ℝ) + 1), hn, fun {q} hq => ?_⟩
    rw [Real.dist_eq, abs_lt] at hq
    have hq0 : p - 1 / ((n : ℝ) + 1) ≤ q := by linarith [hq.1]
    have hq1 : q ≤ p + 1 / ((n : ℝ) + 1) := by linarith [hq.2]
    have a1 := lawQuantile_mono ν h1 hq0 (hq1.trans_lt h2)
    have a2 := lawQuantile_mono ν (h1.trans_le hq0) hq1 h2
    have a3 := lawQuantile_mono ν h1 (by linarith : p - 1 / ((n : ℝ) + 1) ≤ p) hp.2
    have a4 := lawQuantile_mono ν hp.1 (by linarith : p ≤ p + 1 / ((n : ℝ) + 1)) h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem measurableSet_continuousAt_lawQuantile :
    MeasurableSet {x : ProbabilityMeasure ℝ × ℝ |
      x.2 ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (x.1 : Measure ℝ)) x.2} := by
  have hset : {x : ProbabilityMeasure ℝ × ℝ |
      x.2 ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (x.1 : Measure ℝ)) x.2} =
      ⋂ m : ℕ, ⋃ n : ℕ, ({x | 0 < x.2 - 1 / ((n : ℝ) + 1)} ∩
        ({x | x.2 + 1 / ((n : ℝ) + 1) < 1} ∩
          {x | lawQuantile (x.1 : Measure ℝ) (x.2 + 1 / ((n : ℝ) + 1)) <
            lawQuantile (x.1 : Measure ℝ) (x.2 - 1 / ((n : ℝ) + 1)) + 1 / ((m : ℝ) + 1)})) := by
    ext x
    simp only [mem_ofPred_eq, continuousAt_lawQuantile_iff, mem_iInter, mem_iUnion, mem_inter_iff]
  rw [hset]
  have hq : ∀ c : ℝ, Measurable fun x : ProbabilityMeasure ℝ × ℝ =>
      lawQuantile (x.1 : Measure ℝ) (x.2 + c) := by
    intro c
    have hx : Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1, x.2 + c) :=
      measurable_fst.prodMk (measurable_snd.add_const c)
    exact Measurable.comp
      (g := fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2)
      (f := fun x : ProbabilityMeasure ℝ × ℝ => (x.1, x.2 + c)) measurable_lawQuantile hx
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => ?_
  refine (measurableSet_lt measurable_const (measurable_snd.sub_const _)).inter
    ((measurableSet_lt (measurable_snd.add_const _) measurable_const).inter
      (measurableSet_lt (hq _) ?_))
  simpa only [sub_eq_add_neg] using (hq (-(1 / ((n : ℝ) + 1)))).add_const (1 / ((m : ℝ) + 1))



theorem ae_ae_continuousAt_lawQuantile {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [SFinite m]
    {μ : Ω → ProbabilityMeasure ℝ} (hμ : Measurable μ) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ ω ∂m,
      ContinuousAt (lawQuantile (μ ω : Measure ℝ)) ((1 + u) / 2) ∧
        ContinuousAt (lawQuantile (μ ω : Measure ℝ)) ((1 - u) / 2) := by
  have hpair : Measurable fun x : Ω × ℝ => (μ x.1, x.2) :=
    (hμ.comp measurable_fst).prodMk measurable_snd
  have hD : MeasurableSet {x : Ω × ℝ |
      x.2 ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (μ x.1 : Measure ℝ)) x.2} :=
    hpair measurableSet_continuousAt_lawQuantile
  have h1 : ∀ᵐ ω ∂m, ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      p ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (μ ω : Measure ℝ)) p :=
    Eventually.of_forall fun ω => by
      filter_upwards [ae_continuousAt_lawQuantile (μ ω : Measure ℝ),
        ae_restrict_mem measurableSet_Ioo] with p hp hp01
      exact ⟨hp01, hp⟩
  have h2 : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ ω ∂m,
      p ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (μ ω : Measure ℝ)) p :=
    (Measure.ae_ae_comm hD).mp h1
  have hs : MeasurableSet {p : ℝ | ∀ᵐ ω ∂m,
      p ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt (lawQuantile (μ ω : Measure ℝ)) p} := by
    have hmeas := measurable_measure_prodMk_right (μ := m) hD.compl
    exact hmeas (measurableSet_singleton 0)
  filter_upwards [(ae_pairing_iff hs).mpr h2] with u hu
  filter_upwards [hu.1, hu.2] with ω h3 h4
  exact ⟨h3.2, h4.2⟩

section Ball

variable {K : ℝ≥0}

theorem lintegral_sq_le_of_mem_ball (ν : fourthMomentBall K) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) ≤ 1 + K := by
  have h1 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ∫⁻ x, (1 + ENNReal.ofReal (x ^ 4)) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2)]
  refine h1.trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl ν.2

theorem integrable_id_of_mem_ball (ν : fourthMomentBall K) :
    Integrable (fun x : ℝ => x) ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg x)]
    exact (lintegral_sq_le_of_mem_ball ν).trans_lt (by simp)
  exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq).integrable (by norm_num)

theorem continuous_mean_ball :
    Continuous fun ν : fourthMomentBall K => ∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  refine continuous_iff_seqContinuous.mpr fun νs ν h => ?_
  have hW := tendsto_wassersteinTwo h
  have h1 : Tendsto (fun n => ENNReal.ofReal
      |∫ x, x ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ) -
        ∫ x, x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun _ => zero_le)
      fun n => ofReal_abs_mean_sub_le (integrable_id_of_mem_ball _) (integrable_id_of_mem_ball _)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h2.congr fun n => ?_)
  rw [Function.comp_apply, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  rfl

end Ball

section Coverage

variable {K : ℝ≥0}

 
def coverEvent (K : ℝ≥0) (h u : ℝ) : Set (ℝ × ℝ × fourthMomentBall K) :=
  {z | |z.2.1 + lawMidpoint ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u - h| ≤
    lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u}



theorem mem_coverEvent_of_mem_closure {h u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {z : ℝ × ℝ × fourthMomentBall K} (hz : z ∈ closure (coverEvent K h u))
    (hc1 : ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2))
    (hc2 : ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 - u) / 2)) :
    z ∈ coverEvent K h u := by
  obtain ⟨zs, hzs, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  have hy : Tendsto (fun n => (zs n).2.1) atTop (𝓝 z.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto z).comp hlim
  have hν : Tendsto (fun n => ((zs n).2.2 : ProbabilityMeasure ℝ)) atTop
      (𝓝 (z.2.2 : ProbabilityMeasure ℝ)) :=
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).tendsto z).comp hlim
  have h1 := tendsto_lawQuantile_of_continuousAt hν
    (p := (1 + u) / 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩ hc1
  have h2 := tendsto_lawQuantile_of_continuousAt hν
    (p := (1 - u) / 2) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hc2
  have hm : Tendsto (fun n =>
      |(zs n).2.1 + lawMidpoint (((zs n).2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u - h|) atTop
      (𝓝 |z.2.1 + lawMidpoint ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u - h|) :=
    ((hy.add ((h1.add h2).div_const 2)).sub_const h).abs
  have hr : Tendsto (fun n =>
      lawHalfWidth (((zs n).2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u) atTop
      (𝓝 (lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u)) :=
    (h1.sub h2).div_const 2
  exact le_of_tendsto_of_tendsto' hm hr hzs

variable {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)] {P : ∀ k, Measure (𝒳 k)}
  [∀ k, IsProbabilityMeasure (P k)] {T Y : ∀ k, 𝒳 k → ℝ} {μ : ∀ k, 𝒳 k → fourthMomentBall K}
  {L : ℝ → ∀ k, 𝒳 k → ℝ} {ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)}

theorem map_fst_limit (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hCLT : Tendsto (fun k => ((P k).map (T k)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure)) :
    (ρ : Measure (ℝ × ℝ × fourthMomentBall K)).map Prod.fst = gaussianReal 0 1 := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ × fourthMomentBall K → ℝ))
  have h2 : (fun k => (((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure).map
      (Prod.fst : ℝ × ℝ × fourthMomentBall K → ℝ)) =
      fun k => ((P k).map (T k)).toProbabilityMeasure := by
    funext k
    refine Subtype.ext ?_
    exact Measure.map_map measurable_fst ((hT k).prodMk ((hY k).prodMk (hμ k)))
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 hCLT
  exact congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) h3



theorem shift_coverage_inequality (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k)) (hL : ∀ h k, Measurable (L h k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hCLT : Tendsto (fun k => ((P k).map (T k)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hmass : ∀ h, ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L h k x) ∂(P k) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L h k x + ε ≤ Real.exp (h * T k x - h ^ 2 / 2)}) atTop (𝓝 0))
    (hcov : ∀ h, ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h k x) ∂(P k)) atTop) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ h, ENNReal.ofReal u ≤
      shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) := by
  have hTlaw := map_fst_limit hT hY hμ hlim hCLT
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hμlim : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      (z.2.2 : ProbabilityMeasure ℝ) :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  filter_upwards [ae_ae_continuousAt_lawQuantile
    (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) hμlim, ae_restrict_mem measurableSet_Ioo]
    with u hu hu01 h
  have hw : Continuous fun z : ℝ × ℝ × fourthMomentBall K =>
      Real.exp (h * z.1 - h ^ 2 / 2) := by fun_prop
  have hw1 : ∫⁻ z, ENNReal.ofReal (Real.exp (h * z.1 - h ^ 2 / 2))
      ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)) = 1 := by
    have hp := isProbabilityMeasure_shiftLaw measurable_fst hTlaw h
    have := hp.measure_univ
    rwa [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hup := limsup_lintegral_tilt_le (F := closure (coverEvent K h u)) hX hlim hw
    (fun z => (Real.exp_pos _).le) hw1 (hL h) (hmass h) (hLAN h) isClosed_closure
  have hclos : closure (coverEvent K h u) =ᵐ[(ρ : Measure (ℝ × ℝ × fourthMomentBall K))]
      coverEvent K h u := by
    filter_upwards [hu] with z hz
    exact ⟨fun hc => mem_coverEvent_of_mem_closure hu01 hc hz.1 hz.2,
      fun hc => subset_closure hc⟩
  have hac : shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h ≪
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := withDensity_absolutelyContinuous _ _
  calc ENNReal.ofReal u
      ≤ liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
          Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
          ENNReal.ofReal (L h k x) ∂(P k)) atTop := hcov h u hu01
    _ ≤ limsup (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
          Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
          ENNReal.ofReal (L h k x) ∂(P k)) atTop := liminf_le_limsup
    _ ≤ limsup (fun k => ∫⁻ x in (fun x => (T k x, Y k x, μ k x)) ⁻¹'
          closure (coverEvent K h u), ENNReal.ofReal (L h k x) ∂(P k)) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
        exact lintegral_mono_set fun x hx => subset_closure (s := coverEvent K h u) hx
    _ ≤ ∫⁻ z in closure (coverEvent K h u), ENNReal.ofReal (Real.exp (h * z.1 - h ^ 2 / 2))
          ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := hup
    _ = shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h
          (closure (coverEvent K h u)) := by
        rw [shiftLaw, withDensity_apply _ isClosed_closure.measurableSet]
    _ = shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) :=
        measure_congr (hac.ae_le hclos)

 
theorem ae_halfWidthSq_le_one (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hwidth : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun k => P k {x |
      1 + (ε : ℝ≥0∞) ≤ halfWidthSq ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      halfWidthSq ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) ≤ 1 := by
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hcont : Continuous fun z : ℝ × ℝ × fourthMomentBall K =>
      halfWidthSq ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) :=
    continuous_halfWidthSq.comp (continuous_snd.comp continuous_snd)
  have hnull : ∀ n : ℕ, (ρ : Measure (ℝ × ℝ × fourthMomentBall K))
      {z | 1 + ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) <
        halfWidthSq ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)} = 0 := by
    intro n
    have hε : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    have hopen : IsOpen {z : ℝ × ℝ × fourthMomentBall K |
        1 + ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) <
          halfWidthSq ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)} :=
      isOpen_lt continuous_const hcont
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
    refine le_antisymm (h1.trans ?_) zero_le
    rw [← (hwidth _ hε).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply (hX k) hopen.measurableSet]
    refine measure_mono fun x hx => ?_
    have hx' : 1 + ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) <
        halfWidthSq ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) := hx
    exact hx'.le
  have hall := ae_all_iff.mpr fun n => (measure_eq_zero_iff_ae_notMem.mp (hnull n))
  filter_upwards [hall] with z hz
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  have hb0 : (0 : ℝ≥0∞) < b - 1 := tsub_pos_of_lt hb
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hb0.ne'
  have hle : halfWidthSq ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      1 + ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := not_lt.mp (hz n)
  refine hle.trans ?_
  have h2 : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≤ b - 1 := by
    refine le_trans ?_ hn.le
    rw [ENNReal.coe_div (by positivity), ENNReal.coe_one, one_div]
    exact ENNReal.inv_le_inv.mpr (by push_cast; exact le_self_add)
  calc 1 + ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≤ 1 + (b - 1) := add_le_add le_rfl h2
    _ = b := add_tsub_cancel_of_le hb.le

 
theorem ae_mean_eq_zero (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hmean : ∀ k, ∀ᵐ x ∂(P k), ∫ y, y ∂((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) = 0) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      ∫ y, y ∂((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hopen : IsOpen {z : ℝ × ℝ × fourthMomentBall K |
      ∫ y, y ∂((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) ≠ 0} :=
    isOpen_ne_fun (continuous_mean_ball.comp (continuous_snd.comp continuous_snd))
      continuous_const
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
  have h2 : ∀ k, ((((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure :
      ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)) : Measure (ℝ × ℝ × fourthMomentBall K))
      {z | ∫ y, y ∂((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) ≠ 0} = 0 := by
    intro k
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply (hX k) hopen.measurableSet]
    exact hmean k
  simp only [h2, liminf_const] at h1
  exact le_antisymm h1 zero_le

 
theorem limit_identification (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k)) (hL : ∀ h k, Measurable (L h k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hCLT : Tendsto (fun k => ((P k).map (T k)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hmass : ∀ h, ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L h k x) ∂(P k) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L h k x + ε ≤ Real.exp (h * T k x - h ^ 2 / 2)}) atTop (𝓝 0))
    (hmean : ∀ k, ∀ᵐ x ∂(P k), ∫ y, y ∂((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) = 0)
    (hcov : ∀ h, ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h k x) ∂(P k)) atTop)
    (hwidth : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun k => P k {x |
      1 + (ε : ℝ≥0∞) ≤ halfWidthSq ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      z.2.1 = z.1 ∧ ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1 := by
  have hTlaw := map_fst_limit hT hY hμ hlim hCLT
  have hac : ∀ h, shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h ≪
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := fun h => withDensity_absolutelyContinuous _ _
  have hR0 : shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst 0 =
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := by
    rw [shiftLaw]
    simp
  have hprob : ∀ h, IsProbabilityMeasure
      (shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h) := fun h =>
    isProbabilityMeasure_shiftLaw measurable_fst hTlaw h
  have hcov' := shift_coverage_inequality hT hY hμ hL hlim hCLT hmass hLAN hcov
  have hwid' := ae_halfWidthSq_le_one hT hY hμ hlim hwidth
  have hmean' := ae_mean_eq_zero hT hY hμ hlim hmean
  have hmain := random_law_uniqueness
    (R := shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst)
    (T := fun z => z.1) (Y := fun z => z.2.1) (μ := fun z => (z.2.2 : ProbabilityMeasure ℝ))
    measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
    (by rw [hR0]; exact hTlaw) (fun h => by rw [hR0]; rfl) ?_ ?_ (by rw [hR0]; exact hmean') 0
  · rwa [hR0] at hmain
  · intro h
    filter_upwards [hcov'] with u hu
    have h1 := hu h
    rw [← ofReal_measureReal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h1
  · intro h
    calc ∫⁻ z, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
          (lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u ^ 2))
          ∂(shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h)
        ≤ ∫⁻ _, 1 ∂(shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h) :=
          lintegral_mono_ae ((hac h).ae_le hwid')
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

end Coverage

end CovarianceLoss.GaussianInterval
