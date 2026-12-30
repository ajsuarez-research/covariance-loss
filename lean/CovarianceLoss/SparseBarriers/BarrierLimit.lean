import CovarianceLoss.GaussianInterval.ExitFunctional
import CovarianceLoss.SparseBarriers.BarrierCoupling
import CovarianceLoss.SparseBarriers.BarrierFunctional
import CovarianceLoss.SparseBarriers.VaryingMap
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic












namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open CovarianceLoss.GaussianInterval.HarmonicRule (embeddedUrn abs_le_one_of_sq_eq_one polyaRule)
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u



theorem half_tvDist_le_of_forall {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) : tvDist μ ν / 2 ≤ ε := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition μ ν
  have h1 : tvDist μ ν = 2 * (ν.real A - μ.real A) := by
    rw [hA.tvDist_eq, probReal_compl_eq_one_sub hA.measurableSet,
      probReal_compl_eq_one_sub hA.measurableSet]
    ring
  linarith [(abs_le.1 (h A hA.measurableSet)).1]

section Moments

variable {E : Type u} [MeasurableSpace E] {κ : ∀ n, Kernel (Fin n → E) ℝ}
  [∀ n, IsMarkovKernel (κ n)] {C : ℝ≥0} {ν : Measure ℝ} {l : Filter (Σ n, Fin n → E)}



theorem tendsto_wassersteinTwo_of_weak [l.IsCountablyGenerated] [IsProbabilityMeasure ν]
    (hC : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ w, w ∂(κ n x))) ^ 4) ∂(κ n x) ≤ C)
    (h : Tendsto (fun p : Σ n, Fin n → E => (centredErrorLaw κ p.1 p.2).toProbabilityMeasure) l
      (𝓝 ν.toProbabilityMeasure)) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo (centredErrorLaw κ p.1 p.2) ν) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  · have h1 : ν.toProbabilityMeasure ∈ fourthMomentBall C :=
      (isClosed_fourthMomentBall C).mem_of_tendsto h (Eventually.of_forall fun p =>
        (lintegral_map (by fun_prop) (by fun_prop)).le.trans (hC p.1 p.2))
    exact tendsto_wassersteinTwo_centredErrorLaw hC h1 h

end Moments

section Urn

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ} {K : Set ℝ}



theorem ae_pathBarrierValue_embeddedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (c : ℝ)
    (n : ℕ) (x : Fin n → E) :
    ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x),
      pathBarrierValue K c (a + n) (embeddedUrn Q₀ ha g n x p) =
        barrierDisplacement (polyaRule Q₀ ha) g c K x p :=
  (((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg
    (abs_le_one_of_sq_eq_one hg1) x).mono fun _ hp =>
      pathBarrierValue_embedPath (by positivity) (tendsto_scaled hp _ _) c

 
theorem tendstoInDistribution_barrierDisplacement (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hK : IsClosed K) {c : ℝ≥0} (hc1 : c ≤ 1) {y : ℕ → Σ n, Fin n → E}
    (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution
      (fun j => barrierDisplacement (polyaRule Q₀ ha) g c K (y j).2) atTop
      (fun ω => hitValue c K fun t => W t ω)
      (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have h1 := HarmonicRule.tendstoInDistribution_embeddedUrn Q₀ ha hg hg1 hN hc hW
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ j, s j = a + (y j).1 := ⟨_, fun _ => rfl⟩
  have hae (j : ℕ) : ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2),
      pathBarrierValue K c (s j) (embeddedUrn Q₀ ha g (y j).1 (y j).2 p) =
        barrierDisplacement (polyaRule Q₀ ha) g c K (y j).2 p := by
    rw [hs j]
    exact ae_pathBarrierValue_embeddedUrn Q₀ ha hg hg1 c (y j).1 (y j).2
  have hs' : Tendsto s atTop atTop := by
    rw [show s = fun j => a + ((y j).1 : ℝ) from funext hs]
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hN)
  have hm (j : ℕ) : AEMeasurable (fun p => pathBarrierValue K c (s j)
      (embeddedUrn Q₀ ha g (y j).1 (y j).2 p))
        (continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) :=
    (measurable_barrierDisplacement (polyaRule Q₀ ha) hg hK).aemeasurable.congr
      ((hae j).mono fun _ hp => hp.symm)
  have h2 := tendstoInDistribution_of_ae_tendsto h1 (f := fun j => pathBarrierValue K c (s j)) hm
    (measurable_hitValue hW hK hc1).aemeasurable (ae_tendsto_pathBarrierValue hK hc1 hs' hW)
  exact h2.congr hae (ae_of_all _ fun _ => rfl)



noncomputable abbrev urnBarrierRule (hg : Measurable g) (c : ℝ) (hK : IsClosed K) :
    HarmonicRule E a :=
  barrierRule (polyaRule Q₀ ha) ha.le hg c hK



theorem real_repeat_urnBarrierRule [NullSingletonClass Q₀] (hg : Measurable g) (c : ℝ)
    (hK : IsClosed K) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (continuation ((urnBarrierRule Q₀ ha hg c hK).future n) x).real {p | p 0 ∈ range x} =
      n / (a + n) := by
  have hr := HarmonicRule.measurableSet_range_history x
  rw [← HarmonicRule.real_repeat_polyaRule Q₀ ha x, HarmonicRule.real_continuation_zero _ n x hr,
    HarmonicRule.real_continuation_zero _ n x hr, barrierRule_opinion_of_injective _ _ _ _ _ hx]



theorem centredErrorLaw_urnBarrierRule (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (c : ℝ)
    (hK : IsClosed K) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x =
      (continuation ((urnBarrierRule Q₀ ha hg c hK).future n) x).map fun p =>
        √n * (pathTerminal ((urnBarrierRule Q₀ ha hg c hK).future n) g x p -
          (polyaRule Q₀ ha).predictiveMean g n x) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hmean : ∫ w, w ∂((urnBarrierRule Q₀ ha hg c hK).terminalLaw g n x) =
      (polyaRule Q₀ ha).predictiveMean g n x := by
    rw [(urnBarrierRule Q₀ ha hg c hK).integral_terminalLaw ha hg hB n x,
      HarmonicRule.predictiveMean, barrierRule_opinion_of_injective _ _ _ _ _ hx]
  rw [centredErrorLaw, hmean, (urnBarrierRule Q₀ ha hg c hK).terminalLaw_apply hg]
  exact Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hg x)




theorem abs_real_centredErrorLaw_sub_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {c : ℝ} (hc : 0 < c) (hK : IsClosed K) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |(centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x).real A -
      ((continuation ((polyaRule Q₀ ha).future n) x).map
        (barrierDisplacement (polyaRule Q₀ ha) g c K x)).real A| ≤ a / (a + n) := by
  have h1 : Measurable fun p => √n * (pathTerminal ((urnBarrierRule Q₀ ha hg c hK).future n) g x p -
      (polyaRule Q₀ ha).predictiveMean g n x) :=
    ((measurable_pathTerminal_right _ hg x).sub_const _).const_mul _
  rw [centredErrorLaw_urnBarrierRule Q₀ ha hg hg1 c hK hx, map_measureReal_apply h1 hA,
    map_measureReal_apply (measurable_barrierDisplacement (polyaRule Q₀ ha) hg hK) hA]
  exact (abs_real_barrierRule_sub_le (polyaRule Q₀ ha) ha.le hg hc hK hx
    (abs_le_one_of_sq_eq_one hg1) hA).trans (HarmonicRule.real_compl_range_polyaRule_le Q₀ ha x)




theorem half_tvDist_centredErrorLaw_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {c : ℝ} (hc : 0 < c) (hK : IsClosed K) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    tvDist (centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x)
      ((continuation ((polyaRule Q₀ ha).future n) x).map
        (barrierDisplacement (polyaRule Q₀ ha) g c K x)) / 2 ≤ a / (a + n) := by
  have := (urnBarrierRule Q₀ ha hg c hK).isMarkovKernel_terminalLaw hg
  have : IsProbabilityMeasure ((continuation ((polyaRule Q₀ ha).future n) x).map
      (barrierDisplacement (polyaRule Q₀ ha) g c K x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_barrierDisplacement (polyaRule Q₀ ha) hg hK).aemeasurable).2 inferInstance
  exact half_tvDist_le_of_forall fun A hA =>
    abs_real_centredErrorLaw_sub_le Q₀ ha hg hg1 hc hK hx hA




theorem abs_integral_centredErrorLaw_sub_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {c : ℝ} (hc : 0 < c) (hK : IsClosed K) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    (φ : ℝ →ᵇ ℝ) :
    |∫ t, φ t ∂(centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) n x) -
      ∫ p, φ (barrierDisplacement (polyaRule Q₀ ha) g c K x p)
        ∂(continuation ((polyaRule Q₀ ha).future n) x)| ≤ 2 * ‖φ‖ * (a / (a + n)) := by
  have h1 : Measurable fun p => √n * (pathTerminal ((urnBarrierRule Q₀ ha hg c hK).future n) g x p -
      (polyaRule Q₀ ha).predictiveMean g n x) :=
    ((measurable_pathTerminal_right _ hg x).sub_const _).const_mul _
  rw [centredErrorLaw_urnBarrierRule Q₀ ha hg hg1 c hK hx,
    integral_map h1.aemeasurable φ.continuous.aestronglyMeasurable]
  refine (abs_integral_barrierRule_sub_le (polyaRule Q₀ ha) ha.le hg hc hK hx
    (abs_le_one_of_sq_eq_one hg1) φ).trans ?_
  exact mul_le_mul_of_nonneg_left (HarmonicRule.real_compl_range_polyaRule_le Q₀ ha x)
    (by positivity)

 
noncomputable def hitLaw {Ω : Type*} [MeasurableSpace Ω] (c : ℝ≥0) (K : Set ℝ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Measure ℝ :=
  P.map fun ω => hitValue c K fun t => W t ω

theorem isProbabilityMeasure_hitLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) (hK : IsClosed K) {c : ℝ≥0} (hc : c ≤ 1) :
    IsProbabilityMeasure (hitLaw c K W P) := by
  have := hW.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_hitValue hW hK hc).aemeasurable).2 inferInstance



theorem tendsto_centredErrorLaw_barrierRule (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hK : IsClosed K) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P)
    [IsProbabilityMeasure (hitLaw c K W P)]
    [hmk : ∀ n, IsMarkovKernel ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g n)] :
    Tendsto (fun p : Σ n, Fin n → E =>
        (centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) p.1
          p.2).toProbabilityMeasure)
      (distinctHistories ((urnBarrierRule Q₀ ha hg c hK).predictiveMean g))
      (𝓝 (hitLaw c K W P).toProbabilityMeasure) := by
  have := hW.isProbabilityMeasure
  refine tendsto_of_seq_tendsto fun y hy => ?_
  have hN := (tendsto_length ((urnBarrierRule Q₀ ha hg c hK).predictiveMean g)).comp hy
  have hinj := hy.eventually (eventually_injective
    ((urnBarrierRule Q₀ ha hg c hK).predictiveMean g))
  have hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop
      (𝓝 0) := by
    refine ((tendsto_statistic ((urnBarrierRule Q₀ ha hg c hK).predictiveMean g)).comp
      hy).congr' ?_
    filter_upwards [hinj] with j hj
    rw [Function.comp_apply, HarmonicRule.predictiveMean, HarmonicRule.predictiveMean,
      barrierRule_opinion_of_injective _ _ _ _ _ hj]
  have hU := tendstoInDistribution_barrierDisplacement Q₀ ha hg hg1 hK hc1 hN hc hW
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hU.forall_aemeasurable
    hU.aemeasurable_limit).1 hU φ
  have h2 : Tendsto (fun j => 2 * ‖φ‖ * (a / (a + ((y j).1 : ℝ)))) atTop (𝓝 0) := by
    have h3 := ((tendsto_const_nhds (x := a)).div_atTop (tendsto_atTop_add_const_left atTop a
      (tendsto_natCast_atTop_atTop.comp hN))).const_mul (2 * ‖φ‖)
    rwa [mul_zero] at h3
  have h3 : Tendsto (fun j => ∫ t, φ t ∂(centredErrorLaw
      ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) (y j).1 (y j).2) -
        ∫ p, φ (barrierDisplacement (polyaRule Q₀ ha) g c K (y j).2 p)
          ∂(continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hinj] with j hj
    exact abs_integral_centredErrorLaw_sub_le Q₀ ha hg hg1 (by exact_mod_cast hc0) hK hj φ
  have h4 := h3.add h1
  simp only [sub_add_cancel, zero_add] at h4
  have h5 : ∫ t, φ t ∂(hitLaw c K W P) = ∫ ω, φ (hitValue c K fun t => W t ω) ∂P :=
    integral_map (measurable_hitValue hW hK hc1).aemeasurable (by fun_prop)
  change Tendsto (fun j => ∫ t, φ t ∂(centredErrorLaw
    ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) (y j).1 (y j).2)) atTop
      (𝓝 (∫ t, φ t ∂(hitLaw c K W P)))
  rw [h5]
  exact h4

 
theorem tendsto_wassersteinTwo_barrierRule (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hK : IsClosed K) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c ≤ 1) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo
        (centredErrorLaw ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g) p.1 p.2)
          (hitLaw c K W P))
      (distinctHistories ((urnBarrierRule Q₀ ha hg c hK).predictiveMean g)) (𝓝 0) := by
  have := isProbabilityMeasure_hitLaw hW hK hc1
  have hmk : ∀ n, IsMarkovKernel ((urnBarrierRule Q₀ ha hg c hK).terminalLaw g n) :=
    (urnBarrierRule Q₀ ha hg c hK).isMarkovKernel_terminalLaw hg
  have h1 := tendsto_centredErrorLaw_barrierRule Q₀ ha hg hg1 hK hc0 hc1 hW
  exact tendsto_wassersteinTwo_of_weak (fourth_moment_le_of_terminalBounds
    ((urnBarrierRule Q₀ ha hg c hK).terminalBounds ha hg (abs_le_one_of_sq_eq_one hg1))) h1

end Urn

end CovarianceLoss.SparseBarriers
