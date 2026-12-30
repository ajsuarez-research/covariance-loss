import CovarianceLoss.GaussianInterval.BrownianAtoms
import CovarianceLoss.GaussianInterval.ExitConvergence
import CovarianceLoss.GaussianInterval.ExitCoupling












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter unitInterval
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ} {z : ℝ}

theorem pathStepLoss_polyaRule (g : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (p : ℕ → E) :
    pathStepLoss ((polyaRule Q₀ ha).future n) ((polyaRule Q₀ ha).futureSmoothing n) g x k p =
      0 := by
  have h1 (y : E) : (polyaRule Q₀ ha).futureSmoothing n k (withStart x k p, y) =
      Measure.dirac y := by
    rw [futureSmoothing, Kernel.comap_apply]
    exact polyaRule_smoothing Q₀ ha _ _ y
  simp only [pathStepLoss, h1, variance_dirac, integral_zero]

 
theorem futureLoss_polyaRule (g : E → ℝ) (n : ℕ) (x : Fin n → E) :
    (polyaRule Q₀ ha).futureLoss g n x = 0 := by
  simp only [futureLoss, pathLoss, pathStepLoss_polyaRule, integral_zero, zero_div, tsum_zero,
    mul_zero]

variable [Nonempty E]



noncomputable def embeddedUrn (g : E → ℝ) (n : ℕ) (x : Fin n → E) : (ℕ → E) → SkorokhodSpace :=
  urnPath (a + n) n (pathMean ((polyaRule Q₀ ha).future n) g x)
    ((polyaRule Q₀ ha).predictiveMean g n x) (pathTerminal ((polyaRule Q₀ ha).future n) g x)



theorem tendstoInDistribution_embeddedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {y : ℕ → Σ n, Fin n → E} (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution (fun j => embeddedUrn Q₀ ha g (y j).1 (y j).2) atTop
      (hW.unitPath √1) (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hs (n : ℕ) : (0 : ℝ) < a + n := by positivity
  have hpath (j : ℕ) := ((polyaRule Q₀ ha).harmonicSteps (y j).1).harmonicPath (hs _).le hg hB
    (y j).2
  have hNR : Tendsto (fun j => ((y j).1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hw (j : ℕ) : ∫ t, g t ^ 2 ∂((polyaRule Q₀ ha).future (y j).1 0 (start (y j).2)) = 1 := by
    simp only [hg1, integral_const, probReal_univ, one_smul]
  have hm (j : ℕ) : ∫ t, g t ∂((polyaRule Q₀ ha).future (y j).1 0 (start (y j).2)) =
      (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2 := by
    rw [future_zero, predictiveMean]
  simp only [hw, hm] at hpath
  refine tendstoInDistribution_urnPath hpath
    (fun j => (measurable_pathTerminal_right _ hg _).aemeasurable)
    (fun j => ((polyaRule Q₀ ha).harmonicSteps (y j).1).ae_tendsto_pathTerminal (hs _).le hg hB _)
    (fun j => hs _) (tendsto_atTop_add_const_left _ _ hNR) (fun j => by linarith) ?_ zero_le_one ?_
    ?_ hW
  · have h1 : Tendsto (fun j => 1 - a / (a + ((y j).1 : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hNR))
    rw [sub_zero] at h1
    refine h1.congr fun j => ?_
    rw [one_sub_div (hs _).ne', add_sub_cancel_left]
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.pow 2)
  · refine tendsto_const_nhds.congr fun j => ?_
    exact (futureLoss_polyaRule Q₀ ha g (y j).1 (y j).2).symm

 
theorem ae_crossValue_embeddedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) :
    ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x),
      crossValue z (embeddedUrn Q₀ ha g n x p) = (polyaRule Q₀ ha).exitDisplacement g z x p :=
  (((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg
    (abs_le_one_of_sq_eq_one hg1) x).mono fun _ hp =>
      crossValue_embedPath (by positivity) (tendsto_scaled hp _ _)

 
theorem tendstoInDistribution_exitDisplacement (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hz : 0 < z) {y : ℕ → Σ n, Fin n → E} (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution
      (fun j => (polyaRule Q₀ ha).exitDisplacement g z (y j).2) atTop
      (fun ω => stopValue z fun t => W t ω)
      (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have h1 := tendstoInDistribution_embeddedUrn Q₀ ha hg hg1 hN hc hW
  have hpath (ω : Ω) (t : I) : hW.unitPath √1 ω t = W (toNNReal t) ω := by
    rw [hW.unitPath_apply, Real.sqrt_one, one_mul]
  have hval (ω : Ω) : crossValue z (hW.unitPath √1 ω) = stopValue z fun t => W t ω :=
    crossValue_eq_stopValue hz (hW.continuous ω) (hW.zero ω) (hpath ω)
  have hae (j : ℕ) := ae_crossValue_embeddedUrn (z := z) Q₀ ha hg hg1 (y j).1 (y j).2
  have h2 := tendstoInDistribution_comp_of_ae_continuousAt h1 (f := crossValue z)
    (fun j => ((polyaRule Q₀ ha).aemeasurable_exitDisplacement ha.le hg
      (abs_le_one_of_sq_eq_one hg1)).congr ((hae j).mono fun _ hp => hp.symm))
    (by
      simp only [hval]
      exact (hW.measurable_stopValue hz).aemeasurable)
    ((hW.ae_crosses hz).mono fun ω hω =>
      hω.continuousAt_crossValue hz (hW.continuous ω) (hW.zero ω) (hpath ω))
  exact h2.congr hae (ae_of_all _ hval)



theorem real_repeat_urnExitRule [NullSingletonClass Q₀] (hg : Measurable g) {n : ℕ}
    {x : Fin n → E} (hx : Function.Injective x) :
    (continuation ((urnExitRule Q₀ ha hg z).future n) x).real {p | p 0 ∈ range x} =
      n / (a + n) := by
  rw [real_continuation_zero _ n x (finite_range x).measurableSet,
    exitRule_opinion_of_injective _ _ _ hx,
    ← real_continuation_zero _ n x (finite_range x).measurableSet, real_repeat_polyaRule]




theorem abs_real_urnExitRule_sub_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 < z)
    {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) {G : Set ℝ} (hG : MeasurableSet G) :
    |(centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x).real G -
      ((continuation ((polyaRule Q₀ ha).future n) x).map
        ((polyaRule Q₀ ha).exitDisplacement g z x)).real G| ≤ a / (a + n) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hmean : ∫ w, w ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x) =
      (polyaRule Q₀ ha).predictiveMean g n x := by
    rw [(urnExitRule Q₀ ha hg z).integral_terminalLaw ha hg hB n x, predictiveMean,
      exitRule_opinion_of_injective _ _ _ hx]
  have hm : Measurable fun t : ℝ => √n * (t - (polyaRule Q₀ ha).predictiveMean g n x) := by
    fun_prop
  have hT := measurable_pathTerminal_right ((urnExitRule Q₀ ha hg z).future n) hg x
  have h1 : (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x).real G =
      (continuation ((urnExitRule Q₀ ha hg z).future n) x).real {p | √n *
        (pathTerminal ((urnExitRule Q₀ ha hg z).future n) g x p -
          (polyaRule Q₀ ha).predictiveMean g n x) ∈ G} := by
    rw [centredErrorLaw, hmean, (urnExitRule Q₀ ha hg z).terminalLaw_apply hg,
      Measure.map_map hm hT, map_measureReal_apply (hm.comp hT) hG]
    rfl
  have h2 : ((continuation ((polyaRule Q₀ ha).future n) x).map
      ((polyaRule Q₀ ha).exitDisplacement g z x)).real G =
        (continuation ((polyaRule Q₀ ha).future n) x).real
          {p | (polyaRule Q₀ ha).exitDisplacement g z x p ∈ G} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable
      ((polyaRule Q₀ ha).aemeasurable_exitDisplacement ha.le hg hB) hG]
    rfl
  rw [h1, h2]
  exact ((polyaRule Q₀ ha).abs_real_exitRule_sub_le ha.le hg hz hx hB hG).trans
    (real_compl_range_polyaRule_le Q₀ ha x)




theorem abs_integral_centredErrorLaw_sub_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hz : 0 < z) {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) (φ : ℝ →ᵇ ℝ) :
    |∫ t, φ t ∂(centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x) -
      ∫ p, φ ((polyaRule Q₀ ha).exitDisplacement g z x p)
        ∂(continuation ((polyaRule Q₀ ha).future n) x)| ≤ 2 * ‖φ‖ * (a / (a + n)) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hmean : ∫ w, w ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x) =
      (polyaRule Q₀ ha).predictiveMean g n x := by
    rw [(urnExitRule Q₀ ha hg z).integral_terminalLaw ha hg hB n x, predictiveMean,
      exitRule_opinion_of_injective _ _ _ hx]
  have h1 : ∫ t, φ t ∂(centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x) =
      ∫ p, φ (√n * (pathTerminal ((urnExitRule Q₀ ha hg z).future n) g x p -
        (polyaRule Q₀ ha).predictiveMean g n x))
          ∂(continuation ((urnExitRule Q₀ ha hg z).future n) x) := by
    have hm : Measurable fun t : ℝ => √n * (t - (polyaRule Q₀ ha).predictiveMean g n x) := by
      fun_prop
    have hφ : Measurable fun t : ℝ => φ (√n * (t - (polyaRule Q₀ ha).predictiveMean g n x)) :=
      φ.continuous.measurable.comp hm
    rw [centredErrorLaw, hmean, integral_map hm.aemeasurable (by fun_prop),
      (urnExitRule Q₀ ha hg z).terminalLaw_apply hg]
    exact integral_map (measurable_pathTerminal_right _ hg x).aemeasurable hφ.aestronglyMeasurable
  rw [h1]
  refine ((polyaRule Q₀ ha).abs_integral_exitRule_sub_le ha.le hg hz hx hB φ).trans ?_
  exact mul_le_mul_of_nonneg_left (real_compl_range_polyaRule_le Q₀ ha x) (by positivity)




theorem tendsto_centredErrorLaw_of_embeddedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hz : 0 < z) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsNormalizedBrownian W P) [IsProbabilityMeasure (stopLaw z W P)]
    [hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n)] :
    Tendsto (fun p : Σ n, Fin n → E =>
        (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) p.1 p.2).toProbabilityMeasure)
      (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g))
      (𝓝 (stopLaw z W P).toProbabilityMeasure) := by
  have := hW.isProbabilityMeasure
  refine tendsto_of_seq_tendsto fun y hy => ?_
  have hN := (tendsto_length ((urnExitRule Q₀ ha hg z).predictiveMean g)).comp hy
  have hinj := hy.eventually (eventually_injective ((urnExitRule Q₀ ha hg z).predictiveMean g))
  have hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop
      (𝓝 0) := by
    refine ((tendsto_statistic ((urnExitRule Q₀ ha hg z).predictiveMean g)).comp hy).congr' ?_
    filter_upwards [hinj] with j hj
    rw [Function.comp_apply, predictiveMean, predictiveMean,
      exitRule_opinion_of_injective _ _ _ hj]
  have hU := tendstoInDistribution_exitDisplacement Q₀ ha hg hg1 hz hN hc hW
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hU.forall_aemeasurable
    hU.aemeasurable_limit).1 hU φ
  have h2 : Tendsto (fun j => 2 * ‖φ‖ * (a / (a + ((y j).1 : ℝ)))) atTop (𝓝 0) := by
    have h3 := ((tendsto_const_nhds (x := a)).div_atTop (tendsto_atTop_add_const_left atTop a
      (tendsto_natCast_atTop_atTop.comp hN))).const_mul (2 * ‖φ‖)
    rwa [mul_zero] at h3
  have h3 : Tendsto (fun j => ∫ t, φ t ∂(centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g)
      (y j).1 (y j).2) - ∫ p, φ ((polyaRule Q₀ ha).exitDisplacement g z (y j).2 p)
        ∂(continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hinj] with j hj
    exact abs_integral_centredErrorLaw_sub_le Q₀ ha hg hg1 hz hj φ
  have h4 := h3.add h1
  simp only [sub_add_cancel, zero_add] at h4
  have h5 : ∫ t, φ t ∂(stopLaw z W P) = ∫ ω, φ (stopValue z fun t => W t ω) ∂P :=
    integral_map (hW.measurable_stopValue hz).aemeasurable (by fun_prop)
  change Tendsto (fun j => ∫ t, φ t ∂(centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g)
    (y j).1 (y j).2)) atTop (𝓝 (∫ t, φ t ∂(stopLaw z W P)))
  rw [h5]
  exact h4

 
theorem tendsto_wassersteinTwo_of_embeddedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hz : 0 < z) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsNormalizedBrownian W P) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo
        (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) p.1 p.2) (stopLaw z W P))
      (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g)) (𝓝 0) := by
  have hν := hW.isExitLaw hz
  have := hν.isProbabilityMeasure
  have hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n) :=
    (urnExitRule Q₀ ha hg z).isMarkovKernel_terminalLaw hg
  exact tendsto_wassersteinTwo_centredErrorLaw (fourth_moment_le_of_terminalBounds
    ((urnExitRule Q₀ ha hg z).terminalBounds ha hg (abs_le_one_of_sq_eq_one hg1)))
    hν.lintegral_pow_four_le (tendsto_centredErrorLaw_of_embeddedUrn Q₀ ha hg hg1 hz hW)

end HarmonicRule

end CovarianceLoss.GaussianInterval
