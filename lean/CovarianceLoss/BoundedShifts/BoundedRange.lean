import CovarianceLoss.BoundedShifts.SwitchLoss
import CovarianceLoss.ClippedTransfer
import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.SingleLevelExample

















namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule abs_le_one_of_sq_eq_one)
open CovarianceLoss.GaussianInterval.SingleLevel (halfSign measurable_halfSign halfSign_sq
  integral_halfSign)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

variable {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)

theorem cutoff_nonneg (hM : 0 ≤ M) : 0 ≤ M + 2 := by linarith

 
noncomputable def clippedPart : HarmonicRule I a :=
  Clipped.rule volume ha (cutoff_nonneg hM) measurable_halfSign

theorem clippedPart_opinion (n : ℕ) (x : Fin n → I) (hx : Function.Injective x) :
    (clippedPart ha hM).opinion n x = (polyaRule volume ha).opinion n x :=
  Clipped.rule_opinion volume ha (cutoff_nonneg hM) measurable_halfSign hx

theorem tendsto_wassersteinTwo_clippedPart :
    Tendsto (fun p : Σ n, Fin n → I => wassersteinTwo
      (centredErrorLaw ((clippedPart ha hM).terminalLaw halfSign) p.1 p.2)
        (Clipped.clippedNormal (M + 2)))
      (distinctHistories ((clippedPart ha hM).predictiveMean halfSign)) (𝓝 0) :=
  Clipped.tendsto_rule_wasserstein volume ha (cutoff_nonneg hM) measurable_halfSign halfSign_sq

 
noncomputable def boundedRangeRule : HarmonicRule I a :=
  switchRule (clippedPart ha hM) (polyaRule volume ha) (clippedPart_opinion ha hM)
    (measurableSet_centred volume ha measurable_halfSign 1)

 
theorem boundedRangeRule_opinion (n : ℕ) (x : Fin n → I) (hx : Function.Injective x) :
    (boundedRangeRule ha hM).opinion n x = (polyaRule volume ha).opinion n x :=
  switchRule_opinion_eq_polyaRule volume ha (clippedPart_opinion ha hM) _ n x hx

theorem variance_halfSign : Var[halfSign; (volume : Measure I)] = 1 :=
  HarmonicRule.variance_of_sq_eq_one measurable_halfSign halfSign_sq integral_halfSign

 
theorem tendsto_coverageProb_boundedRangeRule {h : ℝ} (hh : |h| ≤ M) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb volume halfSign ((boundedRangeRule ha hM).terminalLaw halfSign)
      n h α) atTop (𝓝 (ENNReal.ofReal (1 - α))) :=
  tendsto_coverageProb_switch volume ha (clippedPart_opinion ha hM) measurable_halfSign halfSign_sq
    integral_halfSign (cutoff_nonneg hM) (tendsto_wassersteinTwo_clippedPart ha hM)
    (by linarith) hα

 
theorem variance_boundedRangeRule_le (n : ℕ) (x : Fin n → I) :
    Var[halfSign; (boundedRangeRule ha hM).opinion n x] ≤ Var[halfSign; (volume : Measure I)] := by
  rw [variance_halfSign, HarmonicRule.variance_opinion_of_sq_eq_one _ measurable_halfSign
    halfSign_sq]
  exact sub_le_self _ (sq_nonneg _)

 
theorem variance_ceiling_boundedRangeRule :
    VanishesInProbability (volume : Measure I) fun n x => ENNReal.ofReal
      (Var[halfSign; (boundedRangeRule ha hM).opinion n x] -
        Var[halfSign; (volume : Measure I)]) := by
  intro ε hε
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (variance_boundedRangeRule_le ha hM _ _)),
    not_le.2 hε, ofPred_false, measure_empty]



theorem tendsto_measure_futureLoss_boundedRangeRule {t : ℝ}
    (ht : t ∈ Ioo 0 (∫ z, max (z ^ 2 - (M + 2) ^ 2) 0 ∂gaussianReal 0 1)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      {ω | t ≤ (boundedRangeRule ha hM).futureLoss halfSign n (samplePrefix n ω)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-1) 1))) :=
  tendsto_measure_futureLoss_switch volume ha (clippedPart_opinion ha hM) measurable_halfSign
    halfSign_sq integral_halfSign (cutoff_nonneg hM) 1 (tendsto_wassersteinTwo_clippedPart ha hM) ht

theorem not_converges_futureLoss_boundedRangeRule :
    ¬ConvergesInProbability (volume : Measure I) ((boundedRangeRule ha hM).futureLoss halfSign) 0 :=
  not_converges_futureLoss_switch volume ha (clippedPart_opinion ha hM) measurable_halfSign
    halfSign_sq integral_halfSign (cutoff_nonneg hM) one_pos
    (tendsto_wassersteinTwo_clippedPart ha hM)












theorem bounded_shifts_do_not_suffice (ha : 0 < a) (M : ℝ) :
    ∃ R : HarmonicRule I a,
      (∀ n x, Var[halfSign; R.opinion n x] ≤ Var[halfSign; (volume : Measure I)]) ∧
      (VanishesInProbability (volume : Measure I) fun n x => ENNReal.ofReal
        (reportedWidth (R.terminalLaw halfSign n x) Var[halfSign; (volume : Measure I)] n - 1)) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure I)),
        Tendsto (fun n : ℕ => √n * (R.predictiveMean halfSign n (samplePrefix n ω) -
          empMean halfSign n (samplePrefix n ω))) atTop (𝓝 0) ∧
        Tendsto (fun n => Var[halfSign; R.opinion n (samplePrefix n ω)]) atTop
          (𝓝 Var[halfSign; (volume : Measure I)])) ∧
      (∀ h : ℝ, |h| ≤ M → ∀ α ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n => coverageProb volume halfSign (R.terminalLaw halfSign) n h α) atTop
          (𝓝 (ENNReal.ofReal (1 - α)))) ∧
      ¬ConvergesInProbability (volume : Measure I) (R.futureLoss halfSign) 0 ∧
      ¬VanishesInProbability (volume : Measure I) fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw halfSign) halfSign n x)
          (gaussianReal 0 Var[halfSign; (volume : Measure I)].toNNReal) := by
  have hM : 0 ≤ |M| := abs_nonneg M
  have hb := abs_le_one_of_sq_eq_one halfSign_sq
  have hv : 0 < Var[halfSign; (volume : Measure I)] := variance_halfSign ▸ one_pos
  obtain ⟨hw, hT⟩ := (boundedRangeRule ha hM).local_coverage_converse_ceiling (D := Ioo 0 1) ha
    measurable_halfSign hb hv subset_rfl subset_closure
      (variance_ceiling_boundedRangeRule ha hM)
  have hnot := not_converges_futureLoss_boundedRangeRule ha hM
  refine ⟨boundedRangeRule ha hM, variance_boundedRangeRule_le ha hM, hw, ?_, fun h hh α hα =>
    tendsto_coverageProb_boundedRangeRule ha hM (hh.trans (le_abs_self M)) hα, hnot,
    fun h => ?_⟩
  rotate_left
  · have h1 := (hT.out 2 4).1 h
    exact hnot h1.2.1
  filter_upwards [DistinctLimits.ae_displacement (P := volume) volume ha _
      (boundedRangeRule_opinion ha hM) measurable_halfSign halfSign_sq,
    DistinctLimits.ae_mean_variance (P := volume) volume ha _
      (boundedRangeRule_opinion ha hM) measurable_halfSign halfSign_sq integral_halfSign]
    with ω h1 h2
  rw [variance_halfSign]
  exact ⟨h1, h2.2⟩



theorem exists_shift_undercoverage :
    ∃ h : ℝ, M < |h| ∧ ∃ α ∈ Ioo (0 : ℝ) 1, liminf (fun n =>
      coverageProb volume halfSign ((boundedRangeRule ha hM).terminalLaw halfSign) n h α) atTop <
        ENNReal.ofReal (1 - α) := by
  by_contra hcon
  push Not at hcon
  have hb := abs_le_one_of_sq_eq_one halfSign_sq
  have hv : 0 < Var[halfSign; (volume : Measure I)] := variance_halfSign ▸ one_pos
  have hT := ((boundedRangeRule ha hM).local_coverage_converse_ceiling (D := Ioo 0 1) ha
    measurable_halfSign hb hv subset_rfl subset_closure
      (variance_ceiling_boundedRangeRule ha hM)).2
  have h1 := (hT.out 1 4).1 fun h α hα => by
    rcases le_or_gt |h| M with hh | hh
    · exact (tendsto_coverageProb_boundedRangeRule ha hM hh hα).liminf_eq.ge
    · exact hcon h hh α hα
  exact not_converges_futureLoss_boundedRangeRule ha hM h1.2.1

end CovarianceLoss.BoundedShifts
