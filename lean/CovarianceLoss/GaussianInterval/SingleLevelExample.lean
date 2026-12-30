import CovarianceLoss.GaussianInterval.SingleLevel
import CovarianceLoss.GaussianInterval.StandardBrownian
import Mathlib.MeasureTheory.Constructions.UnitInterval










namespace CovarianceLoss.GaussianInterval.SingleLevel

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

 
noncomputable def halfSign (x : unitInterval) : ℝ :=
  2 * (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) (x : ℝ) - 1

theorem measurable_halfSign : Measurable halfSign :=
  (((measurable_const.indicator measurableSet_Ioi).comp measurable_subtypeVal).const_mul
    2).sub_const 1

theorem halfSign_sq (x : unitInterval) : halfSign x ^ 2 = 1 := by
  rw [halfSign]
  by_cases h : (x : ℝ) ∈ Ioi (1 / 2 : ℝ)
  · rw [indicator_of_mem h]
    norm_num
  · rw [indicator_of_notMem h]
    norm_num

 
theorem integral_halfSign : ∫ x, halfSign x = 0 := by
  have h1 : (fun x : unitInterval => (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) (x : ℝ)) =
      (Ioi (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).indicator fun _ => 1 := by
    funext x
    simp only [indicator, mem_Ioi, ← Subtype.coe_lt_coe]
  have h2 : Integrable (fun x : unitInterval =>
      (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) (x : ℝ)) := by
    rw [h1]
    exact (integrable_const _).indicator measurableSet_Ioi
  have h3 : ∫ x : unitInterval, (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) (x : ℝ) = 1 / 2 := by
    rw [h1, integral_indicator_const _ measurableSet_Ioi, measureReal_def, unitInterval.volume_Ioi]
    norm_num
  simp only [halfSign]
  rw [integral_sub (h2.const_mul 2) (integrable_const _), integral_const_mul, h3, integral_const,
    probReal_univ]
  norm_num

 
noncomputable def barrier (α₀ : ℝ) : ℝ := normalQuantile (1 - α₀ / 2)

variable {α₀ a : ℝ}



noncomputable def rule (α₀ : ℝ) (ha : 0 < a) : HarmonicRule unitInterval a :=
  HarmonicRule.urnExitRule volume ha measurable_halfSign (barrier α₀)




def Switched (Q : HarmonicRule unitInterval a) (z : ℝ) (n : ℕ) (x : Fin n → unitInterval) : Prop :=
  ∃ i, ∃ hi : i ≤ n, ∃ k, ∃ hk : k < i, FirstRepeat hk (restrictHistory hi x) ∧
    z ≤ √k * |∫ y, halfSign y ∂(Q.opinion i (restrictHistory hi x)) -
      ∫ y, halfSign y ∂(Q.opinion k (restrictHistory hk.le (restrictHistory hi x)))|

theorem switched_iff (ha : 0 < a) {n : ℕ} {x : Fin n → unitInterval} :
    Switched (rule α₀ ha) (barrier α₀) n x ↔
      x ∈ stoppedBy (exitEvent ((HarmonicRule.polyaRule volume ha).predictiveMean halfSign)
        (barrier α₀)) n :=
  ((HarmonicRule.polyaRule volume ha).exitRule_stopped_iff ha.le measurable_halfSign).symm

 
theorem opinion_zero (ha : 0 < a) (x : Fin 0 → unitInterval) :
    (rule α₀ ha).opinion 0 x = volume := by
  have hx : Function.Injective x := fun i => i.elim0
  rw [rule, HarmonicRule.urnExitRule_opinion_of_injective volume ha measurable_halfSign hx,
    HarmonicRule.polyaRule_opinion]
  simp [div_self ha.ne']

 
theorem smoothing_of_not_switched (ha : 0 < a) {n : ℕ} {x : Fin n → unitInterval}
    (hx : ¬Switched (rule α₀ ha) (barrier α₀) n x) (y : unitInterval) :
    (rule α₀ ha).smoothing n (x, y) = Measure.dirac y := by
  rw [switched_iff] at hx
  rw [rule, HarmonicRule.urnExitRule, HarmonicRule.exitRule_smoothing_of_notMem _ _ _ hx,
    HarmonicRule.polyaRule_smoothing]

 
theorem smoothing_of_switched (ha : 0 < a) {n : ℕ} {x : Fin n → unitInterval}
    (hx : Switched (rule α₀ ha) (barrier α₀) n x) (y : unitInterval) :
    (rule α₀ ha).smoothing n (x, y) = (rule α₀ ha).opinion n x := by
  rw [switched_iff] at hx
  rw [rule, HarmonicRule.urnExitRule, HarmonicRule.exitRule_smoothing_of_mem _ _ _ hx]

 
theorem le_real_tail (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) :
    α₀ ≤ (gaussianReal 0 1).real {x | barrier α₀ ≤ |x|} := by
  obtain ⟨h1, -⟩ := gaussianReal_Icc_normalQuantile hα₀
  have h2 : (gaussianReal 0 1).real (Icc (-barrier α₀) (barrier α₀))ᶜ = α₀ := by
    rw [probReal_compl_eq_one_sub measurableSet_Icc, measureReal_def, barrier, h1,
      ENNReal.toReal_ofReal (by linarith [hα₀.2])]
    ring
  refine h2.ge.trans (measureReal_mono fun x hx => ?_)
  rw [mem_compl_iff, mem_Icc, ← abs_le, not_le] at hx
  exact hx.le

variable {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω} {B : ℝ≥0 → Ω → ℝ}









theorem single_level_counterexample (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hB : IsBrownianReal B W) :
    (∀ x, (rule α₀ ha).opinion 0 x = volume) ∧
    (∀ (n : ℕ) (x : Fin n → unitInterval),
      ((rule α₀ ha).smoothing n).sectR x ∘ₘ (rule α₀ ha).opinion n x = (rule α₀ ha).opinion n x) ∧
    (∀ (n : ℕ) (x : Fin n → unitInterval) (y : unitInterval),
      (¬Switched (rule α₀ ha) (barrier α₀) n x →
        (rule α₀ ha).smoothing n (x, y) = Measure.dirac y) ∧
      (Switched (rule α₀ ha) (barrier α₀) n x →
        (rule α₀ ha).smoothing n (x, y) = (rule α₀ ha).opinion n x)) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      Tendsto (fun n : ℕ => √n * (∫ y, halfSign y ∂((rule α₀ ha).opinion n (samplePrefix n ω)) -
        empMean halfSign n (samplePrefix n ω))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Var[halfSign; (rule α₀ ha).opinion n (samplePrefix n ω)]) atTop
        (𝓝 1)) ∧
    (∀ h : ℝ, Tendsto (fun n =>
      coverageProb volume halfSign ((rule α₀ ha).terminalLaw halfSign) n h α₀) atTop
        (𝓝 (ENNReal.ofReal (1 - α₀)))) ∧
    (VanishesInProbability (volume : Measure unitInterval) fun n x =>
      wassersteinTwo (centredErrorLaw ((rule α₀ ha).terminalLaw halfSign) n x)
        (W.map fun ω => B (stopTime (barrier α₀) fun t => B t ω) ω)) ∧
    ConvergesInProbability (volume : Measure unitInterval) ((rule α₀ ha).futureLoss halfSign)
      (1 - ∫ ω, (stopTime (barrier α₀) (fun t => B t ω) : ℝ) ∂W) ∧
    0 < 1 - ∫ ω, (stopTime (barrier α₀) (fun t => B t ω) : ℝ) ∂W := by
  have hz : 0 < barrier α₀ := (gaussianReal_Icc_normalQuantile hα₀).2
  have hν := isExitLaw_stopLaw hB hz
  obtain ⟨h1, h2⟩ := integral_sq_stopLaw hB hz
  have h3 := HarmonicRule.converges_futureLoss_urnExitRule (P := volume) volume ha
    measurable_halfSign halfSign_sq integral_halfSign hz hν
  rw [h1] at h3
  refine ⟨opinion_zero ha, (rule α₀ ha).invariant, fun n x y =>
    ⟨fun hx => smoothing_of_not_switched ha hx y, fun hx => smoothing_of_switched ha hx y⟩, ?_,
    fun h => ?_, ?_, h3, by linarith⟩
  · filter_upwards [HarmonicRule.ae_tendsto_displacement_urnExitRule (P := volume) volume ha
      measurable_halfSign (z := barrier α₀) halfSign_sq,
      HarmonicRule.ae_tendsto_variance_urnExitRule (P := volume) volume ha measurable_halfSign
        (z := barrier α₀) halfSign_sq integral_halfSign] with ω h4 h5 using ⟨h4, h5⟩
  · exact HarmonicRule.tendsto_coverageProb_urnExitRule volume ha measurable_halfSign halfSign_sq
      integral_halfSign hα₀ hν ((le_real_tail hα₀).trans_lt (lt_real_stopLaw hB hz)) h
  · exact HarmonicRule.vanishes_wassersteinTwo_urnExitRule volume ha measurable_halfSign
      halfSign_sq integral_halfSign hz hν

 
theorem exists_isBrownianReal : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B W :=
  ⟨_, _, _, _, isBrownianReal_brownian⟩

end CovarianceLoss.GaussianInterval.SingleLevel
