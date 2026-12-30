import CovarianceLoss.ClippedTransfer
import CovarianceLoss.ClippedQuantile
import CovarianceLoss.ClippedLoss
import CovarianceLoss.GaussianInterval.DistinctCoverage
import CovarianceLoss.GaussianInterval.SingleLevelExample

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

open SingleLevel (halfSign measurable_halfSign halfSign_sq integral_halfSign)

variable {a c α₀ : ℝ}

theorem integrable_sq_clippedNormal (hc : 0 ≤ c) :
    Integrable (fun z => z ^ 2) (clippedNormal c : Measure ℝ) := by
  rw [clippedNormal, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    integrable_map_measure (by fun_prop) (lipschitz_clip c).continuous.measurable.aemeasurable]
  exact integrable_clip_sq hc

theorem limit_cutoff_pos (h₀ : α₀ ∈ Ioo (0 : ℝ) 1) :
    0 < centralQuantile (1 - α₀) :=
  centralQuantile_pos ⟨by linarith [h₀.2], by linarith [h₀.1]⟩

variable (ha : 0 < a) (h₀ : α₀ ∈ Ioo (0 : ℝ) 1)

noncomputable def cutoffRule : HarmonicRule unitInterval a :=
  rule volume ha (limit_cutoff_pos h₀).le measurable_halfSign

theorem cutoff_opinion (n : ℕ) (x : Fin n → unitInterval) (hi : Function.Injective x) :
    (cutoffRule ha h₀).opinion n x = (polyaRule volume ha).opinion n x :=
  rule_opinion volume ha (limit_cutoff_pos h₀).le measurable_halfSign hi

theorem cutoff_wasserstein :
    let A := cutoffRule ha h₀
    Tendsto (fun p : Σ n, Fin n → unitInterval =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw halfSign) p.1 p.2)
        (clippedNormal (centralQuantile (1 - α₀))))
      (distinctHistories (A.predictiveMean halfSign)) (𝓝 0) :=
  tendsto_rule_wasserstein volume ha (limit_cutoff_pos h₀).le measurable_halfSign halfSign_sq

theorem cutoff_coverage {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (h : ℝ) :
    Tendsto (fun n =>
      coverageProb volume halfSign ((cutoffRule ha h₀).terminalLaw halfSign) n h α) atTop
        (𝓝 (ENNReal.ofReal (min (1 - α) (1 - α₀)))) := by
  have hl : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hu : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [← (clipped_nominal h₀ hα).2.2]
  exact DistinctLimits.coverage_tilt (P := volume) volume ha (cutoffRule ha h₀)
    (cutoff_opinion ha h₀) measurable_halfSign halfSign_sq integral_halfSign
    (cutoff_wasserstein ha h₀) hα (clipped_quantile (limit_cutoff_pos h₀).le hl).2
    (clipped_quantile (limit_cutoff_pos h₀).le hu).2 h

theorem cutoff_loss :
    let c := centralQuantile (1 - α₀)
    ConvergesInProbability (volume : Measure unitInterval) ((cutoffRule ha h₀).futureLoss halfSign)
      (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) ∧
    0 < (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) := by
  intro c
  have hc : 0 ≤ c := (limit_cutoff_pos h₀).le
  refine ⟨?_, (clipped_loss hc).2⟩
  rw [← (clipped_loss hc).1]
  exact DistinctLimits.iid_loss volume ha (cutoffRule ha h₀) (cutoff_opinion ha h₀)
    measurable_halfSign halfSign_sq integral_halfSign (cutoff_wasserstein ha h₀)
    (integrable_sq_clippedNormal hc)

theorem cutoff_rule_limits :
    let c := centralQuantile (1 - α₀)
    let A := cutoffRule ha h₀
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      Tendsto (fun n : ℕ => √n * (A.predictiveMean halfSign n (samplePrefix n ω) -
        empMean halfSign n (samplePrefix n ω))) atTop (𝓝 0) ∧
      Tendsto (fun n => Var[halfSign; A.opinion n (samplePrefix n ω)]) atTop (𝓝 1) ∧
      Tendsto (fun n => wassersteinTwo
        (centredErrorLaw (A.terminalLaw halfSign) n (samplePrefix n ω)) (clippedNormal c))
        atTop (𝓝 0) ∧
      Tendsto (fun n => A.futureLoss halfSign n (samplePrefix n ω)) atTop
        (𝓝 (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1))) ∧
    (VanishesInProbability (volume : Measure unitInterval) fun n x =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw halfSign) n x) (clippedNormal c)) ∧
    (∀ h : ℝ, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n =>
        localTilt volume (score volume halfSign) n h) {x |
          ε ≤ wassersteinTwo (centredErrorLaw (A.terminalLaw halfSign) n x) (clippedNormal c)})
        atTop (𝓝 0)) := by
  intro c A
  have hd := DistinctLimits.ae_displacement (P := volume) volume ha A
    (cutoff_opinion ha h₀) measurable_halfSign halfSign_sq
  have hv := DistinctLimits.ae_mean_variance volume ha A
    (cutoff_opinion ha h₀) measurable_halfSign halfSign_sq integral_halfSign
  have hw := cutoff_wasserstein ha h₀
  have hc : 0 ≤ c := (limit_cutoff_pos h₀).le
  have hl := DistinctLimits.ae_wasserstein_loss volume ha A
    (cutoff_opinion ha h₀) measurable_halfSign halfSign_sq integral_halfSign hw
    (integrable_sq_clippedNormal hc)
  rw [(clipped_loss hc).1] at hl
  refine ⟨?_, DistinctLimits.iid_wasserstein volume ha A (cutoff_opinion ha h₀)
      measurable_halfSign halfSign_sq integral_halfSign hw,
    fun h _ hε => DistinctLimits.wasserstein_tilt volume ha A (cutoff_opinion ha h₀)
      measurable_halfSign halfSign_sq integral_halfSign hw h hε⟩
  filter_upwards [hd, hv, hl] with ω h₁ h₂ h₃ using ⟨h₁, h₂.2, h₃⟩

end CovarianceLoss.GaussianInterval.Clipped
