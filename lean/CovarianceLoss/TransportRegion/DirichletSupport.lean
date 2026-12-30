import CovarianceLoss.BetaMarginals
import CovarianceLoss.HarmonicCoupling
import Mathlib.MeasureTheory.Measure.Support
















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

 
theorem betaMeasure_singleton_zero (α β : ℝ) : betaMeasure α β {0} = 0 :=
  withDensity_absolutelyContinuous _ _ Real.volume_singleton

section Beta

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace E]
  {q : Measure E} [IsProbabilityMeasure q] {s : ℝ} {M : Kernel Ω E} [IsMarkovKernel M]



theorem ae_measure_eq_zero_iff (h : BetaMarginals μ M q s) {A : Set E} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, (M ω A = 0 ↔ q A = 0) := by
  have hm : Measurable (fun ω ↦ (M ω).real A) := (M.measurable_coe hA).ennreal_toReal
  have key : ∀ᵐ t ∂μ.map (fun ω ↦ (M ω).real A), (t = 0 ↔ q.real A = 0) := by
    rw [h A hA]
    split_ifs with h₀ h₁
    · rw [ae_dirac_eq, eventually_pure]
      simp [h₀]
    · rw [ae_dirac_eq, eventually_pure]
      simp [h₀]
    · have hset : {t : ℝ | ¬(t = 0 ↔ q.real A = 0)} = {0} := by
        ext t
        simp [h₀]
      rw [ae_iff, hset]
      exact betaMeasure_singleton_zero _ _
  filter_upwards [ae_of_ae_map hm.aemeasurable key] with ω hω
  rwa [measureReal_eq_zero_iff, measureReal_eq_zero_iff] at hω

variable {H : Type*} [TopologicalSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [OpensMeasurableSpace H]



theorem ae_support_map_eq (h : BetaMarginals μ M q s) {Φ : E → H} (hΦ : Measurable Φ) :
    ∀ᵐ ω ∂μ, ((M ω).map Φ).support = (q.map Φ).support := by
  have hall : ∀ᵐ ω ∂μ, ∀ t ∈ TopologicalSpace.countableBasis H,
      (M ω (Φ ⁻¹' t) = 0 ↔ q (Φ ⁻¹' t) = 0) := by
    rw [ae_ball_iff (TopologicalSpace.countable_countableBasis H)]
    intro t ht
    exact ae_measure_eq_zero_iff h
      (hΦ (TopologicalSpace.isOpen_of_mem_countableBasis ht).measurableSet)
  filter_upwards [hall] with ω hω
  ext x
  have hb := (TopologicalSpace.isBasis_countableBasis H).nhds_hasBasis (a := x)
  rw [hb.mem_measureSupport, hb.mem_measureSupport]
  refine forall₂_congr fun t ht ↦ ?_
  have hmt := (TopologicalSpace.isOpen_of_mem_countableBasis ht.1).measurableSet
  rw [Measure.map_apply hΦ hmt, Measure.map_apply hΦ hmt, pos_iff_ne_zero, pos_iff_ne_zero,
    ne_eq, ne_eq, hω t ht.1]

end Beta

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [TopologicalSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]



theorem ae_support_initial (n : ℕ) (x : Fin n → E) {Φ : E → H} (hΦ : Measurable Φ) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      ((initialMeasure (Fin n → E) E ω).map Φ).support = ((R.opinion n x).map Φ).support :=
  ae_support_map_eq (R.jointLaw_initial_beta ha n x) hΦ

end Rule

end CovarianceLoss.TransportRegion
