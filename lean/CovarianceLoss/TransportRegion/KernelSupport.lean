import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.MeasureComp

















open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

section Minorization

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]



theorem support_eq_of_smul_le {μ ν : Measure H} {t : ℝ≥0∞} (ht : t ≠ 0) (hle : t • μ ≤ ν)
    (hnull : ν μ.supportᶜ = 0) : ν.support = μ.support := by
  refine Set.Subset.antisymm
    (Measure.support_subset_of_isClosed Measure.isClosed_support (mem_ae_iff.2 hnull))
    fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  have h1 : 0 < t * μ U := ENNReal.mul_pos ht (hx U hU).ne'
  have h2 : t * μ U ≤ ν U := by simpa using Measure.le_iff'.1 hle U
  exact h1.trans_le h2

end Minorization

section Invariance

variable {E H : Type*} [MeasurableSpace E] [TopologicalSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {q : Measure E} {K : Kernel E E} {Φ : E → H}



theorem ae_support_map_kernel_subset (hK : K ∘ₘ q = q) (hΦ : Measurable Φ) {T : Set H}
    (hT : IsClosed T) (h : q (Φ ⁻¹' Tᶜ) = 0) : ∀ᵐ x ∂q, ((K x).map Φ).support ⊆ T := by
  have hm : MeasurableSet (Φ ⁻¹' Tᶜ) := hΦ hT.measurableSet.compl
  have h0 : ∫⁻ x, K x (Φ ⁻¹' Tᶜ) ∂q = 0 := by
    rw [← Measure.bind_apply hm K.aemeasurable, hK, h]
  filter_upwards [(lintegral_eq_zero_iff (K.measurable_coe hm)).1 h0] with x hx
  refine Measure.support_subset_of_isClosed hT ?_
  rw [mem_ae_iff, Measure.map_apply hΦ hT.measurableSet.compl]
  exact hx



theorem ae_support_map_kernel_subset_support [HereditarilyLindelofSpace H] (hK : K ∘ₘ q = q)
    (hΦ : Measurable Φ) : ∀ᵐ x ∂q, ((K x).map Φ).support ⊆ (q.map Φ).support := by
  refine ae_support_map_kernel_subset hK hΦ Measure.isClosed_support ?_
  rw [← Measure.map_apply hΦ Measure.isClosed_support.measurableSet.compl]
  exact Measure.measure_compl_support

end Invariance

section Section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]



theorem forall_support_mem_of_ae {ν : Measure H} {F : Set (H × H)} (hF : IsClosed F) {m u : H}
    {w : ℝ} (h : ∀ᵐ y ∂ν, (w • m + (1 - w) • y, u) ∈ F) :
    ∀ y ∈ ν.support, (w • m + (1 - w) • y, u) ∈ F := by
  have hc : Continuous fun y : H ↦ (w • m + (1 - w) • y, u) := by fun_prop
  exact Measure.support_subset_of_isClosed (hF.preimage hc) h

end Section

end CovarianceLoss.TransportRegion
