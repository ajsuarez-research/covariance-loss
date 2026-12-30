import CovarianceLoss.WeakTransport
import CovarianceLoss.QuadraticTransport

open MeasureTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {K : ℝ≥0}

theorem memLp_two_of_fourth {P : Measure H} [IsFiniteMeasure P]
    (h : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂P) ≤ K) : MemLp id 2 P := by
  have hi : Integrable (fun z ↦ ‖z‖ ^ 4) P :=
    ⟨(continuous_norm.pow 4).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
        (lt_of_le_of_lt h ENNReal.coe_lt_top)⟩
  refine (memLp_two_iff_integrable_sq_norm stronglyMeasurable_id.aestronglyMeasurable).mpr ?_
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, id, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z‖)]
  linarith only [sq_nonneg (‖z‖ ^ 2 - 1), sq_nonneg ‖z‖]

theorem transport_second_difference {P Q : Measure H} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : MemLp id 2 P) (hq : MemLp id 2 Q) :
    ((eLpNorm id 2 P).toReal - (eLpNorm id 2 Q).toReal) ^ 2 ≤
      (quadraticTransportSq P Q).toReal := by
  let γ := P.prod Q
  have h₁ : γ.map Prod.fst = P := Measure.fst_prod
  have h₂ : γ.map Prod.snd = Q := Measure.snd_prod
  have hf : MemLp id 2 (γ.map Prod.fst) := by rwa [h₁]
  have hg : MemLp id 2 (γ.map Prod.snd) := by rwa [h₂]
  have hu : MemLp Prod.fst 2 γ := hf.comp_of_map measurable_fst.aemeasurable
  have hv : MemLp Prod.snd 2 γ := hg.comp_of_map measurable_snd.aemeasurable
  have h := (quadraticTransportSq_bounds hu hv).2.1
  have hf' : eLpNorm id 2 P = eLpNorm Prod.fst 2 γ := by
    rw [← h₁, eLpNorm_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable]
    rfl
  have hg' : eLpNorm id 2 Q = eLpNorm Prod.snd 2 γ := by
    rw [← h₂, eLpNorm_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable]
    rfl
  rw [h₁, h₂, ← hf', ← hg', sub_sq_comm] at h
  exact h

variable {P : ProbabilityMeasure H} {Q : ℕ → ProbabilityMeasure H}

theorem tendsto_second_of_transport (hp : MemLp id 2 (P : Measure H))
    (hq : ∀ n, MemLp id 2 (Q n : Measure H))
    (ht : Tendsto (fun n ↦ quadraticTransportSq (Q n : Measure H) (P : Measure H)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, ‖z‖ ^ 2 ∂(Q n : Measure H)) atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(P : Measure H))) := by
  have he : Tendsto (fun n ↦ (eLpNorm id 2 (Q n : Measure H)).toReal) atTop
      (𝓝 (eLpNorm id 2 (P : Measure H)).toReal) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).sqrt
    rw [ENNReal.toReal_zero, Real.sqrt_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ norm_nonneg _) ?_
    intro n
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Function.comp_apply] using
      Real.sqrt_le_sqrt (transport_second_difference (hq n) hp)
  have hi (μ : Measure H) (h : MemLp id 2 μ) :
      (∫ z, ‖z‖ ^ 2 ∂μ) = (eLpNorm id 2 μ).toReal ^ 2 := integral_sq_eq h
  simp_rw [hi _ hp, hi _ (hq _)]
  exact he.pow 2

theorem tendsto_second_of_fourth (ht : Tendsto Q atTop (𝓝 P))
    (hK : ∀ n, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H)) ≤ K) :
    Tendsto (fun n ↦ ∫ z, ‖z‖ ^ 2 ∂(Q n : Measure H)) atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(P : Measure H))) :=
  tendsto_second_of_transport (memLp_two_of_fourth (fourth_bound_of_tendsto ht hK))
    (fun n ↦ memLp_two_of_fourth (hK n)) (tendsto_quadraticTransportSq_of_fourth ht hK)

end CovarianceLoss.GaussianInterval
