import CovarianceLoss.FourthTransport
import CovarianceLoss.GaussianInterval.Wasserstein

open MeasureTheory Set Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {P : ProbabilityMeasure H} {Q : ℕ → ProbabilityMeasure H}
  {K : ℝ≥0}

omit [SecondCountableTopology H] in
theorem fourth_bound_of_tendsto (ht : Tendsto Q atTop (𝓝 P))
    (hK : ∀ n, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H)) ≤ K) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(P : Measure H)) ≤ K := by
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (P : Measure H)) (μs := fun n ↦ (Q n : Measure H)) (f := fun z ↦ ‖z‖ ^ 4)
    (by fun_prop) (fun z ↦ by positivity)
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG
  exact h.trans (liminf_le_of_frequently_le' (Frequently.of_forall hK))

theorem tendsto_quadraticTransportSq_of_fourth (ht : Tendsto Q atTop (𝓝 P))
    (hK : ∀ n, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H)) ≤ K) :
    Tendsto (fun n ↦ quadraticTransportSq (Q n : Measure H) (P : Measure H)) atTop (𝓝 0) := by
  have hP := fourth_bound_of_tendsto ht hK
  let g (r : ℝ) := ENNReal.ofReal (r ^ 2) + ENNReal.ofReal r * (K + K : ℝ≥0∞)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous g := (ENNReal.continuous_ofReal.comp (continuous_id.pow 2)).add
      ((ENNReal.continuous_mul_const (by finiteness : (K + K : ℝ≥0∞) ≠ ∞)).comp
        ENNReal.continuous_ofReal)
    simpa [g] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_order.2 ⟨fun a ha ↦ False.elim ((not_lt_of_ge bot_le) ha), ?_⟩
  intro b hb
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (hpos.and (hg.eventually (gt_mem_nhds hb))).exists
  obtain ⟨γ, hγ, hx, hy, ht'⟩ := exists_concentrated_couplings ht (show 0 < r from hr)
  have h : Tendsto (fun n ↦ g r + ENNReal.ofReal (2 / r) * γ n {z | r < dist z.1 z.2})
      atTop (𝓝 (g r)) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := g r)).add
      (ENNReal.Tendsto.const_mul ht' (.inr (ENNReal.ofReal_ne_top (r := 2 / r))))
  filter_upwards [h.eventually (gt_mem_nhds hr')] with n hn
  let := hγ n
  exact (coupling_cost_fourth_le (hx n) (hy n) (hK n) hP hr).trans_lt hn

theorem tendsto_wassersteinTwo_of_fourth (ht : Tendsto Q atTop (𝓝 P))
    (hK : ∀ n, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H)) ≤ K) :
    Tendsto (fun n ↦ wassersteinTwo (Q n : Measure H) (P : Measure H)) atTop (𝓝 0) := by
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp
    (tendsto_quadraticTransportSq_of_fourth ht hK)
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    wassersteinTwo] using h

end CovarianceLoss.GaussianInterval
