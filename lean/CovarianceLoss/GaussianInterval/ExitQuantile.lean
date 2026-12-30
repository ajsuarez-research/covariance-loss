import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.GaussianInterval.SineTest
import CovarianceLoss.GaussianInterval.StoppedLaw











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real



structure IsExitLaw (z : ℝ) (ν : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  abs_le : ∀ᵐ x ∂ν, |x| ≤ z
  integral_id : ∫ x, x ∂ν = 0
  integral_sin : ∀ k : ℕ, ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂ν =
    Real.exp (-((k * π / (2 * z)) ^ 2 / 2)) * Real.sin (k * π / (2 * z) * z)

 
theorem sin_frequency_eq_zero {z : ℝ} (hz : 0 < z) (k : ℕ) :
    Real.sin (k * π / (2 * z) * (z + z)) = 0 := by
  have h : (k : ℝ) * π / (2 * z) * (z + z) = k * π := by
    field_simp
    ring
  rw [h, Real.sin_nat_mul_pi]

variable {z : ℝ} {ν : Measure ℝ}

 
theorem IsExitLaw.eq {μ : Measure ℝ} (hμ : IsExitLaw z μ) (hν : IsExitLaw z ν) (hz : 0 < z) :
    μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact eq_of_sine_integrals hz hμ.abs_le hν.abs_le (hμ.integral_id.trans hν.integral_id.symm)
    fun k => (hμ.integral_sin k).trans (hν.integral_sin k).symm

 
theorem IsExitLaw.map_neg (hν : IsExitLaw z ν) (hz : 0 < z) : ν.map (fun x => -x) = ν := by
  have := hν.isProbabilityMeasure
  refine IsExitLaw.eq ⟨inferInstance, ?_, ?_, ?_⟩ hν hz
  · rw [ae_map_iff measurable_neg.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    simpa only [abs_neg] using hν.abs_le
  · rw [integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg, hν.integral_id,
      neg_zero]
  · intro k
    have h2 : (k : ℝ) * π / (2 * z) * (2 * z) = k * π := by
      field_simp
    have hs : ∀ y : ℝ, Real.sin (k * π - y) = -Real.cos (k * π) * Real.sin y := fun y => by
      rw [Real.sin_sub, Real.sin_nat_mul_pi]
      ring
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    have h1 : ∀ x : ℝ, Real.sin (k * π / (2 * z) * (-x + z)) =
        -Real.cos (k * π) * Real.sin (k * π / (2 * z) * (x + z)) := fun x => by
      rw [← hs]
      congr 1
      linear_combination h2
    simp_rw [h1]
    rw [integral_const_mul, hν.integral_sin k]
    have h3 : Real.sin (k * π / (2 * z) * z) =
        -Real.cos (k * π) * Real.sin (k * π / (2 * z) * z) := by
      rw [← hs]
      congr 1
      linear_combination h2
    linear_combination -Real.exp (-((k * π / (2 * z)) ^ 2 / 2)) * h3

 
theorem IsExitLaw.real_singleton_neg (hν : IsExitLaw z ν) (hz : 0 < z) :
    ν.real {-z} = ν.real {z} := by
  conv_lhs => rw [← hν.map_neg hz]
  rw [map_measureReal_apply measurable_neg (measurableSet_singleton _)]
  congr 1
  ext x
  simp only [mem_preimage, mem_singleton_iff, neg_inj]

 
theorem IsExitLaw.two_mul_real_singleton (hν : IsExitLaw z ν) (hz : 0 < z) :
    2 * ν.real {z} = ν.real {x | |x| = z} := by
  have := hν.isProbabilityMeasure
  have hs : {x : ℝ | |x| = z} = {z} ∪ {-z} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
    exact abs_eq hz.le
  have hd : Disjoint ({z} : Set ℝ) {-z} := by
    rw [disjoint_singleton]
    linarith
  rw [hs, measureReal_union hd (measurableSet_singleton _), hν.real_singleton_neg hz]
  ring

 
theorem lawQuantile_eq_neg_of_atom [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, |x| ≤ z) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≤ ν.real {-z}) : lawQuantile ν p = -z := by
  refine le_antisymm ?_ (le_of_forall_lt fun c hc => ?_)
  · rw [lawQuantile_le_iff ν hp0 hp1]
    exact hp.trans (measureReal_mono (singleton_subset_iff.2 self_mem_Iic))
  · by_contra h
    rw [not_lt, lawQuantile_le_iff ν hp0 hp1] at h
    have h0 : ν.real (Iic c) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hν)
      have hx' : x ≤ c := hx
      rw [mem_ofPred_eq, not_le]
      exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
    linarith

 
theorem lawQuantile_eq_of_atom [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, |x| ≤ z) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp : 1 - ν.real {z} < p) : lawQuantile ν p = z := by
  refine le_antisymm ?_ (le_of_forall_lt fun c hc => ?_)
  · rw [lawQuantile_le_iff ν hp0 hp1]
    have h1 : ν.real (Iic z) = 1 := by
      have h2 : Iic z ∈ ae ν := by
        filter_upwards [hν] with x hx using (le_abs_self x).trans hx
      rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1 h2, ENNReal.toReal_one]
    exact h1 ▸ hp1.le
  · by_contra h
    rw [not_lt, lawQuantile_le_iff ν hp0 hp1] at h
    have h1 : ν.real (Iic c) ≤ ν.real {z}ᶜ :=
      measureReal_mono fun x hx => by
        have hx' : x ≤ c := hx
        exact fun hxz => by
          rw [mem_singleton_iff] at hxz
          linarith
    rw [probReal_compl_eq_one_sub (measurableSet_singleton z)] at h1
    linarith



theorem IsExitLaw.lawQuantile_outer (hν : IsExitLaw z ν) (hz : 0 < z) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hα2 : α < ν.real {x | |x| = z}) :
    (lawQuantile ν (α / 2) = -z ∧ ContinuousAt (lawQuantile ν) (α / 2)) ∧
      lawQuantile ν (1 - α / 2) = z ∧ ContinuousAt (lawQuantile ν) (1 - α / 2) := by
  have := hν.isProbabilityMeasure
  obtain ⟨h0, h1⟩ := hα
  rw [← hν.two_mul_real_singleton hz] at hα2
  have hm : α / 2 < ν.real {z} := by linarith
  have hlow : ∀ᶠ p in 𝓝 (α / 2), lawQuantile ν p = -z := by
    filter_upwards [Ioo_mem_nhds (by linarith : 0 < α / 2) (by linarith : α / 2 < 1),
      Iio_mem_nhds hm] with p hp hp'
    exact lawQuantile_eq_neg_of_atom hν.abs_le hp.1 hp.2
      ((le_of_lt hp').trans (hν.real_singleton_neg hz).ge)
  have hup : ∀ᶠ p in 𝓝 (1 - α / 2), lawQuantile ν p = z := by
    filter_upwards [Ioo_mem_nhds (by linarith : 0 < 1 - α / 2) (by linarith : 1 - α / 2 < 1),
      Ioi_mem_nhds (by linarith : 1 - ν.real {z} < 1 - α / 2)] with p hp hp'
    exact lawQuantile_eq_of_atom hν.abs_le hp.1 hp.2 hp'
  exact ⟨⟨hlow.self_of_nhds, continuousAt_const.congr (hlow.mono fun _ h => h.symm)⟩,
    hup.self_of_nhds, continuousAt_const.congr (hup.mono fun _ h => h.symm)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

 
noncomputable def stopLaw (z : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure ℝ :=
  P.map fun ω => stopValue z fun t => B t ω

namespace IsNormalizedBrownian

 
theorem isExitLaw (hB : IsNormalizedBrownian B P) (hz : 0 < z) : IsExitLaw z (stopLaw z B P) := by
  have := hB.isProbabilityMeasure
  have hm := hB.measurable_stopValue hz
  refine ⟨by rw [stopLaw]; infer_instance, ?_, ?_, fun k => ?_⟩
  · rw [stopLaw, ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    exact ae_of_all _ fun ω => hB.abs_stopValue_le hz ω
  · rw [stopLaw, integral_map hm.aemeasurable (by fun_prop)]
    exact (hB.integral_stopValue hz).1
  · rw [stopLaw, integral_map hm.aemeasurable (by fun_prop)]
    exact hB.integral_sin_stop hz (sin_frequency_eq_zero hz k)

 
theorem integral_sq_stopLaw (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    ∫ x, x ^ 2 ∂(stopLaw z B P) = ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P ∧
      ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P < 1 := by
  rw [stopLaw, integral_map (hB.measurable_stopValue hz).aemeasurable (by fun_prop)]
  exact ⟨(hB.integral_stopValue hz).2, hB.integral_stopTime_lt_one hz⟩

 
theorem lt_real_stopLaw (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    (gaussianReal 0 1).real {x | z ≤ |x|} < (stopLaw z B P).real {x | |x| = z} := by
  have := hB.isProbabilityMeasure
  have hs : MeasurableSet {x : ℝ | |x| = z} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [stopLaw, map_measureReal_apply (hB.measurable_stopValue hz) hs]
  exact ENNReal.toReal_strict_mono (measure_ne_top _ _) (hB.measure_abs_stopValue_eq hz)

end IsNormalizedBrownian

end CovarianceLoss.GaussianInterval
