import CovarianceLoss.GaussianInterval.ExitForm










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology



theorem continuousAt_lawQuantile {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (h : ∀ c, lawQuantile ν p < c → p < ν.real (Iic c)) :
    ContinuousAt (lawQuantile ν) p := by
  have hnhds := Ioo_mem_nhds hp.1 hp.2
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 : ν.real (Iic c) < p := by
      by_contra h2
      exact absurd ((lawQuantile_le_iff ν hp.1 hp.2).2 (not_lt.1 h2)) (not_le.2 hc)
    filter_upwards [hnhds, Ioi_mem_nhds h1] with q hq hq1
    by_contra h2
    exact absurd ((lawQuantile_le_iff ν hq.1 hq.2).1 (not_lt.1 h2)) (not_le.2 hq1)
  · obtain ⟨d, hd, hdc⟩ := exists_between hc
    filter_upwards [hnhds, Iio_mem_nhds (h d hd)] with q hq hq1
    exact ((lawQuantile_le_iff ν hq.1 hq.2).2 (le_of_lt hq1)).trans_lt hdc

variable {z : ℝ} {ν : Measure ℝ}

namespace IsExitLaw

 
theorem real_Iic (hν : IsExitLaw z ν) (hz : 0 < z) {c : ℝ} (hc : c ∈ Ico (-z) z) :
    ν.real (Iic c) = atomMass z + ∫ x in -z..c, exitDensity z x := by
  have := hν.isProbabilityMeasure
  have h1 : ν.real (Iic c) = ν.real (Icc (-z) c) := by
    refine measureReal_congr ?_
    filter_upwards [hν.abs_le] with x hx
    exact ⟨fun h => ⟨(_root_.abs_le.1 hx).1, h⟩, fun h => h.2⟩
  have h2 : ν.real (Ioc (-z) c) = ∫ x in -z..c, exitDensity z x := by
    have h3 : Ioc (-z) c ⊆ Ioo (-z) z := Ioc_subset_Ioo_right hc.2
    have h4 : ν.restrict (Ioo (-z) z) (Ioc (-z) c) = _ :=
      congrArg (fun μ : Measure ℝ => μ (Ioc (-z) c)) (hν.restrict_eq hz)
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left h3,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left h3, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      lintegral_exitDensity hz le_rfl hc.1 hc.2.le] at h4
    rw [measureReal_def, h4, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hc.1 fun x hx =>
      exitDensity_nonneg hz ⟨hx.1, hx.2.trans hc.2.le⟩
  have h5 : Icc (-z) c = {-z} ∪ Ioc (-z) c := by
    rw [union_comm, Ioc_union_left hc.1]
  rw [h1, h5, measureReal_union (disjoint_singleton_left.2 left_notMem_Ioc)
    measurableSet_Ioc, h2, (hν.real_singleton hz).2]

 
theorem real_Iic_of_lt (hν : IsExitLaw z ν) {c : ℝ} (hc : c < -z) : ν.real (Iic c) = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  left
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hν.abs_le)
  have hx' : x ≤ c := hx
  exact not_le.2 (lt_of_lt_of_le (by linarith) (neg_le_abs x))

 
theorem real_Iic_of_ge (hν : IsExitLaw z ν) {c : ℝ} (hc : z ≤ c) : ν.real (Iic c) = 1 := by
  have := hν.isProbabilityMeasure
  have h2 : Iic c ∈ ae ν := by
    filter_upwards [hν.abs_le] with x hx using ((le_abs_self x).trans hx).trans hc
  rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1 h2, ENNReal.toReal_one]

 
theorem real_Iic_lt (hν : IsExitLaw z ν) (hz : 0 < z) {c d : ℝ} (hc : -z ≤ c) (hcd : c < d)
    (hd : d < z) : ν.real (Iic c) < ν.real (Iic d) := by
  rw [hν.real_Iic hz ⟨hc, hcd.trans hd⟩, hν.real_Iic hz ⟨hc.trans hcd.le, hd⟩,
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_exitDensity hz (-z) c)
      (intervalIntegrable_exitDensity hz c d)]
  linarith [(integral_exitDensity_mem_Ioo hc hcd hd.le).1]

theorem neg_le_lawQuantile (hν : IsExitLaw z ν) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    -z ≤ lawQuantile ν p := by
  have := hν.isProbabilityMeasure
  refine le_of_forall_lt fun c hc => ?_
  by_contra h
  rw [not_lt, lawQuantile_le_iff ν hp.1 hp.2, hν.real_Iic_of_lt hc] at h
  exact absurd hp.1 (not_lt.2 h)

 
theorem continuousAt_lawQuantile (hν : IsExitLaw z ν) (hz : 0 < z) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) : ContinuousAt (lawQuantile ν) p := by
  have := hν.isProbabilityMeasure
  refine GaussianInterval.continuousAt_lawQuantile hp fun c hc => ?_
  have h1 : p ≤ ν.real (Iic (lawQuantile ν p)) := (lawQuantile_le_iff ν hp.1 hp.2).1 le_rfl
  rcases le_or_gt z c with h2 | h2
  · rw [hν.real_Iic_of_ge h2]
    exact hp.2
  · exact h1.trans_lt (hν.real_Iic_lt hz (hν.neg_le_lawQuantile hp) hc h2)

 
theorem lawQuantile_eq (hν : IsExitLaw z ν) (hz : 0 < z) {p c : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (-z) z) (h : ν.real (Iic c) = p) : lawQuantile ν p = c := by
  have := hν.isProbabilityMeasure
  refine le_antisymm ((lawQuantile_le_iff ν hp.1 hp.2).2 h.ge) (le_of_forall_lt fun d hd => ?_)
  by_contra h1
  rw [not_lt, lawQuantile_le_iff ν hp.1 hp.2] at h1
  have h2 : ν.real (Iic (max d (-z))) < p :=
    h ▸ hν.real_Iic_lt hz (le_max_right _ _) (max_lt hd hc.1) hc.2
  exact absurd (h1.trans (measureReal_mono (Iic_subset_Iic.2 (le_max_left _ _)))) (not_le.2 h2)



theorem lawQuantile_of_le (hν : IsExitLaw z ν) (hz : 0 < z) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : interiorMass z ≤ u) :
    lawQuantile ν ((1 - u) / 2) = -z ∧ lawQuantile ν ((1 + u) / 2) = z := by
  have := hν.isProbabilityMeasure
  obtain ⟨h0, h1⟩ := hu
  refine ⟨lawQuantile_eq_neg_of_atom hν.abs_le (by linarith) (by linarith) ?_,
    le_antisymm ?_ (le_of_forall_lt fun c hc => ?_)⟩
  · rw [(hν.real_singleton hz).2, atomMass]
    linarith
  · rw [lawQuantile_le_iff ν (by linarith) (by linarith), hν.real_Iic_of_ge le_rfl]
    linarith
  · by_contra h2
    rw [not_lt, lawQuantile_le_iff ν (by linarith) (by linarith)] at h2
    have h3 : max c (-z) < z := max_lt hc (by linarith)
    have h4 := h2.trans (measureReal_mono (μ := ν) (Iic_subset_Iic.2 (le_max_left c (-z))))
    rw [hν.real_Iic hz ⟨le_max_right _ _, h3⟩, atomMass] at h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exitDensity hz (-z) (max c (-z)))
      (intervalIntegrable_exitDensity hz (max c (-z)) z)
    rw [← interiorMass] at h5
    linarith [(integral_exitDensity_mem_Ioo (le_max_right c (-z)) h3 le_rfl).1]



theorem exists_lawQuantile_of_lt (hν : IsExitLaw z ν) (hz : 0 < z) {u : ℝ} (hu0 : 0 < u)
    (hu : u < interiorMass z) : ∃ r ∈ Ioo 0 z, lawQuantile ν ((1 - u) / 2) = -r ∧
      lawQuantile ν ((1 + u) / 2) = r ∧ ∫ x in -r..r, exitDensity z x = u ∧
        u < 2 * stdCDF r - 1 := by
  have hu1 : u < 1 := hu.trans (interiorMass_lt_one hz)
  have hc : Continuous fun r => ∫ x in -z..r, exitDensity z x :=
    intervalIntegral.continuous_primitive (intervalIntegrable_exitDensity hz) (-z)
  have h1 : ∀ r, ∫ x in -r..r, exitDensity z x =
      (∫ x in -z..r, exitDensity z x) - ∫ x in -z..-r, exitDensity z x := fun r =>
    (intervalIntegral.integral_interval_sub_left (intervalIntegrable_exitDensity hz _ _)
      (intervalIntegrable_exitDensity hz _ _)).symm
  have hG : Continuous fun r => ∫ x in -r..r, exitDensity z x := by
    simp only [h1]
    exact hc.sub (hc.comp continuous_neg)
  have h2 : u ∈ Ioo (∫ x in -(0 : ℝ)..0, exitDensity z x) (∫ x in -z..z, exitDensity z x) := by
    rw [neg_zero, intervalIntegral.integral_same]
    exact ⟨hu0, hu⟩
  obtain ⟨r, hr, hru⟩ := intermediate_value_Ioo hz.le hG.continuousOn h2
  have hru : ∫ x in -r..r, exitDensity z x = u := hru
  have h3 : ∫ x in r..z, exitDensity z x = ∫ x in -z..-r, exitDensity z x := by
    rw [← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun x _ => (exitDensity_neg z x).symm
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exitDensity hz (-z) (-r)) (intervalIntegrable_exitDensity hz (-r) r)
  have h5 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exitDensity hz (-z) r) (intervalIntegrable_exitDensity hz r z)
  rw [← interiorMass] at h5
  have h6 : -r ∈ Ioo (-z) z := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h7 : r ∈ Ioo (-z) z := ⟨by linarith [hr.1, hr.2], hr.2⟩
  refine ⟨r, hr, hν.lawQuantile_eq hz ⟨by linarith, by linarith⟩ h6 ?_,
    hν.lawQuantile_eq hz ⟨by linarith, by linarith⟩ h7 ?_, hru, ?_⟩
  · rw [hν.real_Iic hz ⟨h6.1.le, h6.2⟩, atomMass]
    linarith
  · rw [hν.real_Iic hz ⟨h7.1.le, h7.2⟩, atomMass]
    linarith
  · have h8 := (integral_exitDensity_mem_Ioo h6.1.le (by linarith [hr.1] : -r < r) hr.2.le).2
    rw [hru, stdCDF_neg] at h8
    linarith

end IsExitLaw

end CovarianceLoss.GaussianInterval
