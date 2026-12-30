import CovarianceLoss.GaussianInterval.ExitDensity
import CovarianceLoss.GaussianInterval.ExitQuantile









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real

variable {z : ℝ}

 
noncomputable def interiorMass (z : ℝ) : ℝ := ∫ x in -z..z, exitDensity z x

theorem intervalIntegrable_exitDensity (hz : 0 < z) (s t : ℝ) :
    IntervalIntegrable (exitDensity z) volume s t :=
  (continuous_exitDensity hz).intervalIntegrable s t

theorem exitDensity_pos {x : ℝ} (hx : x ∈ Ioo (-z) z) : 0 < exitDensity z x :=
  (exitDensity_mem_Ioo (abs_lt.2 hx)).1

theorem exitDensity_nonneg (hz : 0 < z) {x : ℝ} (hx : x ∈ Icc (-z) z) : 0 ≤ exitDensity z x := by
  have h1 : IsClosed {x | 0 ≤ exitDensity z x} :=
    isClosed_le continuous_const (continuous_exitDensity hz)
  have h2 : closure (Ioo (-z) z) ⊆ {x | 0 ≤ exitDensity z x} :=
    h1.closure_subset_iff.2 fun y hy => (exitDensity_pos hy).le
  rw [closure_Ioo (by linarith : -z ≠ z)] at h2
  exact h2 hx

 
theorem integral_exitDensity_mem_Ioo {s t : ℝ} (hs : -z ≤ s) (hst : s < t) (ht : t ≤ z) :
    ∫ x in s..t, exitDensity z x ∈ Ioo 0 (stdCDF t - stdCDF s) := by
  have hz : 0 < z := by linarith
  have h1 : ∀ x ∈ Ioo s t, exitDensity z x ∈ Ioo 0 (stdPDF x) := fun x hx =>
    exitDensity_mem_Ioo (abs_lt.2 ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩)
  have h2 : ∫ x in s..t, stdPDF x = stdCDF t - stdCDF s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_stdCDF x)
      (continuous_stdPDF.intervalIntegrable _ _)
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_exitDensity hz s t)
    (fun x hx => (h1 x hx).1) hst, ?_⟩
  rw [← h2, ← sub_pos, ← intervalIntegral.integral_sub (continuous_stdPDF.intervalIntegrable _ _)
    (intervalIntegrable_exitDensity hz s t)]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_stdPDF.sub (continuous_exitDensity hz)).intervalIntegrable _ _)
    (fun x hx => sub_pos.2 (h1 x hx).2) hst

theorem interiorMass_mem_Ioo (hz : 0 < z) : interiorMass z ∈ Ioo 0 (2 * stdCDF z - 1) := by
  have h := integral_exitDensity_mem_Ioo (z := z) le_rfl (by linarith : -z < z) le_rfl
  rw [stdCDF_neg] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

theorem interiorMass_lt_one (hz : 0 < z) : interiorMass z < 1 := by
  have h := (cdf_le_one (gaussianReal 0 1) z)
  have h1 := (interiorMass_mem_Ioo hz).2
  rw [stdCDF] at h1
  linarith

 
noncomputable def atomMass (z : ℝ) : ℝ := (1 - interiorMass z) / 2

theorem atomMass_pos (hz : 0 < z) : 0 < atomMass z := by
  have h := interiorMass_lt_one hz
  rw [atomMass]
  linarith



noncomputable def exitMeasure (z : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (-z) z)).withDensity (fun x => ENNReal.ofReal (exitDensity z x)) +
    (ENNReal.ofReal (atomMass z) • Measure.dirac (-z) +
      ENNReal.ofReal (atomMass z) • Measure.dirac z)

theorem lintegral_exitDensity (hz : 0 < z) {s t : ℝ} (hs : -z ≤ s) (hst : s ≤ t) (ht : t ≤ z) :
    ∫⁻ x in Ioo s t, ENNReal.ofReal (exitDensity z x) =
      ENNReal.ofReal (∫ x in s..t, exitDensity z x) := by
  rw [intervalIntegral.integral_of_le hst, ← integral_Ioc_eq_integral_Ioo.symm,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_exitDensity hz).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    exact exitDensity_nonneg hz ⟨hs.trans hx.1.le, hx.2.le.trans ht⟩

theorem isFiniteMeasure_exitDensity (hz : 0 < z) : IsFiniteMeasure
    ((volume.restrict (Ioo (-z) z)).withDensity fun x => ENNReal.ofReal (exitDensity z x)) :=
  isFiniteMeasure_withDensity_ofReal
    (((continuous_exitDensity hz).integrableOn_Icc).mono_set Ioo_subset_Icc_self).hasFiniteIntegral

theorem isProbabilityMeasure_exitMeasure (hz : 0 < z) : IsProbabilityMeasure (exitMeasure z) := by
  have h1 := atomMass_pos hz
  have h2 := (interiorMass_mem_Ioo hz).1.le
  refine ⟨?_⟩
  rw [exitMeasure, add_apply, add_apply, smul_apply, smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ, measure_univ,
    smul_eq_mul, mul_one, lintegral_exitDensity hz le_rfl (by linarith) le_rfl, ← interiorMass,
    ← ENNReal.ofReal_add h1.le h1.le, ← ENNReal.ofReal_add h2 (by positivity), atomMass,
    ENNReal.ofReal_eq_one]
  ring

theorem ae_abs_le_exitMeasure (hz : 0 < z) : ∀ᵐ x ∂(exitMeasure z), |x| ≤ z := by
  have hs : MeasurableSet {x : ℝ | |x| ≤ z} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [exitMeasure, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => (abs_lt.2 hx).le)
  · exact Measure.ae_smul_measure ((ae_dirac_iff hs).2 (by rw [abs_neg, abs_of_pos hz])) _
  · exact Measure.ae_smul_measure ((ae_dirac_iff hs).2 (abs_of_pos hz).le) _

 
theorem integral_exitMeasure (hz : 0 < z) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ x, ψ x ∂(exitMeasure z) =
      (∫ x in -z..z, exitDensity z x * ψ x) + atomMass z * (ψ (-z) + ψ z) := by
  have := isFiniteMeasure_exitDensity hz
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuousOn (s := Icc (-z) z))
  have hm : Measurable fun x => ENNReal.ofReal (exitDensity z x) :=
    (continuous_exitDensity hz).measurable.ennreal_ofReal
  have h1 : Integrable ψ ((volume.restrict (Ioo (-z) z)).withDensity
      fun x => ENNReal.ofReal (exitDensity z x)) := by
    refine Integrable.of_bound hψ.aestronglyMeasurable C ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx =>
      hC x (Ioo_subset_Icc_self hx))
  have h2 : ∀ y : ℝ, Integrable ψ (ENNReal.ofReal (atomMass z) • Measure.dirac y) := fun y =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : ∀ y : ℝ, ∫ x, ψ x ∂(ENNReal.ofReal (atomMass z) • Measure.dirac y) =
      atomMass z * ψ y := fun y => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (atomMass_pos hz).le,
      smul_eq_mul]
  rw [exitMeasure, integral_add_measure h1 ((h2 _).add_measure (h2 _)),
    integral_add_measure (h2 _) (h2 _), h3, h3, mul_add,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (exitDensity_pos hx).le]

 
theorem isExitLaw_exitMeasure (hz : 0 < z) : IsExitLaw z (exitMeasure z) := by
  refine ⟨isProbabilityMeasure_exitMeasure hz, ae_abs_le_exitMeasure hz, ?_, fun k => ?_⟩
  · have h1 : ∫ x in -z..z, exitDensity z x * x = -∫ x in -z..z, exitDensity z x * x := by
      conv_lhs => rw [← neg_neg z, ← intervalIntegral.integral_comp_neg, neg_neg]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [exitDensity_neg, mul_neg]
    rw [integral_exitMeasure hz continuous_id', neg_add_cancel, mul_zero, add_zero]
    linarith
  · rw [integral_exitMeasure hz (by fun_prop), integral_exitDensity_mul_sin hz, neg_add_cancel,
      mul_zero, Real.sin_zero, sin_frequency_eq_zero hz, add_zero, mul_zero, add_zero]

variable {ν : Measure ℝ}

 
theorem IsExitLaw.eq_exitMeasure (hν : IsExitLaw z ν) (hz : 0 < z) : ν = exitMeasure z :=
  hν.eq (isExitLaw_exitMeasure hz) hz

 
theorem IsExitLaw.restrict_eq (hν : IsExitLaw z ν) (hz : 0 < z) :
    ν.restrict (Ioo (-z) z) =
      (volume.restrict (Ioo (-z) z)).withDensity fun x => ENNReal.ofReal (exitDensity z x) := by
  have h1 : ∀ y : ℝ, y ∉ Ioo (-z) z →
      (ENNReal.ofReal (atomMass z) • Measure.dirac y).restrict (Ioo (-z) z) = 0 := fun y hy => by
    rw [Measure.restrict_smul, Measure.restrict_eq_zero.2, smul_zero]
    rw [Measure.dirac_apply' _ measurableSet_Ioo, indicator_of_notMem hy]
  rw [hν.eq_exitMeasure hz, exitMeasure, Measure.restrict_add, Measure.restrict_add,
    h1 _ fun h => absurd h.1 (lt_irrefl _), h1 _ fun h => absurd h.2 (lt_irrefl _), add_zero,
    add_zero, restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_self]

 
theorem IsExitLaw.real_Ioo (hν : IsExitLaw z ν) {s t : ℝ} (hs : -z ≤ s) (hst : s ≤ t)
    (ht : t ≤ z) (hz : 0 < z) : ν.real (Ioo s t) = ∫ x in s..t, exitDensity z x := by
  have h1 : Ioo s t ⊆ Ioo (-z) z := Ioo_subset_Ioo hs ht
  have h2 : ν.restrict (Ioo (-z) z) (Ioo s t) = _ :=
    congrArg (fun μ : Measure ℝ => μ (Ioo s t)) (hν.restrict_eq hz)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left h1,
    withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left h1, lintegral_exitDensity hz hs hst ht] at h2
  rw [measureReal_def, h2, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hst fun x hx =>
    exitDensity_nonneg hz ⟨hs.trans hx.1, hx.2.trans ht⟩

 
theorem IsExitLaw.real_Icc (hν : IsExitLaw z ν) {s t : ℝ} (hs : -z < s) (hst : s ≤ t)
    (ht : t < z) (hz : 0 < z) : ν.real (Icc s t) = ∫ x in s..t, exitDensity z x := by
  have h1 : Icc s t ⊆ Ioo (-z) z := Icc_subset_Ioo hs ht
  have h2 : ν.restrict (Ioo (-z) z) (Icc s t) = _ :=
    congrArg (fun μ : Measure ℝ => μ (Icc s t)) (hν.restrict_eq hz)
  rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left h1,
    withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left h1, setLIntegral_congr Ioo_ae_eq_Icc.symm,
    lintegral_exitDensity hz hs.le hst ht.le] at h2
  rw [measureReal_def, h2, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hst fun x hx =>
    exitDensity_nonneg hz ⟨hs.le.trans hx.1, hx.2.trans ht.le⟩

 
theorem IsExitLaw.real_abs_eq (hν : IsExitLaw z ν) (hz : 0 < z) :
    ν.real {x | |x| = z} = 1 - interiorMass z := by
  have := hν.isProbabilityMeasure
  have h1 : ν.real {x | |x| = z} = ν.real (Ioo (-z) z)ᶜ := by
    refine measureReal_congr ?_
    filter_upwards [hν.abs_le] with x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : |x| = z := h
      exact fun h3 => absurd h2 (abs_lt.2 h3).ne
    · have h2 : ¬ |x| < z := fun h3 => h (abs_lt.1 h3)
      exact le_antisymm hx (not_lt.1 h2)
  rw [h1, probReal_compl_eq_one_sub measurableSet_Ioo, hν.real_Ioo le_rfl (by linarith) le_rfl hz,
    interiorMass]

 
theorem IsExitLaw.real_singleton (hν : IsExitLaw z ν) (hz : 0 < z) :
    ν.real {z} = atomMass z ∧ ν.real {-z} = atomMass z := by
  have h1 := hν.two_mul_real_singleton hz
  rw [hν.real_abs_eq hz] at h1
  have h2 : ν.real {z} = atomMass z := by
    rw [atomMass]
    linarith
  exact ⟨h2, (hν.real_singleton_neg hz).trans h2⟩

end CovarianceLoss.GaussianInterval
