import CovarianceLoss.GaussianInterval.TriggerCoverage












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

section BetaOne

 
theorem integral_betaMeasure_one {η : ℝ} (hη : 0 < η) (g : ℝ → ℝ) :
    ∫ v, g v ∂(betaMeasure 1 η) = η * ∫ v in (0 : ℝ)..1, g v * (1 - v) ^ (η - 1) := by
  have hm : Measurable (betaPDF 1 η) := (measurable_betaPDFReal 1 η).ennreal_ofReal
  have hb : beta 1 η = η⁻¹ := by
    rw [beta, Real.Gamma_one, add_comm, Real.Gamma_add_one hη.ne', one_mul]
    have h := (Real.Gamma_pos_of_pos hη).ne'
    field_simp
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change (ENNReal.ofReal (betaPDFReal 1 η v)).toReal • g v = _
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hv, ENNReal.toReal_ofReal (betaPDFReal_pos hv.1 hv.2 one_pos hη).le,
      betaPDFReal, ite_eq_left (show 0 < v ∧ v < 1 from hv), hb, smul_eq_mul, sub_self,
      Real.rpow_zero]
    simp only [one_div, inv_inv, mul_one]
    ring
  · rw [indicator_of_notMem hv, betaPDFReal, ite_eq_right (show ¬(0 < v ∧ v < 1) from hv),
      ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]



theorem real_Iic_triggerLaw_one {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (triggerLaw 1 η 1).real (Iic x) =
      η * ∫ v in (0 : ℝ)..1, stdCDF (x / √v) * (1 - v) ^ (η - 1) := by
  have := isProbabilityMeasureBeta one_pos hη
  have hβ : ∀ᵐ u ∂(betaMeasure 1 η), (0 : ℝ) < u :=
    (Dirichlet.beta_open_interval 1 η).mono fun _ h => h.1
  have hm : Measurable fun u : ℝ => gaussianReal 0 1 (Iic (x / √u)) := by
    have h1 : Measurable fun y : ℝ => gaussianReal 0 1 (Iic y) :=
      Monotone.measurable fun _ _ h => measure_mono (Iic_subset_Iic.2 h)
    exact h1.comp (by fun_prop)
  rw [← integral_betaMeasure_one hη fun v => stdCDF (x / √v), measureReal_def, triggerLaw,
    rootMixture_Iic _ hβ,
    ← integral_toReal hm.aemeasurable (ae_of_all _ fun u => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [stdCDF, cdf_eq_real, measureReal_def]

end BetaOne

namespace ThreeState

 
def trigger : Set (Fin 3) := {2}

instance : DecidablePred (· ∈ trigger) := fun x => decidable_of_iff (x = 2) Iff.rfl

theorem measurableSet_trigger : MeasurableSet trigger := measurableSet_singleton 2

 
def contrast : Fin 3 → ℝ := ![1, -1, 0]

theorem measurable_contrast : Measurable contrast := measurable_of_finite _

theorem abs_contrast_le (x : Fin 3) : |contrast x| ≤ 1 := by
  fin_cases x <;> simp [contrast]

 
noncomputable def law : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure law := ⟨by
  rw [law, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩

theorem law_trigger : law trigger = 0 := by
  rw [law, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_trigger, Measure.dirac_apply' _ measurableSet_trigger]
  simp [trigger]

theorem integral_law (g : Fin 3 → ℝ) : ∫ x, g x ∂law = (g 0 + g 1) / 2 := by
  rw [law, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
    (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

theorem integral_contrast : ∫ x, contrast x ∂law = 0 := by
  rw [integral_law]
  simp [contrast]

 
theorem variance_contrast : Var[contrast; law] = 1 := by
  rw [variance_eq_integral measurable_contrast.aemeasurable, integral_contrast, integral_law]
  simp [contrast]

variable (Q₀ : Measure (Fin 3)) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a)



noncomputable def rule : HarmonicRule (Fin 3) a :=
  HarmonicRule.triggerRule Q₀ ha measurableSet_trigger 1

theorem hitCount_lt_one_iff {n : ℕ} {x : Fin n → Fin 3} :
    hitCount trigger x < 1 ↔ ∀ i, x i ≠ 2 := by
  rw [Nat.lt_one_iff, hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i => h (Finset.mem_univ i), fun h i _ => h i⟩

 
theorem rule_smoothing_of_forall_ne {n : ℕ} {x : Fin n → Fin 3} (h : ∀ i, x i ≠ 2) (y : Fin 3) :
    (rule Q₀ ha).smoothing n (x, y) = Measure.dirac y :=
  HarmonicRule.triggerRule_smoothing_of_lt Q₀ ha measurableSet_trigger (hitCount_lt_one_iff.2 h) y

 
theorem rule_smoothing_of_exists_eq {n : ℕ} {x : Fin n → Fin 3} (h : ∃ i, x i = 2) (y : Fin 3) :
    (rule Q₀ ha).smoothing n (x, y) = (rule Q₀ ha).opinion n x := by
  refine HarmonicRule.triggerRule_smoothing_of_le Q₀ ha measurableSet_trigger ?_ y
  by_contra h1
  obtain ⟨i, hi⟩ := h
  exact hitCount_lt_one_iff.1 (not_le.1 h1) i hi

 
theorem rule_opinion_real {n : ℕ} {x : Fin n → Fin 3} (h : ∀ i, x i ≠ 2) (y : Fin 3) :
    ((rule Q₀ ha).opinion n x).real {y} =
      (a * Q₀.real {y} + (Finset.univ.filter fun i => x i = y).card) / (a + n) := by
  classical
  rw [rule, HarmonicRule.triggerRule_opinion_of_lt Q₀ ha measurableSet_trigger
    (hitCount_lt_one_iff.2 h), HarmonicRule.polyaRule_real Q₀ ha (measurableSet_singleton y)]
  congr 3

variable (hη : 0 < a * Q₀.real {2})

include hη



theorem ae_tendsto_wassersteinTwo :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((rule Q₀ ha).terminalLaw contrast) n (samplePrefix n ω))
      (triggerLaw 1 (a * Q₀.real {2}) 1)) atTop (𝓝 0) := by
  have h := HarmonicRule.ae_tendsto_wassersteinTwo_triggerRule (P := law) Q₀ ha
    measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le hη
  rw [variance_contrast, Real.toNNReal_one, Nat.cast_one] at h
  exact h



theorem ae_tendsto_futureLoss :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n =>
      (rule Q₀ ha).futureLoss contrast n (samplePrefix n ω)) atTop
      (𝓝 (a * Q₀.real {2} / (1 + a * Q₀.real {2}))) := by
  have h := HarmonicRule.ae_tendsto_futureLoss_triggerRule (P := law) Q₀ ha
    measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le hη
  rw [variance_contrast, mul_one, Nat.cast_one] at h
  exact h




theorem tendsto_coverage {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hc : (triggerLaw 1 (a * Q₀.real {2}) 1).real (Iic c) = 1 - α / 2) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => law) {ω | ∫ y, contrast y ∂law ∈
      equalTailed ((rule Q₀ ha).terminalLaw contrast n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (2 * stdCDF c - 1))) ∧ 2 * stdCDF c - 1 < 1 - α := by
  refine HarmonicRule.tendsto_coverage_triggerRule (P := law) Q₀ ha
    measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le hη
    (by rw [variance_contrast]; exact one_pos) hα ?_
  rw [Nat.cast_one]
  exact hc

end ThreeState

end CovarianceLoss.GaussianInterval
