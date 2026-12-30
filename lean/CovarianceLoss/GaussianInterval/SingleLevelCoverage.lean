import CovarianceLoss.GaussianInterval.ExitLevels
import CovarianceLoss.GaussianInterval.SingleLevel










namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {g : E → ℝ} [StandardBorelSpace E] [Nonempty E]
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) (hg : Measurable g) {z : ℝ}
  {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P] {ν : Measure ℝ}

omit [Nonempty E] in
 
theorem tendsto_localTilt_predictiveMean_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      {x | η ≤ |(urnExitRule Q₀ ha hg z).predictiveMean g n x|}) atTop (𝓝 0) := by
  have hV0 : (0 : ℝ) < Var[g; P] := by
    rw [variance_of_sq_eq_one hg hg1 hP]
    exact one_pos
  have h1 := (converges_predictiveMean_urnExitRule (P := P) Q₀ ha hg (z := z) hg1
    hP).tendsto_localTilt (fun n => (urnExitRule Q₀ ha hg z).measurable_predictiveMean hg n) hg
      (abs_le_one_of_sq_eq_one hg1) hV0 h hη
  simpa only [sub_zero] using h1

omit [Nonempty E] in
 
theorem tendsto_localTilt_variance_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      {x | η ≤ |Var[g; (urnExitRule Q₀ ha hg z).opinion n x] - 1|}) atTop (𝓝 0) := by
  refine (tendsto_localTilt_predictiveMean_urnExitRule Q₀ ha hg (z := z) hg1 hP h
    (Real.sqrt_pos.2 hη)).congr fun n => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, variance_opinion_of_sq_eq_one _ hg hg1, sub_sub_cancel_left,
    abs_neg, abs_pow, Real.sqrt_le_left (abs_nonneg _)]

omit [Nonempty E] in


theorem ae_localTilt_abs_sqrt_mul_urnExitRule_sub_le (hg1 : ∀ x, g x ^ 2 = 1) (h : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => localTilt P (score P g) n h),
      |√n * (∫ y, g y ∂((urnExitRule Q₀ ha hg z).opinion n x) - empMean g n x)| ≤
        2 * a * (√n / (a + n)) := by
  filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hx
  exact abs_sqrt_mul_urnExitRule_sub_le Q₀ ha hg hg1 hx



theorem tendsto_localTilt_wassersteinTwo_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) (hz : 0 < z) (hν : IsExitLaw z ν) (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      ε ≤ wassersteinTwo (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x) ν}) atTop
        (𝓝 0) := by
  have h1 := (tendsto_wassersteinTwo_urnExitRule Q₀ ha hg hg1 hz hν).eventually_lt_const hε
  have h2 := tendsto_measure_of_eventually h1 (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη =>
      tendsto_localTilt_predictiveMean_urnExitRule Q₀ ha hg hg1 hP h hη
  simpa only [not_lt] using h2

 
theorem tendsto_localTilt_lawQuantile_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) (hz : 0 < z) (hν : IsExitLaw z ν) (h : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      η ≤ |lawQuantile (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x) p -
        lawQuantile ν p|}) atTop (𝓝 0) := by
  have := hν.isProbabilityMeasure
  have hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n) :=
    (urnExitRule Q₀ ha hg z).isMarkovKernel_terminalLaw hg
  have h3 := tendsto_lawQuantile_of_continuousAt
    (tendsto_centredErrorLaw_urnExitRule Q₀ ha hg hg1 hz hν) hp (hν.continuousAt_lawQuantile hz hp)
  have h4 := h3.eventually (Metric.ball_mem_nhds _ hη)
  have h5 := tendsto_measure_of_eventually h4 (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη =>
      tendsto_localTilt_predictiveMean_urnExitRule Q₀ ha hg hg1 hP h hη
  refine h5.congr fun n => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, not_lt, Real.dist_eq]
  rfl



theorem tendsto_coverageProb_urnExitRule_level (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0)
    (hz : 0 < z) (hν : IsExitLaw z ν) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (h : ℝ) :
    Tendsto (fun n => coverageProb P g ((urnExitRule Q₀ ha hg z).terminalLaw g) n h α) atTop
      (𝓝 (gaussianReal 0 1 (Icc (lawQuantile ν (α / 2)) (lawQuantile ν (1 - α / 2))))) := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n) :=
    (urnExitRule Q₀ ha hg z).isMarkovKernel_terminalLaw hg
  have hr : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact tendsto_coverage_of_quantiles hr hα
    (fun η hη => tendsto_localTilt_lawQuantile_urnExitRule Q₀ ha hg hg1 hP hz hν h h1 hη)
    (fun η hη => tendsto_localTilt_lawQuantile_urnExitRule Q₀ ha hg hg1 hP hz hν h h2 hη)
    fun s t => tendsto_measure_sub_urnExitRule (P := P) Q₀ ha hg (z := z) hg1 hP h s t

end CovarianceLoss.GaussianInterval.HarmonicRule
