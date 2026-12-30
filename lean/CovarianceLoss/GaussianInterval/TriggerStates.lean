import CovarianceLoss.GaussianInterval.TriggerConsistency
import CovarianceLoss.GaussianInterval.TriggerHellinger












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal NNReal Topology

namespace ThreeState

variable (Q₀ : Measure (Fin 3)) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a)

section Visit

variable {n : ℕ} {x : Fin n → Fin 3} (hx : ∀ i, x i ≠ 2)

include hx

theorem hitCount_eq_zero : hitCount trigger x = 0 :=
  Nat.lt_one_iff.1 (hitCount_lt_one_iff.2 hx)



theorem real_lt_visitTime (k : ℕ) :
    (continuation ((rule Q₀ ha).future n) x).real
        {p | ((n + k : ℕ) : ℕ∞) < visitTime trigger n p} =
      ∏ j ∈ Finset.range k, (1 - a * Q₀.real {2} / (a + n + j)) := by
  have h := HarmonicRule.real_lt_visitTime Q₀ ha measurableSet_trigger
    (hitCount_lt_one_iff.2 hx) k
  rw [hitCount_eq_zero hx, Nat.cast_zero, add_zero] at h
  exact h

variable (hη : 0 < a * Q₀.real {2})

include hη




theorem futureLoss_eq :
    (rule Q₀ ha).futureLoss contrast n x = n * ∫ p,
      Var[contrast; (rule Q₀ ha).opinion (n + waitingTime trigger p)
        (joinedHistory x (waitingTime trigger p) p)] / (a + (n + waitingTime trigger p : ℕ) + 1)
        ∂(continuation ((rule Q₀ ha).future n) x) := by
  refine HarmonicRule.futureLoss_triggerRule Q₀ ha measurableSet_trigger (B := 1) ?_ ?_
    measurable_contrast abs_contrast_le
  · rw [hitCount_eq_zero hx]
  · rw [hitCount_eq_zero hx, Nat.cast_zero, add_zero]
    exact hη

end Visit

theorem ae_forall_ne : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), ∀ n i,
    samplePrefix n ω i ≠ 2 := by
  filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger] with ω hω n
  exact hitCount_lt_one_iff.1 ((hω n).trans_lt Nat.zero_lt_one)

 
theorem ae_tendsto_variance : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law),
    Tendsto (fun n => Var[contrast; (rule Q₀ ha).opinion n (samplePrefix n ω)]) atTop (𝓝 1) := by
  have h := HarmonicRule.ae_tendsto_variance_triggerRule (P := law) Q₀ ha measurableSet_trigger
    one_pos law_trigger measurable_contrast abs_contrast_le
  rw [variance_contrast] at h
  exact h



theorem ae_tendsto_real_visitTime :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), ∀ t : ℝ, 1 ≤ t → Tendsto (fun n : ℕ =>
      (continuation ((rule Q₀ ha).future n) (samplePrefix n ω)).real
        {p | ENNReal.ofReal (t * n) < (visitTime trigger n p : ℝ≥0∞)}) atTop
      (𝓝 (t ^ (-(a * Q₀.real {2})))) := by
  filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger] with ω hω t ht
  have h := HarmonicRule.tendsto_real_visitTime Q₀ ha measurableSet_trigger
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → Fin 3))
    (tendsto_map'_iff.2 tendsto_id) (k := 1) one_pos
    (eventually_map.2 (Eventually.of_forall hω)) ht
  rw [Nat.cast_zero, add_zero] at h
  exact tendsto_map'_iff.1 h

 
theorem tendstoInDistribution_sampling {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3) =>
      √n * ∫ y, contrast y ∂((rule Q₀ ha).opinion n (samplePrefix n ω))) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => law) ν := by
  have h := HarmonicRule.tendstoInDistribution_opinion_triggerRule (P := law) Q₀ ha
    measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le (ν := ν) (Z := Z)
    (by rwa [variance_contrast, Real.toNNReal_one])
  simp only [integral_contrast, sub_zero] at h
  exact h

theorem abs_frequency_le (j : Fin 3) (n : ℕ) (x : Fin n → Fin 3) : |frequency j n x| ≤ 1 :=
  abs_empMean_le zero_le_one (abs_indicator_le j) n x



theorem mul_integral_sq_sub_frequency (n : ℕ) :
    n * ∫ ω, ∑ j, (((rule Q₀ ha).opinion n (samplePrefix n ω)).real {j} -
        frequency j n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => law) =
      a ^ 2 * (∫ ω, ∑ j, (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => law)) * (n / (a + n) ^ 2) := by
  have h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law),
      ∑ j, (((rule Q₀ ha).opinion n (samplePrefix n ω)).real {j} -
        frequency j n (samplePrefix n ω)) ^ 2 =
      (a / (a + n)) ^ 2 * ∑ j, (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2 := by
    filter_upwards [ae_all_iff.2 fun j => ae_opinion_real Q₀ ha j] with ω hω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω j n, ← mul_pow]
    congr 1
    have h1 : a + n ≠ 0 := by positivity
    field_simp
    ring
  have key (I : ℝ) : n * ((a / (a + n)) ^ 2 * I) = a ^ 2 * I * (n / (a + n) ^ 2) := by
    rw [div_pow]
    ring
  rw [integral_congr_ae h, integral_const_mul]
  exact key _

 
theorem tendsto_mul_integral_sq_sub_frequency :
    Tendsto (fun n : ℕ => n * ∫ ω, ∑ j, (((rule Q₀ ha).opinion n (samplePrefix n ω)).real {j} -
      frequency j n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => law)) atTop
      (𝓝 0) := by
  have hle (n : ℕ) : ∫ ω, ∑ j, (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => law) ≤ 12 := by
    have h1 : ∀ ω : ℕ → Fin 3,
        ‖∑ j, (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2‖ ≤ 12 := by
      intro ω
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _), Fin.sum_univ_three]
      have h2 (j : Fin 3) : (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2 ≤ 4 := by
        have h3 := abs_le.1 (abs_frequency_le j n (samplePrefix n ω))
        have h4 : Q₀.real {j} ≤ 1 := measureReal_le_one
        have h5 : 0 ≤ Q₀.real {j} := measureReal_nonneg
        nlinarith
      linarith [h2 0, h2 1, h2 2]
    refine (Real.le_norm_self _).trans
      ((norm_integral_le_of_norm_le_const (ae_of_all _ h1)).trans ?_)
    rw [probReal_univ, mul_one]
  have h0 (n : ℕ) : 0 ≤ ∫ ω, ∑ j, (Q₀.real {j} - frequency j n (samplePrefix n ω)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => law) :=
    integral_nonneg fun ω => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_const_div_add_nat (a := a) (a ^ 2 * 12))
  · exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)
  · rw [mul_integral_sq_sub_frequency Q₀ ha n]
    have h1 : 0 < a + n := by positivity
    have h2 : (n : ℝ) / (a + n) ^ 2 ≤ 1 / (a + n) := by
      rw [div_le_div_iff₀ (by positivity) h1]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc a ^ 2 * _ * ((n : ℝ) / (a + n) ^ 2) ≤ a ^ 2 * 12 * (1 / (a + n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hle n) (sq_nonneg a)) h2 (by positivity)
            (by positivity)
      _ = a ^ 2 * 12 / (a + n) := by rw [mul_one_div]




theorem inconsistent (P : Measure (Fin 3)) [IsProbabilityMeasure P] (hP : P {2} ≠ 0)
    (hQ : Q₀.real {2} < 1) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ τ : ℕ, 0 < τ ∧ ω (τ - 1) = 2 ∧
      (∀ i < τ - 1, ω i ≠ 2) ∧ ∀ n ≥ τ,
        (rule Q₀ ha).opinion n (samplePrefix n ω) = (rule Q₀ ha).opinion τ (samplePrefix τ ω) ∧
        ((rule Q₀ ha).opinion n (samplePrefix n ω)).real {2} =
          (a * Q₀.real {2} + 1) / (a + τ)) ∧
      ¬ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => ((rule Q₀ ha).opinion n (samplePrefix n ω)).real {2}) atTop
        fun _ => P.real {2} :=
  ⟨HarmonicRule.ae_exists_freeze Q₀ ha measurableSet_trigger hP,
    HarmonicRule.not_tendstoInMeasure_triggerRule Q₀ ha measurableSet_trigger hP hQ⟩

variable (hη : 0 < a * Q₀.real {2})

include hη

 
theorem ae_tendsto_variance_visit :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n : ℕ => ∫ p,
      |Var[contrast; (rule Q₀ ha).opinion (n + waitingTime trigger p)
        (joinedHistory (samplePrefix n ω) (waitingTime trigger p) p)] - 1|
        ∂(continuation ((rule Q₀ ha).future n) (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger,
    ae_tendsto_variance Q₀ ha] with ω hω hV
  have h1 : Tendsto (fun n : ℕ => |Var[contrast; (rule Q₀ ha).opinion n (samplePrefix n ω)] - 1| +
      5 * (1 : ℝ) ^ 2 / √(a + n)) atTop (𝓝 0) := by
    have h2 := (hV.sub_const 1).abs
    rw [sub_self, abs_zero] at h2
    have h3 : Tendsto (fun n : ℕ => √(a + (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h4 := h2.add (h3.const_div_atTop (5 * (1 : ℝ) ^ 2))
    rw [add_zero] at h4
    exact h4
  refine squeeze_zero (fun n => integral_nonneg fun p => abs_nonneg _) (fun n => ?_) h1
  refine (HarmonicRule.integral_abs_variance_visit_sub_le Q₀ ha measurableSet_trigger (k := 1) ?_ ?_
    measurable_contrast abs_contrast_le 1).2
  · rw [hω n]
  · rw [hω n, Nat.cast_zero, add_zero]
    exact hη



theorem ae_tendsto_futureLoss_of_visit :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n =>
      (rule Q₀ ha).futureLoss contrast n (samplePrefix n ω)) atTop
      (𝓝 (a * Q₀.real {2} / (1 + a * Q₀.real {2}))) := by
  filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger,
    ae_tendsto_variance Q₀ ha] with ω hω hV
  have h := HarmonicRule.tendsto_futureLoss_of_visit Q₀ ha measurableSet_trigger hη (i := 0)
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → Fin 3))
    (tendsto_map'_iff.2 tendsto_id) (eventually_map.2 (Eventually.of_forall hω))
    measurable_contrast abs_contrast_le (tendsto_map'_iff.2 hV)
  rw [Nat.cast_zero, add_zero, mul_one, add_comm (a * Q₀.real trigger) 1] at h
  exact tendsto_map'_iff.1 h



theorem variance_comparison :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n : ℕ =>
        n * Var[id; (rule Q₀ ha).terminalLaw contrast n (samplePrefix n ω)]) atTop
        (𝓝 (1 / (1 + a * Q₀.real {2})))) ∧ 1 / (1 + a * Q₀.real {2}) < 1 ∧
      Tendsto (fun n : ℕ => n *
        Var[fun ω => ∫ y, contrast y ∂((rule Q₀ ha).opinion n (samplePrefix n ω));
          Measure.infinitePi fun _ : ℕ => law]) atTop (𝓝 1) := by
  refine ⟨?_, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  · have h := HarmonicRule.ae_tendsto_mul_variance_terminalLaw_triggerRule (P := law) Q₀ ha
      measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le hη
    rw [variance_contrast, mul_one, Nat.cast_one] at h
    exact h
  · have h := HarmonicRule.tendsto_mul_variance_opinion_triggerRule (P := law) Q₀ ha
      measurableSet_trigger one_pos law_trigger measurable_contrast abs_contrast_le
    rw [variance_contrast] at h
    exact h

 
theorem ae_tendstoInDistribution_clock {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}
    [IsProbabilityMeasure ν] {V : Ω → ℝ} (hV : HasLaw V (betaMeasure 1 (a * Q₀.real {2})) ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), TendstoInDistribution
      (fun (n : ℕ) (p : ℕ → Fin 3) => 1 - (n : ℝ) / (n + waitingTime trigger p : ℕ)) atTop V
      (fun n => continuation ((rule Q₀ ha).future n) (samplePrefix n ω)) ν := by
  filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger] with ω hω
  have h0 : HasLaw V (betaMeasure 1 (a * Q₀.real trigger + (0 : ℕ))) ν := by
    rw [Nat.cast_zero, add_zero]
    exact hV
  have h := HarmonicRule.tendstoInDistribution_visit Q₀ ha measurableSet_trigger hη (i := 0)
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → Fin 3))
    (tendsto_map'_iff.2 tendsto_id) (eventually_map.2 (Eventually.of_forall hω)) h0
  exact ⟨fun n => h.forall_aemeasurable ⟨n, samplePrefix n ω⟩, h.aemeasurable_limit,
    tendsto_map'_iff.1 h.tendsto⟩







theorem terminal_mixture_and_strict_undercoverage :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((rule Q₀ ha).terminalLaw contrast) n (samplePrefix n ω))
      (triggerLaw 1 (a * Q₀.real {2}) 1)) atTop (𝓝 0)) ∧
    (∀ x : ℝ, (triggerLaw 1 (a * Q₀.real {2}) 1).real (Iic x) = a * Q₀.real {2} *
      ∫ v in (0 : ℝ)..1, stdCDF (x / √v) * (1 - v) ^ (a * Q₀.real {2} - 1)) ∧
    ∀ α ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, (0 < c ∧
        (triggerLaw 1 (a * Q₀.real {2}) 1).real (Iic c) = 1 - α / 2) ∧
      (∀ c' : ℝ, (triggerLaw 1 (a * Q₀.real {2}) 1).real (Iic c') = 1 - α / 2 → c' = c) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => law) {ω | ∫ y, contrast y ∂law ∈
        equalTailed ((rule Q₀ ha).terminalLaw contrast n (samplePrefix n ω)) α}) atTop
        (𝓝 (ENNReal.ofReal (2 * stdCDF c - 1))) ∧ 2 * stdCDF c - 1 < 1 - α := by
  refine ⟨ae_tendsto_wassersteinTwo Q₀ ha hη, real_Iic_triggerLaw_one hη, fun α hα => ?_⟩
  have := isProbabilityMeasureBeta one_pos hη
  have hβ := Dirichlet.beta_open_interval 1 (a * Q₀.real {2})
  obtain ⟨c, hc, huniq⟩ := existsUnique_rootMixture_cutoff hβ hα
  exact ⟨c, hc, fun c' hc' => huniq c' ⟨rootMixture_cutoff_pos hβ hα hc', hc'⟩,
    tendsto_coverage Q₀ ha hη hα hc.2⟩

end ThreeState

section Moments

variable {η : ℝ} (hη : 0 < η)

include hη



theorem moments_triggerLaw_one :
    ∫ z, z ∂(triggerLaw 1 η 1) = 0 ∧ ∫ z, z ^ 2 ∂(triggerLaw 1 η 1) = 1 / (1 + η) ∧
      ∫ z, z ^ 4 ∂(triggerLaw 1 η 1) = 6 / ((1 + η) * (2 + η)) ∧
      3 / (1 + η) ^ 2 < ∫ z, z ^ 4 ∂(triggerLaw 1 η 1) ∧
      (∫ z, z ^ 4 ∂(triggerLaw 1 η 1)) / (∫ z, z ^ 2 ∂(triggerLaw 1 η 1)) ^ 2 =
        6 * (1 + η) / (2 + η) ∧ 3 < 6 * (1 + η) / (2 + η) := by
  have := isProbabilityMeasureBeta one_pos hη
  have h1 : ∫ z, z ∂(triggerLaw 1 η 1) = 0 := by
    have h2 : (triggerLaw 1 η 1).map (fun z => -z) = triggerLaw 1 η 1 := rootMixture_neg _ 1
    have h3 : ∫ z, z ∂((triggerLaw 1 η 1).map fun z => -z) = ∫ z, -z ∂(triggerLaw 1 η 1) :=
      integral_map (by fun_prop) (by fun_prop)
    rw [h2, integral_neg] at h3
    linarith
  have h2 : ∫ z, z ^ 2 ∂(triggerLaw 1 η 1) = 1 / (1 + η) := by
    rw [integral_sq_triggerLaw one_pos hη, NNReal.coe_one, one_mul]
  have h4 : ∫ z, z ^ 4 ∂(triggerLaw 1 η 1) = 6 / ((1 + η) * (2 + η)) := by
    rw [integral_pow_four_triggerLaw one_pos hη, NNReal.coe_one]
    have h5 : 1 + η + 1 = 2 + η := by ring
    rw [h5]
    ring
  have h5 : 3 < 6 * (1 + η) / (2 + η) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  refine ⟨h1, h2, h4, ?_, ?_, h5⟩
  · rw [h4, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [h2, h4]
    field_simp

end Moments

end CovarianceLoss.GaussianInterval
