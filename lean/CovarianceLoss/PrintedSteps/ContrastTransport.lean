import CovarianceLoss.Interior.ContrastCentering
import CovarianceLoss.PrintedSteps.MidpointTransport











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Interior
open scoped ENNReal NNReal Topology

section Line

 
theorem wassersteinTwo_dirac_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    wassersteinTwo ν (Measure.dirac 0) = (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
  rw [wassersteinTwo, quadraticTransportSq_dirac]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [edist_sq_eq_ofReal, sub_zero, Real.norm_eq_abs, sq_abs]

 
theorem wassersteinTwo_gaussian_dirac_zero (v : ℝ≥0) :
    wassersteinTwo (gaussianReal 0 v) (Measure.dirac 0) = ENNReal.ofReal √v := by
  rw [wassersteinTwo_dirac_zero, lintegral_sq_gaussianReal, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg v) (by norm_num), Real.sqrt_eq_rpow]



theorem tendsto_wassersteinTwo_gaussian_of_collapse {ι : Type*} {l : Filter ι} {L : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (L i)]
    (h : Tendsto (fun i => wassersteinTwo (L i) (Measure.dirac 0)) l (𝓝 0)) (v : ℝ≥0) :
    Tendsto (fun i => wassersteinTwo (L i) (gaussianReal 0 v)) l (𝓝 (ENNReal.ofReal √v)) := by
  have h1 : wassersteinTwo (Measure.dirac 0) (gaussianReal 0 v) = ENNReal.ofReal √v :=
    (wassersteinTwo_comm _ _).trans (wassersteinTwo_gaussian_dirac_zero v)
  have h2 : Tendsto (fun i => ENNReal.ofReal √v - wassersteinTwo (L i) (Measure.dirac 0)) l
      (𝓝 (ENNReal.ofReal √v)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal √v)) h
      (Or.inl ENNReal.ofReal_ne_top)
  have h3 : Tendsto (fun i => wassersteinTwo (L i) (Measure.dirac 0) + ENNReal.ofReal √v) l
      (𝓝 (ENNReal.ofReal √v)) := by
    simpa using h.add (tendsto_const_nhds (x := ENNReal.ofReal √v))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h3 (fun i => ?_) fun i => ?_
  · refine tsub_le_iff_left.2 ?_
    have h4 := wassersteinTwo_triangle (Measure.dirac 0) (L i) (gaussianReal 0 v)
    rwa [h1, wassersteinTwo_comm (Measure.dirac 0) (L i)] at h4
  · have h4 := wassersteinTwo_triangle (L i) (Measure.dirac 0) (gaussianReal 0 v)
    rwa [h1] at h4

end Line

section Contrast

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) {m : ℕ}

 
theorem integral_terminalLaw_contrastRule (n : ℕ) (x : Fin n → Fin 3) :
    ∫ z, z ∂((contrastRule ha q₀ hq₀ m).terminalLaw firstState n x) =
      ((contrastRule ha q₀ hq₀ m).opinion n x).real {0} := by
  set R := contrastRule ha q₀ hq₀ m
  have hf : Measurable firstState := measurable_of_countable _
  have hs : 0 ≤ a + n := by positivity
  rw [R.terminalLaw_apply hf,
    integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop),
    (R.harmonicSteps n).integral_pathTerminal hs hf abs_firstState_le x, R.future_zero,
    integral_firstState]

 
theorem lintegral_sq_centredErrorLaw_contrastRule {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 3) :
    ∫⁻ z, ENNReal.ofReal (z ^ 2)
        ∂(centredErrorLaw ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) n x) =
      ENNReal.ofReal (n * contrastVariance ha q₀ hq₀ m n x) := by
  rw [centredErrorLaw, lintegral_map (by fun_prop) (by fun_prop),
    integral_terminalLaw_contrastRule]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sq_terminalLaw_contrastRule ha q₀ hq₀ m hn x]




theorem tendsto_wassersteinTwo_contrastRule {ω : ℕ → Fin 3} {c : ℝ} (hm : 3 ≤ m) (hc : c < 1)
    (hω : Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 c)) :
    Tendsto (fun k => wassersteinTwo (centredErrorLaw
        ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
          (samplePrefix (testStart m k) ω)) (Measure.dirac 0)) atTop (𝓝 0) ∧
      Tendsto (fun k => wassersteinTwo (centredErrorLaw
        ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
          (samplePrefix (testStart m k) ω)) (gaussianReal 0 (c * (1 - c)).toNNReal)) atTop
            (𝓝 (ENNReal.ofReal √(c * (1 - c)))) := by
  have hK := (contrastRule ha q₀ hq₀ m).isMarkovKernel_terminalLaw (f := firstState)
    (measurable_of_countable _)
  have hprob (k : ℕ) : IsProbabilityMeasure (centredErrorLaw
      ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
        (samplePrefix (testStart m k) ω)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 : Tendsto (fun k => wassersteinTwo (centredErrorLaw
      ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
        (samplePrefix (testStart m k) ω)) (Measure.dirac 0)) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal (tendsto_mul_contrastVariance ha q₀ hq₀ hm hc hω)
    rw [ENNReal.ofReal_zero] at h2
    have h3 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
    refine h3.congr fun k => ?_
    have hk : 0 < testStart m k := by
      have := three_le_testStart hm k
      omega
    rw [wassersteinTwo_dirac_zero, lintegral_sq_centredErrorLaw_contrastRule ha q₀ hq₀ hk]
    rfl
  refine ⟨h1, ?_⟩
  have h2 := tendsto_wassersteinTwo_gaussian_of_collapse h1 (c * (1 - c)).toNNReal
  have h3 : √((c * (1 - c)).toNNReal : ℝ) = √(c * (1 - c)) := by
    rw [Real.coe_toNNReal']
    rcases le_total 0 (c * (1 - c)) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  rwa [h3] at h2

variable (p : Measure (Fin 3)) [IsProbabilityMeasure p]
  (hp : 0 < p.real {1} + p.real {2}) (hne : splitShare p ≠ splitShare q₀) (hm : 3 ≤ m)
include hp hne hm

 
theorem ae_tendsto_wassersteinTwo_contrastRule (hp0 : 0 < p.real {0}) :
    0 < √(p.real {0} * (1 - p.real {0})) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
        Tendsto (fun k => wassersteinTwo (centredErrorLaw
          ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
            (samplePrefix (testStart m k) ω)) (Measure.dirac 0)) atTop (𝓝 0) ∧
        Tendsto (fun k => wassersteinTwo (centredErrorLaw
          ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) (testStart m k)
            (samplePrefix (testStart m k) ω))
              (gaussianReal 0 (p.real {0} * (1 - p.real {0})).toNNReal)) atTop
                (𝓝 (ENNReal.ofReal √(p.real {0} * (1 - p.real {0})))) := by
  have hp1 : p.real {0} < 1 := by
    have := measureReal_three p
    linarith
  refine ⟨Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1)), ?_⟩
  filter_upwards [ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm] with ω hω
  exact tendsto_wassersteinTwo_contrastRule ha q₀ hq₀ hm hp1 hω

end Contrast

end CovarianceLoss.PrintedSteps
