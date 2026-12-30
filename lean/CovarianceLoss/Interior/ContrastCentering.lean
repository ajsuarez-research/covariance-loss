import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.Interior.BallTransfer
import CovarianceLoss.Interior.ContrastContinuation
import CovarianceLoss.Interior.ContrastExternal











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) (m : ℕ)

section Moments

 
noncomputable def contrastVariance (n : ℕ) (x : Fin n → Fin 3) : ℝ :=
  ∫ z, (z - ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}) ^ 2
    ∂((contrastRule ha q₀ hq₀ m).terminalLaw firstState n x)

theorem contrastVariance_nonneg (n : ℕ) (x : Fin n → Fin 3) :
    0 ≤ contrastVariance ha q₀ hq₀ m n x :=
  integral_nonneg fun _ => sq_nonneg _

theorem contrastVariance_eq (n : ℕ) (x : Fin n → Fin 3) :
    contrastVariance ha q₀ hq₀ m n x =
      ∫ y, (pathTerminal ((contrastRule ha q₀ hq₀ m).future n) firstState x y -
        ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}) ^ 2
          ∂(continuation ((contrastRule ha q₀ hq₀ m).future n) x) := by
  rw [contrastVariance, HarmonicRule.terminalLaw_apply _ (measurable_of_countable _),
    integral_map (measurable_pathTerminal_right _ (measurable_of_countable _) x).aemeasurable
      (by fun_prop)]

theorem lintegral_sq_terminalLaw_contrastRule {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 3) :
    ∫⁻ z, ENNReal.ofReal ((z - ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}) ^ 2)
        ∂((contrastRule ha q₀ hq₀ m).terminalLaw firstState n x) =
      ENNReal.ofReal (contrastVariance ha q₀ hq₀ m n x) := by
  set R := contrastRule ha q₀ hq₀ m with hR
  have hs : 0 < a + n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hf : Measurable firstState := measurable_of_countable _
  have h1 := ((R.harmonicSteps n).harmonicPath hs.le hf abs_firstState_le x).memLp_terminal
    ((R.harmonicSteps n).ae_tendsto_pathTerminal hs.le hf abs_firstState_le x) 2
  have h2 : Integrable (fun z => (z - (R.opinion n x).real {0}) ^ 2)
      (R.terminalLaw firstState n x) := by
    rw [R.terminalLaw_apply hf, integrable_map_measure (by fun_prop)
      (measurable_pathTerminal_right _ hf x).aemeasurable]
    exact (h1.sub (memLp_const _)).integrable_sq
  rw [contrastVariance, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => sq_nonneg _)]



theorem mul_contrastVariance_le (hm : 3 ≤ m) {n k : ℕ} (hn : testStart m k = n)
    (x : Fin n → Fin 3) :
    n * contrastVariance ha q₀ hq₀ m n x ≤
      n * testLength n / (a + n) ^ 2 + n / (a + refreshStop n + 1) +
        n / (a + testStop n + 1) *
          (continuation ((contrastRule ha q₀ hq₀ m).future n) x).real
            {y | ¬ TestPasses (splitShare q₀) n (joinedPath x y)} := by
  have h1 := integral_sq_pathTerminal_le ha q₀ hq₀ m hm hn x
  rw [← contrastVariance_eq] at h1
  set δ := (continuation ((contrastRule ha q₀ hq₀ m).future n) x).real
    {y | ¬ TestPasses (splitShare q₀) n (joinedPath x y)} with hδ
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hn3 : 3 ≤ n := hn ▸ three_le_testStart hm k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 {z : ℝ} (hz : (n : ℝ) ≤ z) : 1 / 4 * (a + z)⁻¹ ≤ (a + z + 1)⁻¹ := by
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (by linarith) (by linarith)
  have h3 := h2 (z := testStop n) (by exact_mod_cast le_testStop n)
  have h4 := h2 (z := refreshStop n)
    (by exact_mod_cast (le_testStop n).trans (testStop_le_refreshStop n))
  have h5 : (0 : ℝ) ≤ testLength n / (a + n) ^ 2 := by positivity
  have h6 : contrastVariance ha q₀ hq₀ m n x ≤ testLength n / (a + n) ^ 2 +
      (a + refreshStop n + 1)⁻¹ + (a + testStop n + 1)⁻¹ * δ := by
    have h7 := mul_le_mul_of_nonneg_right h3 hδ0
    linarith
  refine (mul_le_mul_of_nonneg_left h6 (by linarith)).trans_eq ?_
  ring

end Moments

section Limits

 
theorem tendsto_testLength_div :
    Tendsto (fun n : ℕ => (testLength n : ℝ) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ) + 1 / n) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (testLength n : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hn0, add_mul, one_div_mul_cancel hn0.ne', ← Real.rpow_add_one hn0.ne',
    show (-(1 / 4) : ℝ) + 1 = 3 / 4 by norm_num]
  exact h2.le

variable {m} {ω : ℕ → Fin 3} {c : ℝ}

 
theorem tendsto_measureReal_not_testPasses (hc : c < 1)
    (hω : Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 c)) :
    Tendsto (fun n => (continuation ((contrastRule ha q₀ hq₀ m).future n) (samplePrefix n ω)).real
      {y | ¬ TestPasses (splitShare q₀) n (joinedPath (samplePrefix n ω) y)}) atTop (𝓝 0) := by
  have hg : 0 < (1 - c) / 2 := by linarith
  have h1 : Tendsto (fun n : ℕ => 32 / ((1 - c) / 2) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul (32 / ((1 - c) / 2) ^ 2)
  have h2 := hω.add tendsto_testLength_div
  rw [add_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h1
  filter_upwards [eventually_gt_atTop 0,
    h2.eventually_lt_const (show c < 1 - (1 - c) / 2 by linarith)] with n hn h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine measureReal_not_testPasses_le ha q₀ hq₀ m hn _ hg ?_
  have h4 : (testLength n : ℝ) / (a + n) ≤ testLength n / n :=
    div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
  rw [contrastForecast] at h3
  linarith



theorem tendsto_mul_contrastVariance (hm : 3 ≤ m) (hc : c < 1)
    (hω : Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 c)) :
    Tendsto (fun k => (testStart m k : ℝ) *
      contrastVariance ha q₀ hq₀ m (testStart m k) (samplePrefix (testStart m k) ω))
        atTop (𝓝 0) := by
  have h1 := (tendsto_testLength_div.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).add
    (tendsto_measureReal_not_testPasses ha q₀ hq₀ hc hω)
  rw [add_zero, add_zero] at h1
  refine squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _)
    (contrastVariance_nonneg ha q₀ hq₀ m _ _)) (fun k => ?_) (h1.comp (tendsto_testStart hm))
  have h2 := mul_contrastVariance_le ha q₀ hq₀ m hm rfl (samplePrefix (testStart m k) ω)
  refine h2.trans ?_
  rw [Function.comp_apply]
  set n := testStart m k with hn
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (by have := three_le_testStart hm k; omega : 0 < testStart m k)
  have h3 : (n : ℝ) * testLength n / (a + n) ^ 2 ≤ testLength n / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have h4 : (n : ℝ) ^ 2 ≤ (a + n) ^ 2 := pow_le_pow_left₀ hn0.le (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (testLength n))]
  have h4 : (n : ℝ) / (a + refreshStop n + 1) ≤ 1 / n := by
    have h5 : (n : ℝ) ^ 2 ≤ refreshStop n := by
      exact_mod_cast Nat.le_add_left (n ^ 2) (testStop n)
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have h5 : (n : ℝ) / (a + testStop n + 1) ≤ 1 := by
    have h6 : (n : ℝ) ≤ testStop n := by exact_mod_cast le_testStop n
    rw [div_le_one₀ (by positivity)]
    linarith
  exact add_le_add (add_le_add h3 h4) (mul_le_of_le_one_left measureReal_nonneg h5)



theorem tendsto_futureLoss_contrastRule (hm : 3 ≤ m) (hc : c < 1)
    (hω : Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 c)) :
    Tendsto (fun k => (contrastRule ha q₀ hq₀ m).futureLoss firstState (testStart m k)
      (samplePrefix (testStart m k) ω)) atTop (𝓝 (c * (1 - c))) := by
  have hf : Measurable firstState := measurable_of_countable _
  have h1 {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 3) :
      (contrastRule ha q₀ hq₀ m).futureLoss firstState n x = n / (a + n + 1) *
        (((contrastRule ha q₀ hq₀ m).opinion n x).real {0} *
          (1 - ((contrastRule ha q₀ hq₀ m).opinion n x).real {0})) -
            n * contrastVariance ha q₀ hq₀ m n x := by
    set R := contrastRule ha q₀ hq₀ m with hR
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < a + n := by linarith
    have h2 := ((R.harmonicSteps n).terminalBounds hs hf abs_firstState_le x (n := n)
      (by linarith)).variance_identity
    rw [integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop),
      integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop),
      (R.harmonicSteps n).integral_pathTerminal hs.le hf abs_firstState_le x, R.future_zero,
      integral_firstState, variance_firstState] at h2
    simp only [mul_pow, Real.sq_sqrt hn0.le] at h2
    rw [integral_const_mul, ← contrastVariance_eq] at h2
    rw [HarmonicRule.futureLoss, h2]
    ring
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (a + n + 1)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 - (a + 1) / (a + 1 + n)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := a + 1)).div_atTop
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    have : a + 1 + (n : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  have h3 := ((h2.mul (hω.mul (hω.const_sub 1))).comp (tendsto_testStart hm)).sub
    (tendsto_mul_contrastVariance ha q₀ hq₀ hm hc hω)
  rw [one_mul, sub_zero] at h3
  refine h3.congr fun k => ?_
  have hk : 0 < testStart m k := by
    have := three_le_testStart hm k
    omega
  rw [h1 hk]
  rfl

end Limits

section Coverage

variable (p : Measure (Fin 3)) [IsProbabilityMeasure p]
  (hp : 0 < p.real {1} + p.real {2}) (hne : splitShare p ≠ splitShare q₀) (hm : 3 ≤ m)
include hp hne hm



theorem tendsto_equalTailed_contrastRule (hp0 : 0 < p.real {0}) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => p).real {ω | p.real {0} ∈
      equalTailed ((contrastRule ha q₀ hq₀ m).terminalLaw firstState (testStart m k)
        (samplePrefix (testStart m k) ω)) α}) atTop (𝓝 0) := by
  set S := Measure.infinitePi fun _ : ℕ => p with hS
  set R := contrastRule ha q₀ hq₀ m with hR
  have hf : Measurable firstState := measurable_of_countable _
  have hp1 : p.real {0} < 1 := by
    have := measureReal_three p
    linarith
  have hv : (p.real {0} * (1 - p.real {0})).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact mul_pos hp0 (by linarith)
  set γ := gaussianReal 0 (p.real {0} * (1 - p.real {0})).toNNReal with hγ
  have hγ1 : ∫ x, x ∂γ = 0 := integral_id_gaussianReal
  have hγ0 : γ ≠ Measure.dirac 0 := by
    intro h
    have h1 := nullSingletonClass_gaussianReal (μ := 0) hv
    have h2 : γ {0} = 0 := measure_singleton _
    rw [h, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h2
    exact one_ne_zero h2
  have hZ := tendstoInDistribution_contrastForecast ha q₀ hq₀ m p hp hne hm (HasLaw.id (μ := γ))
  have hZ' : TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Fin 3) => √(testStart m k : ℝ) *
      (contrastForecast ha q₀ hq₀ m (testStart m k) ω - p.real {0})) atTop id (fun _ => S) γ :=
    ⟨fun k => hZ.forall_aemeasurable _, hZ.aemeasurable_limit,
      hZ.tendsto.comp (tendsto_testStart hm)⟩
  have hρ : TendstoInMeasure S (fun (k : ℕ) (ω : ℕ → Fin 3) => √(2 * (testStart m k *
      contrastVariance ha q₀ hq₀ m (testStart m k) (samplePrefix (testStart m k) ω)) / α))
        atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => ?_) ?_
    · exact ((measurable_of_countable fun x : Fin (testStart m k) → Fin 3 => √(2 *
        (testStart m k * contrastVariance ha q₀ hq₀ m (testStart m k) x) / α)).comp
          (measurable_samplePrefix _)).aestronglyMeasurable
    · filter_upwards [ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm] with ω hω
      have h4 := ((tendsto_mul_contrastVariance ha q₀ hq₀ hm hp1 hω).const_mul 2).div_const α
      rw [mul_zero, zero_div] at h4
      have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
      rwa [Real.sqrt_zero] at h5
  have h4 := tendsto_measure_norm_le_radius hγ1 hγ0 hZ' hρ
  rw [normCDF_zero hγ1 hγ0] at h4
  refine squeeze_zero (fun k => measureReal_nonneg)
    (fun k => measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h4
  have hk : 0 < testStart m k := by
    have := three_le_testStart hm k
    omega
  have h6 : IsProbabilityMeasure (R.terminalLaw firstState (testStart m k)
      (samplePrefix (testStart m k) ω)) :=
    (R.isMarkovKernel_terminalLaw hf _).isProbabilityMeasure _
  have h5 := abs_sub_le_of_mem_equalTailed hα (contrastVariance_nonneg ha q₀ hq₀ m _ _)
    (lintegral_sq_terminalLaw_contrastRule ha q₀ hq₀ m hk (samplePrefix (testStart m k) ω)).le hω
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  ring















theorem contrast_centering_without_tightness (hp0 : 0 < p.real {0}) :
    ((∫⁻ ω, refreshCount (splitShare q₀) m ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => p)) < ∞ ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p), ∀ n : ℕ, 0 < n →
        |contrastForecast ha q₀ hq₀ m n ω - empiricalMean firstState n (samplePrefix n ω)| ≤
          (a + (refreshCount (splitShare q₀) m ω).toReal) / (a + n)) ∧
    (Tendsto (fun n : ℕ => n * ∫ ω, (contrastForecast ha q₀ hq₀ m n ω -
        empiricalMean firstState n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => p))
          atTop (𝓝 0) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
        Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 (p.real {0}))) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3) =>
        √n * (contrastForecast ha q₀ hq₀ m n ω - p.real {0})) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => p)
            (gaussianReal 0 (p.real {0} * (1 - p.real {0})).toNNReal)) ∧
    ((∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
        Tendsto (fun n => ((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1}) atTop
          (𝓝 ((1 - p.real {0}) * splitShare q₀))) ∧
      (1 - p.real {0}) * splitShare q₀ ≠ p.real {1} ∧
      ¬ BoundedInProbability p
        fun n x => √n * ‖(contrastRule ha q₀ hq₀ m).stateVec n x - massVec p‖) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p), Tendsto (fun k => (testStart m k : ℝ) *
        contrastVariance ha q₀ hq₀ m (testStart m k) (samplePrefix (testStart m k) ω))
          atTop (𝓝 0)) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => p).real
        {ω | p.real {0} ∈ equalTailed ((contrastRule ha q₀ hq₀ m).terminalLaw firstState
          (testStart m k) (samplePrefix (testStart m k) ω)) α}) atTop (𝓝 0) := by
  have hp1 : p.real {0} < 1 := by
    have := measureReal_three p
    linarith
  have hδ := integral_splitScore_ne_zero q₀ p hp hne
  refine ⟨⟨lintegral_refreshCount_sq_lt_top p hm (splitShare_mem q₀) hδ, ?_⟩,
    ⟨tendsto_mul_integral_sq_centering ha q₀ hq₀ m p hp hne hm,
      ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm,
      tendstoInDistribution_contrastForecast ha q₀ hq₀ m p hp hne hm HasLaw.id⟩,
    ⟨ae_tendsto_two ha q₀ hq₀ m p hp hne hm, limit_two_ne q₀ p hp hne,
      not_boundedInProbability_contrastRule ha q₀ hq₀ m p hp hne hm⟩, ?_,
    fun α hα => tendsto_equalTailed_contrastRule ha q₀ hq₀ m p hp hne hm hp0 hα⟩
  · filter_upwards [ae_refreshCount_lt_top p hm (splitShare_mem q₀) hδ] with ω hω n hn
    exact abs_centering_le_toReal ha q₀ hq₀ m hm hn hω
  · filter_upwards [ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm] with ω hω
    exact tendsto_mul_contrastVariance ha q₀ hq₀ hm hp1 hω






theorem contrast_calibration_fails (ha0 : 0 < a) (hp0 : 0 < p.real {0}) :
    ConvergesInProbability p (fun n x => √n * (∫ y, firstState y
      ∂((contrastRule ha q₀ hq₀ m).opinion n x) - empMean firstState n x)) 0 ∧
    ¬ ConvergesInProbability p ((contrastRule ha q₀ hq₀ m).futureLoss firstState) 0 ∧
    ¬ (VanishesInProbability p fun n x =>
      wassersteinTwo (centredErrorLaw ((contrastRule ha q₀ hq₀ m).terminalLaw firstState) n x)
        (gaussianReal 0 Var[firstState; p].toNNReal)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ¬ Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => p)
      {ω | ∫ y, firstState y ∂p ∈ equalTailed
        ((contrastRule ha q₀ hq₀ m).terminalLaw firstState n (samplePrefix n ω)) α}) atTop
          (𝓝 (ENNReal.ofReal (1 - α))) := by
  set S := Measure.infinitePi fun _ : ℕ => p with hS
  set R := contrastRule ha q₀ hq₀ m with hR
  have hf : Measurable firstState := measurable_of_countable _
  have hp1 : p.real {0} < 1 := by
    have := measureReal_three p
    linarith
  have hae := ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm
  have hm' {n : ℕ} (X : (Fin n → Fin 3) → ℝ) :
      AEStronglyMeasurable (fun ω : ℕ → Fin 3 => X (samplePrefix n ω)) S :=
    ((measurable_of_countable X).comp (measurable_samplePrefix n)).aestronglyMeasurable
  have hΩ : ¬ ConvergesInProbability p (R.futureLoss firstState) 0 := by
    intro h
    rw [convergesInProbability_iff] at h
    have h1 := tendstoInMeasure_comp h (tendsto_testStart hm)
    have h2 : TendstoInMeasure S (fun k ω => R.futureLoss firstState (testStart m k)
        (samplePrefix (testStart m k) ω)) atTop fun _ => p.real {0} * (1 - p.real {0}) :=
      tendstoInMeasure_of_tendsto_ae (fun k => hm' _) (hae.mono fun ω hω =>
        tendsto_futureLoss_contrastRule ha q₀ hq₀ hm hp1 hω)
    obtain ⟨ω, hω⟩ := (tendstoInMeasure_ae_unique h1 h2).exists
    exact (mul_pos hp0 (sub_pos.2 hp1)).ne hω
  refine ⟨?_, hΩ, ?_, fun α hα h => ?_⟩
  · rw [convergesInProbability_iff]
    refine tendstoInMeasure_of_tendsto_ae (fun n => hm' (n := n) fun x =>
      √n * (∫ y, firstState y ∂(R.opinion n x) - empMean firstState n x)) ?_
    filter_upwards [ae_tendsto_sqrt_mul_centering ha q₀ hq₀ m p hp hne hm] with ω hω
    simpa only [integral_firstState, ← empiricalMean_real, contrastForecast] using hω
  · have hV : ConvergesInProbability p (fun n x => Var[firstState; R.opinion n x])
        Var[firstState; p] := by
      rw [convergesInProbability_iff]
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => hm' (n := n) fun x => Var[firstState; R.opinion n x]) (hae.mono fun ω hω => ?_)
      simp only [variance_firstState]
      exact hω.mul (hω.const_sub 1)
    exact mt (R.futureLoss_vanishes_iff ha0 hf abs_firstState_le hV).2 hΩ
  · have h1 := tendsto_equalTailed_contrastRule ha q₀ hq₀ m p hp hne hm hp0 hα
    have h2 := (ENNReal.tendsto_toReal_zero_iff fun k => measure_ne_top S _).1 h1
    rw [integral_firstState] at h
    have h3 := tendsto_nhds_unique (h.comp (tendsto_testStart hm)) h2
    rw [ENNReal.ofReal_eq_zero] at h3
    linarith [hα.2]

end Coverage

end CovarianceLoss.Interior
