import CovarianceLoss.GaussianInterval.ExitForm
import CovarianceLoss.GaussianInterval.OddReflection
import CovarianceLoss.GaussianInterval.StoppedBrownian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction Real Interval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

section Bridge

 
def bridge (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - t * B 1 ω

 
theorem IsNormalizedBrownian.indepFun_bridge (hB : IsNormalizedBrownian B P) :
    IndepFun (fun ω (t : Iic (1 : ℝ≥0)) => bridge B t ω) (fun ω => B 1 ω) P := by
  have := hB.isProbabilityMeasure
  have hG := hB.isPreBrownian.isGaussianProcess
  have hm (t : ℝ≥0) : AEMeasurable (B t) P := (hB.measurable t).aemeasurable
  have h1 : IndepFun (fun ω (t : Iic (1 : ℝ≥0)) => bridge B t ω)
      (fun ω (_ : Unit) => B 1 ω) P := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun t : Iic (1 : ℝ≥0) =>
      bridge B t) (Y := fun _ : Unit => B 1) ?_ (fun t => ?_) (fun _ => hm 1) ?_
    · refine hG.of_isGaussianProcess ?_
      rintro (⟨t, ht⟩ | t)
      · exact ⟨{t, 1},
          { toFun x := x ⟨t, by simp⟩ - t * x ⟨1, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }, by simp [bridge]⟩
      · exact ⟨{1},
          { toFun x := x ⟨1, by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp }, by simp⟩
    · exact (hm t).sub ((hm 1).const_mul _)
    · rintro ⟨t, ht⟩ -
      have h2 := (hG.hasGaussianLaw_eval t).memLp_two
      have h3 := (hG.hasGaussianLaw_eval 1).memLp_two
      change cov[fun ω => B t ω - t * B 1 ω, B 1; P] = 0
      rw [covariance_fun_sub_left h2 (h3.const_mul _) h3, covariance_const_mul_left,
        hB.isPreBrownian.covariance_eval, hB.isPreBrownian.covariance_eval, min_self,
        min_eq_left (mem_Iic.1 ht)]
      simp
  exact h1.comp measurable_id (measurable_pi_apply ())

 
def tube (B : ℝ≥0 → Ω → ℝ) (δ : ℝ) : Set Ω :=
  {ω | ∀ t : Iic (1 : ℝ≥0), |bridge B t ω| ≤ δ}

theorem IsNormalizedBrownian.tube_eq (hB : IsNormalizedBrownian B P) (δ : ℝ) :
    tube B δ = (fun ω (t : Iic (1 : ℝ≥0)) => bridge B t ω) ⁻¹'
      {f | ∀ k, |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} := by
  ext ω
  constructor
  · exact fun h k => h _
  · intro h
    have h1 : Continuous fun t : Iic (1 : ℝ≥0) => |bridge B t ω| :=
      (((hB.continuous ω).comp continuous_subtypeVal).sub
        ((NNReal.continuous_coe.comp continuous_subtypeVal).mul continuous_const)).abs
    intro t
    exact (TopologicalSpace.denseRange_denseSeq (Iic (1 : ℝ≥0))).induction_on
      (p := fun t => |bridge B t ω| ≤ δ) t (isClosed_le h1 continuous_const) h

theorem measurableSet_tubePaths (δ : ℝ) : MeasurableSet
    {f : Iic (1 : ℝ≥0) → ℝ | ∀ k, |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} := by
  have h1 : {f : Iic (1 : ℝ≥0) → ℝ |
      ∀ k, |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} =
      ⋂ k, {f | |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} := by
    ext f
    simp
  rw [h1]
  exact MeasurableSet.iInter fun k => measurableSet_le
    (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

theorem IsNormalizedBrownian.measurable_bridge (hB : IsNormalizedBrownian B P) :
    Measurable fun ω (t : Iic (1 : ℝ≥0)) => bridge B t ω :=
  Measurable.of_eval fun t => (hB.measurable t).sub ((hB.measurable 1).const_mul _)

theorem IsNormalizedBrownian.measurableSet_tube (hB : IsNormalizedBrownian B P) (δ : ℝ) :
    MeasurableSet (tube B δ) := by
  rw [hB.tube_eq]
  exact hB.measurable_bridge (measurableSet_tubePaths δ)



theorem IsNormalizedBrownian.real_survive_pos (hB : IsNormalizedBrownian B P) {ε : ℝ}
    (hε : 0 < ε) : 0 < P.real {ω | ∀ u ≤ 1, |B u ω| < ε} := by
  have := hB.isProbabilityMeasure
  by_contra h0
  have h1 : P {ω | ∀ u ≤ 1, |B u ω| < ε} = 0 :=
    (measureReal_eq_zero_iff).1 (le_antisymm (not_lt.1 h0) measureReal_nonneg)
  have h2 := hB.integral_expMart_stop hε (π / (2 * ε))
  have hi : Integrable (fun ω => expMart (π / (2 * ε)) (stopTime ε fun t => B t ω)
      (stopValue ε fun t => B t ω)) P := by
    by_contra h4
    rw [integral_undef h4] at h2
    exact zero_ne_one h2
  have h5 := Complex.reCLM.integral_comp_comm hi
  rw [h2] at h5
  have h6 : ∀ᵐ ω ∂P, Complex.reCLM (expMart (π / (2 * ε)) (stopTime ε fun t => B t ω)
      (stopValue ε fun t => B t ω)) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
    have h7 : ∃ u ≤ 1, ε ≤ |B u ω| := by
      by_contra h8
      push Not at h8
      exact hω h8
    have h8 := abs_stopValue_eq hε (hB.continuous ω) (hB.zero ω) h7
    rw [expMart, Complex.exp_add, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    have h9 : Real.cos (π / (2 * ε) * stopValue ε fun t => B t ω) = 0 := by
      rw [← Real.cos_abs, abs_mul, h8, abs_of_pos (by positivity)]
      rw [show π / (2 * ε) * ε = π / 2 by field_simp]
      exact Real.cos_pi_div_two
    rw [h9, mul_zero]
  rw [integral_congr_ae h6] at h5
  simp at h5

 
theorem IsNormalizedBrownian.real_tube_pos (hB : IsNormalizedBrownian B P) {δ : ℝ} (hδ : 0 < δ) :
    0 < P.real (tube B δ) := by
  have := hB.isProbabilityMeasure
  refine (hB.real_survive_pos (half_pos hδ)).trans_le (measureReal_mono fun ω hω t => ?_)
  have h1 : |(t : ℝ) * B 1 ω| ≤ |B 1 ω| := by
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast t.2
  have h2 := hω t t.2
  have h3 := hω 1 le_rfl
  rw [bridge]
  exact (abs_sub _ _).trans (by linarith)

 
theorem survive_of_tube {ω : Ω} {δ x : ℝ} (h : ω ∈ tube B δ) (hx : |B 1 ω - x| < δ)
    (hδ : 2 * δ + |x| ≤ z) (u : ℝ≥0) (hu : u ≤ 1) : |B u ω| < z := by
  have h1 := h ⟨u, hu⟩
  have h2 : B u ω = bridge B u ω + u * B 1 ω := by rw [bridge]; ring
  have h3 : |(u : ℝ) * B 1 ω| ≤ |B 1 ω| := by
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hu
  have h4 : |B 1 ω| < δ + |x| := by
    have h5 := abs_add_le (B 1 ω - x) x
    rw [sub_add_cancel] at h5
    linarith
  rw [h2]
  exact (abs_add_le _ _).trans_lt (by linarith)



theorem IsNormalizedBrownian.real_tube_mul_le (hB : IsNormalizedBrownian B P) {δ x : ℝ}
    (hδ : 2 * δ + |x| ≤ z) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ y, 0 ≤ ψ y) {C : ℝ}
    (hψC : ∀ y, ψ y ≤ C) (hψx : ∀ y, δ ≤ |y - x| → ψ y = 0) :
    P.real (tube B δ) * ∫ y, ψ y ∂(gaussianReal 0 1) ≤
      ∫ ω in {ω | ∀ u ≤ 1, |B u ω| < z}, ψ (B 1 ω) ∂P := by
  have := hB.isProbabilityMeasure
  have hS := hB.measurableSet_survive z
  have hT := hB.measurableSet_tube δ
  have hi : Integrable (fun ω => ψ (B 1 ω)) P :=
    Integrable.of_bound (hψ.measurable.comp (hB.measurable 1)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψC _)
  have h1 : ∫ ω in tube B δ, ψ (B 1 ω) ∂P =
      P.real (tube B δ) * ∫ y, ψ y ∂(gaussianReal 0 1) := by
    have h2 := (hB.indepFun_bridge.comp (φ := Set.indicator {f : Iic (1 : ℝ≥0) → ℝ |
      ∀ k, |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} fun _ => (1 : ℝ)) (ψ := ψ)
      (measurable_const.indicator (measurableSet_tubePaths δ))
      hψ.measurable).integral_fun_mul_eq_mul_integral
        ((measurable_const.indicator (measurableSet_tubePaths δ)).comp
          hB.measurable_bridge).aestronglyMeasurable
        (hψ.measurable.comp (hB.measurable 1)).aestronglyMeasurable
    have h3 (ω : Ω) : (Set.indicator {f : Iic (1 : ℝ≥0) → ℝ |
        ∀ k, |f (TopologicalSpace.denseSeq (Iic (1 : ℝ≥0)) k)| ≤ δ} (fun _ => (1 : ℝ)) ∘
          fun ω (t : Iic (1 : ℝ≥0)) => bridge B t ω) ω =
        (tube B δ).indicator (fun _ => (1 : ℝ)) ω := by
      rw [hB.tube_eq]
      rfl
    have h4 : ∫ ω, (ψ ∘ fun ω => B 1 ω) ω ∂P = ∫ y, ψ y ∂(gaussianReal 0 1) :=
      (hB.isPreBrownian.hasLaw_eval 1).integral_comp hψ.aestronglyMeasurable
    simp only [h3] at h2
    rw [h4, integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one] at h2
    rw [← h2, ← integral_indicator hT]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ tube B δ
    · simp only [indicator_of_mem hω, one_mul, Function.comp_apply]
    · simp only [indicator_of_notMem hω, zero_mul]
  rw [← h1, ← integral_indicator hT, ← integral_indicator hS]
  refine integral_mono (hi.indicator hT) (hi.indicator hS) fun ω => ?_
  by_cases hω : ω ∈ tube B δ
  · by_cases hx : δ ≤ |B 1 ω - x|
    · rw [indicator_of_mem hω, hψx _ hx]
      exact indicator_nonneg (fun ω _ => hψ0 _) ω
    · have h2 : ω ∈ {ω | ∀ u ≤ 1, |B u ω| < z} := survive_of_tube hω (not_le.1 hx) hδ
      rw [indicator_of_mem hω, indicator_of_mem h2]
  · rw [indicator_of_notMem hω]
    exact indicator_nonneg (fun ω _ => hψ0 _) ω



theorem nonneg_of_bump {f : ℝ → ℝ} (hf : Continuous f) {x δ : ℝ} (hδ : 0 < δ)
    (hx : Icc (x - δ) (x + δ) ⊆ Icc (-z) z)
    (h : ∀ r, 0 < r → r ≤ δ → 0 ≤ ∫ y in -z..z, f y * max 0 (r - |y - x|)) : 0 ≤ f x := by
  by_contra h0
  have h1 : {y | f y < 0} ∈ 𝓝 x := (isOpen_lt hf continuous_const).mem_nhds (not_le.1 h0)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  set r := min ε δ with hr
  have hr0 : 0 < r := lt_min hε hδ
  have hxz : x ∈ Icc (-z) z := hx ⟨by linarith, by linarith⟩
  have hzz : -z < z := by
    have h3 := (hx ⟨le_rfl, by linarith⟩).1
    have h4 := (hx ⟨by linarith, le_rfl⟩).2
    linarith
  have h3 := h r hr0 (min_le_right _ _)
  have h4 : 0 < ∫ y in -z..z, -(f y * max 0 (r - |y - x|)) := by
    refine intervalIntegral.integral_pos hzz (by fun_prop) (fun y _ => ?_) ⟨x, hxz, ?_⟩
    · by_cases hy : |y - x| < r
      · have h5 : f y < 0 := h2 (by
          rw [Metric.mem_ball, Real.dist_eq]
          exact hy.trans_le (min_le_left _ _))
        have h6 : 0 ≤ max 0 (r - |y - x|) := le_max_left _ _
        nlinarith
      · rw [max_eq_left (by linarith [not_lt.1 hy]), mul_zero, neg_zero]
    · rw [sub_self, abs_zero, sub_zero, max_eq_right hr0.le]
      nlinarith [not_le.1 h0]
  rw [intervalIntegral.integral_neg] at h4
  linarith

 
noncomputable def bump (x r : ℝ) (hr : 0 ≤ r) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max 0 (r - |y - x|)) (by fun_prop) r
    fun y => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le hr (by linarith [abs_nonneg (y - x)])

theorem bump_apply (x r : ℝ) (hr : 0 ≤ r) (y : ℝ) : bump x r hr y = max 0 (r - |y - x|) :=
  rfl

theorem cos_pos_of_mem {x : ℝ} (hx : x ∈ Ioo (-z) z) : 0 < Real.cos (π / (2 * z) * x) := by
  have hz : 0 < z := by linarith [hx.1, hx.2]
  have h1 : π / (2 * z) * z = π / 2 := by field_simp
  have h2 : 0 < π / (2 * z) := by positivity
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

 
theorem IsNormalizedBrownian.real_tube_mul_stdPDF_le (hB : IsNormalizedBrownian B P) {x : ℝ}
    (hx : |x| < z) : P.real (tube B ((z - |x|) / 2)) * stdPDF x ≤ exitDensity z x := by
  have hz : 0 < z := (abs_nonneg x).trans_lt hx
  set δ := (z - |x|) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set c := P.real (tube B δ) with hc
  have hin {y : ℝ} (hy : |y - x| < δ) : y ∈ Ioo (-z) z := by
    refine abs_lt.1 ?_
    have h1 := abs_add_le (y - x) x
    rw [sub_add_cancel] at h1
    linarith
  have hcos := cos_pos_of_mem (abs_lt.1 hx)
  have h1 : 0 ≤ (exitDensity z x - c * stdPDF x) * Real.cos (π / (2 * z) * x) := by
    have hcont : Continuous fun y => (exitDensity z y - c * stdPDF y) *
        Real.cos (π / (2 * z) * y) :=
      ((continuous_exitDensity hz).sub (continuous_const.mul continuous_stdPDF)).mul (by fun_prop)
    refine nonneg_of_bump (z := z) hcont (half_pos hδ) (fun y hy => ?_) fun r hr hrδ => ?_
    · exact Ioo_subset_Icc_self (hin (abs_sub_lt_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩))
    · set h := bump x r hr.le with hh
      have h0 (y : ℝ) (hy : δ ≤ |y - x|) : endTest z h y = 0 := by
        rw [endTest, bump_apply, max_eq_left (by linarith), mul_zero]
      have h2 := hB.real_tube_mul_le (z := z) (δ := δ) (x := x) (ψ := endTest z h) (C := r)
        (by rw [hδdef]; linarith) (continuous_endTest z h) (fun y => ?_) (fun y => ?_) h0
      · rw [hB.setIntegral_survive hz h, ← hc] at h2
        have h3 : ∫ y, endTest z h y ∂(gaussianReal 0 1) =
            ∫ y in -z..z, stdPDF y * endTest z h y := by
          have h4 : ∫ y, endTest z h y ∂(gaussianReal 0 1) = ∫ y, stdPDF y * endTest z h y :=
            integral_gaussianReal_eq_integral_smul one_ne_zero
          rw [h4, intervalIntegral.integral_of_le (by linarith)]
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          rw [h0 y (not_lt.1 fun h5 => hy (Ioo_subset_Ioc_self (hin h5))), mul_zero]
        rw [h3, ← intervalIntegral.integral_const_mul, ← sub_nonneg,
          ← intervalIntegral.integral_sub] at h2
        · refine h2.trans_eq (intervalIntegral.integral_congr fun y _ => ?_)
          have h8 : h y = max 0 (r - |y - x|) := rfl
          simp only [endTest, h8]
          ring
        · exact ((continuous_exitDensity hz).mul (continuous_endTest z h)).intervalIntegrable _ _
        · exact (continuous_const.mul
            (continuous_stdPDF.mul (continuous_endTest z h))).intervalIntegrable _ _
      · by_cases hy : |y - x| < δ
        · exact mul_nonneg (cos_pos_of_mem (hin hy)).le (le_max_left _ _)
        · rw [h0 y (not_lt.1 hy)]
      · have h6 : 0 ≤ h y := le_max_left _ _
        have h7 : h y ≤ r := by
          rw [hh, bump_apply]
          exact max_le hr.le (by linarith [abs_nonneg (y - x)])
        exact (mul_le_of_le_one_left h6 (Real.cos_le_one _)).trans h7
  linarith [nonneg_of_mul_nonneg_left h1 hcos]



theorem IsNormalizedBrownian.exitDensity_pos_of_bridge (hB : IsNormalizedBrownian B P) {x : ℝ}
    (hx : |x| < z) : 0 < exitDensity z x :=
  (mul_pos (hB.real_tube_pos (by linarith : 0 < (z - |x|) / 2)) (stdPDF_pos x)).trans_le
    (hB.real_tube_mul_stdPDF_le hx)

end Bridge

section Law

 
noncomputable def surviveLaw (z : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure ℝ :=
  (P.restrict {ω | ∀ u ≤ 1, |B u ω| < z}).map (B 1)

 
theorem IsNormalizedBrownian.surviveLaw_eq (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    surviveLaw z B P =
      (volume.restrict (Ioo (-z) z)).withDensity fun x => ENNReal.ofReal (exitDensity z x) := by
  have := hB.isProbabilityMeasure
  have hS := hB.measurableSet_survive z
  have hfin := isFiniteMeasure_exitDensity hz
  set ν := (volume.restrict (Ioo (-z) z)).withDensity fun x => ENNReal.ofReal (exitDensity z x)
    with hν
  have hfin' : IsFiniteMeasure (surviveLaw z B P) := by
    rw [surviveLaw]
    infer_instance
  have hae1 : ∀ᵐ x ∂(surviveLaw z B P), x ∈ Ioo (-z) z := by
    rw [surviveLaw]
    refine (ae_map_iff (p := fun x => x ∈ Ioo (-z) z) (hB.measurable 1).aemeasurable
      measurableSet_Ioo).2 ?_
    exact (ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => abs_lt.1 (hω 1 le_rfl))
  have hae2 : ∀ᵐ x ∂ν, x ∈ Ioo (-z) z :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  set w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.cos (π / (2 * z) * x)) with hw
  have hwm : Measurable w := by fun_prop
  have hw1 (x : ℝ) : w x ≤ 1 := ENNReal.ofReal_le_one.2 (Real.cos_le_one _)
  have hw0 {x : ℝ} (hx : x ∈ Ioo (-z) z) : w x ≠ 0 :=
    (ENNReal.ofReal_pos.2 (cos_pos_of_mem hx)).ne'
  have hwf (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (μ.withDensity w) := by
    refine isFiniteMeasure_withDensity ?_
    exact ((lintegral_mono hw1).trans_lt (by simp [measure_lt_top])).ne
  have hint (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Ioo (-z) z) (h : ℝ →ᵇ ℝ) :
      ∫ x, h x ∂(μ.withDensity w) = ∫ x, endTest z h x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hwm (ae_of_all _ fun x =>
      (hw1 x).trans_lt ENNReal.one_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hμ] with x hx
    rw [hw, ENNReal.toReal_ofReal (cos_pos_of_mem hx).le, smul_eq_mul, endTest]
  have h1 : (surviveLaw z B P).withDensity w = ν.withDensity w := by
    have := hwf (surviveLaw z B P)
    have := hwf ν
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [hint _ hae1, hint _ hae2, surviveLaw, integral_map (hB.measurable 1).aemeasurable
      (continuous_endTest z h).aestronglyMeasurable, hB.setIntegral_survive hz h, hν,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_exitDensity hz).measurable.ennreal_ofReal
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [ENNReal.toReal_ofReal (hB.exitDensity_pos_of_bridge (abs_lt.2 hx)).le, smul_eq_mul]
  have h2 (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Ioo (-z) z) :
      (μ.withDensity w).withDensity w⁻¹ = μ :=
    withDensity_inv_same hwm (hμ.mono fun x hx => hw0 hx)
      (ae_of_all _ fun x => ((hw1 x).trans_lt ENNReal.one_lt_top).ne)
  rw [← h2 _ hae1, h1, h2 _ hae2]

 
theorem IsNormalizedBrownian.real_survive_and_mem (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω | (∀ u ≤ 1, |B u ω| < z) ∧ B 1 ω ∈ A} = ∫ x in A ∩ Ioo (-z) z, exitDensity z x := by
  have := hB.isProbabilityMeasure
  have h1 : (surviveLaw z B P).real A = P.real {ω | (∀ u ≤ 1, |B u ω| < z) ∧ B 1 ω ∈ A} := by
    rw [surviveLaw, map_measureReal_apply (hB.measurable 1) hA,
      measureReal_restrict_apply (hB.measurable 1 hA), inter_comm]
    rfl
  have h2 : ∀ᵐ x ∂(volume.restrict (A ∩ Ioo (-z) z)), 0 ≤ exitDensity z x :=
    (ae_restrict_iff' (hA.inter measurableSet_Ioo)).2
      (ae_of_all _ fun x hx => (hB.exitDensity_pos_of_bridge (abs_lt.2 hx.2)).le)
  have h3 : IntegrableOn (exitDensity z) (A ∩ Ioo (-z) z) :=
    (((continuous_exitDensity hz).integrableOn_Icc (a := -z) (b := z))).mono_set
      (inter_subset_right.trans Ioo_subset_Icc_self)
  rw [← h1, hB.surviveLaw_eq hz, measureReal_def, withDensity_apply _ hA,
    Measure.restrict_restrict hA, integral_eq_lintegral_of_nonneg_ae h2 h3.aestronglyMeasurable]

end Law

end CovarianceLoss.GaussianInterval
