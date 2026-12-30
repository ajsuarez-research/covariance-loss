import CovarianceLoss.GaussianInterval.StoppedBrownian
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

section Scalar

theorem measurable_expMart_comp {α : Type*} [MeasurableSpace α] (θ : ℝ) {t : α → ℝ≥0} {x : α → ℝ}
    (ht : Measurable t) (hx : Measurable x) : Measurable fun i => expMart θ (t i) (x i) := by
  have h := (continuous_expMart θ).measurable.comp (ht.prodMk hx)
  exact h

theorem im_expMart_mul (θ : ℝ) (t : ℝ≥0) (x z : ℝ) :
    (expMart θ t x * Complex.exp (((θ * z : ℝ) : ℂ) * Complex.I)).im =
      Real.exp (θ ^ 2 * t / 2) * Real.sin (θ * (x + z)) := by
  rw [expMart, Complex.exp_add, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_add]

theorem exp_mul_sin_stop {z : ℝ} (hz : 0 < z) {b : ℝ≥0 → ℝ} (hb : Continuous b) (h0 : b 0 = 0)
    {θ : ℝ} (hθ : Real.sin (θ * (z + z)) = 0) :
    Real.exp (θ ^ 2 * stopTime z b / 2) * Real.sin (θ * (stopValue z b + z)) =
      Real.exp (θ ^ 2 / 2) * Real.sin (θ * (stopValue z b + z)) := by
  rcases (abs_stopValue_le hz hb h0).lt_or_eq with h | h
  · rw [stopTime_eq_one ((abs_stopValue_lt_iff hz hb h0).1 h), NNReal.coe_one, mul_one]
  · rcases eq_or_eq_neg_of_abs_eq h with h | h
    · rw [h, hθ, mul_zero, mul_zero]
    · rw [h, neg_add_cancel, mul_zero, Real.sin_zero, mul_zero, mul_zero]

theorem norm_cexp_sub_taylor_two_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have h := Complex.exp_bound hw (n := 3) (by norm_num)
  have h1 : ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) = 1 + w + w ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h1] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

 
theorem abs_expMart_sub_le {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ * (1 + z) ≤ 1)
    {t : ℝ≥0} (ht : t ≤ 1) {x : ℝ} (hx : |x| ≤ z) :
    |(expMart θ t x).re - 1 - θ ^ 2 / 2 * (t - x ^ 2)| ≤ 2 * (θ * (1 + z)) ^ 3 ∧
      |(expMart θ t x).im - θ * x| ≤ 2 * (θ * (1 + z)) ^ 3 := by
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hθ2 : θ ≤ 1 := by nlinarith
  set w : ℂ := ((θ ^ 2 * t / 2 : ℝ) : ℂ) + ((θ * x : ℝ) : ℂ) * Complex.I with hw
  have h1 : ‖w‖ ≤ θ * (1 + z) := by
    have h2 : ‖((θ * x : ℝ) : ℂ) * Complex.I‖ = θ * |x| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hθ]
    have h3 : ‖((θ ^ 2 * t / 2 : ℝ) : ℂ)‖ = θ ^ 2 * t / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [h2, h3]
    have h4 : θ ^ 2 * t ≤ θ * 1 := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hθ.le
    have h5 : θ * |x| ≤ θ * z := mul_le_mul_of_nonneg_left hx hθ.le
    nlinarith
  have h2 : ‖expMart θ t x - (1 + w + w ^ 2 / 2)‖ ≤ (θ * (1 + z)) ^ 3 :=
    (norm_cexp_sub_taylor_two_le (h1.trans hθ1)).trans (pow_le_pow_left₀ (norm_nonneg _) h1 3)
  have hre : (1 + w + w ^ 2 / 2).re = 1 + θ ^ 2 / 2 * (t - x ^ 2) + θ ^ 4 * t ^ 2 / 8 := by
    simp [hw, pow_two]
    ring
  have him : (1 + w + w ^ 2 / 2).im = θ * x + θ ^ 3 * t * x / 2 := by
    simp [hw, pow_two]
    ring
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have h4 := (Complex.abs_im_le_norm _).trans h2
  rw [Complex.sub_re, hre] at h3
  rw [Complex.sub_im, him] at h4
  have h5 : θ ^ 4 * (t : ℝ) ^ 2 / 8 ≤ (θ * (1 + z)) ^ 3 := by
    have h6 : θ ^ 4 * (t : ℝ) ^ 2 ≤ θ ^ 3 * 1 := by
      have h7 : θ * (t : ℝ) ^ 2 ≤ 1 := by nlinarith
      calc θ ^ 4 * (t : ℝ) ^ 2 = θ ^ 3 * (θ * (t : ℝ) ^ 2) := by ring
        _ ≤ θ ^ 3 * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
    have h7 : θ ^ 3 ≤ (θ * (1 + z)) ^ 3 := pow_le_pow_left₀ hθ.le (by nlinarith) 3
    have h8 : 0 < θ ^ 3 := by positivity
    linarith
  have h6 : |θ ^ 3 * t * x / 2| ≤ (θ * (1 + z)) ^ 3 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 3 * t), abs_two]
    have h7 : θ ^ 3 * t * |x| ≤ θ ^ 3 * (1 + z) := by
      calc θ ^ 3 * t * |x| ≤ θ ^ 3 * 1 * z := by gcongr
        _ ≤ θ ^ 3 * (1 + z) := by nlinarith [pow_pos hθ 3]
    have h8 : θ ^ 3 * (1 + z) ≤ (θ * (1 + z)) ^ 3 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg z, pow_pos hz 3]
    have h9 : 0 < θ ^ 3 * (1 + z) := by positivity
    linarith
  constructor
  · have h7 := abs_le.1 h3
    have h8 : 0 ≤ θ ^ 4 * (t : ℝ) ^ 2 / 8 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have h7 := abs_le.1 h4
    have h8 := abs_le.1 h6
    rw [abs_le]
    constructor <;> linarith

theorem eq_zero_of_abs_le_mul {x K θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : ∀ θ, 0 < θ → θ ≤ θ₀ → |x| ≤ K * θ) : x = 0 := by
  have h1 : Tendsto (fun θ : ℝ => K * θ) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun θ : ℝ => K * θ) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const_mul K).tendsto 0
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), |x| ≤ K * θ := by
    filter_upwards [Ioc_mem_nhdsGT hθ₀] with θ hθ
    exact h θ hθ.1 hθ.2
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto h1 h2) (abs_nonneg x))

theorem gaussianReal_Ioo_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Ioo a b) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := gaussianReal_absolutelyContinuous' μ hv h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

end Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

namespace IsNormalizedBrownian

theorem integrable_expMart_stop (hB : IsNormalizedBrownian B P) (hz : 0 < z) (θ : ℝ) :
    Integrable (fun ω => expMart θ (stopTime z fun t => B t ω) (stopValue z fun t => B t ω)) P := by
  have := hB.isProbabilityMeasure
  have h1 := measurable_expMart_comp θ (hB.measurable_stopTime hz) (hB.measurable_stopValue hz)
  refine Integrable.of_bound h1.aestronglyMeasurable (Real.exp (θ ^ 2 / 2))
    (ae_of_all _ fun ω => ?_)
  rw [norm_expMart]
  refine Real.exp_le_exp.2 ?_
  have h2 : (stopTime z (fun t => B t ω) : ℝ) ≤ 1 := by
    exact_mod_cast stopTime_le_one z fun t => B t ω
  linarith [mul_le_of_le_one_right (sq_nonneg θ) h2]

 
theorem integral_sin_stop (hB : IsNormalizedBrownian B P) (hz : 0 < z) {θ : ℝ}
    (hθ : Real.sin (θ * (z + z)) = 0) :
    ∫ ω, Real.sin (θ * (stopValue z (fun t => B t ω) + z)) ∂P =
      Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z) := by
  have h1 := (hB.integrable_expMart_stop hz θ).mul_const
    (Complex.exp (((θ * z : ℝ) : ℂ) * Complex.I))
  have h2 := Complex.imCLM.integral_comp_comm h1
  rw [integral_mul_const, hB.integral_expMart_stop hz θ, one_mul] at h2
  simp only [Complex.imCLM_apply, im_expMart_mul, Complex.exp_ofReal_mul_I_im] at h2
  simp only [fun ω => exp_mul_sin_stop hz (hB.continuous ω) (hB.zero ω) hθ] at h2
  rw [integral_const_mul] at h2
  rw [← h2, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem abs_stopValue_le (hB : IsNormalizedBrownian B P) (hz : 0 < z) (ω : Ω) :
    |stopValue z fun t => B t ω| ≤ z :=
  GaussianInterval.abs_stopValue_le hz (hB.continuous ω) (hB.zero ω)

theorem integrable_stopTime (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    Integrable (fun ω => (stopTime z (fun t => B t ω) : ℝ)) P := by
  have := hB.isProbabilityMeasure
  refine Integrable.of_bound
    (measurable_coe_nnreal_real.comp (hB.measurable_stopTime hz)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast stopTime_le_one z fun t => B t ω

theorem memLp_stopValue (hB : IsNormalizedBrownian B P) (hz : 0 < z) (p : ℝ≥0∞) :
    MemLp (fun ω => stopValue z fun t => B t ω) p P := by
  have := hB.isProbabilityMeasure
  exact MemLp.of_bound (hB.measurable_stopValue hz).aestronglyMeasurable z
    (ae_of_all _ fun ω => hB.abs_stopValue_le hz ω)

 
theorem integral_stopValue (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    ∫ ω, stopValue z (fun t => B t ω) ∂P = 0 ∧
      ∫ ω, stopValue z (fun t => B t ω) ^ 2 ∂P = ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P := by
  have := hB.isProbabilityMeasure
  have hz1 : (0 : ℝ) < 1 + z := by linarith
  have hU := (hB.memLp_stopValue hz 1).integrable le_rfl
  have hU2 := (hB.memLp_stopValue hz 2).integrable_sq
  have hT := hB.integrable_stopTime hz
  have hθ₀ : (0 : ℝ) < 1 / (1 + z) := by positivity
  have hcond {θ : ℝ} (h : θ ≤ 1 / (1 + z)) : θ * (1 + z) ≤ 1 := (le_div_iff₀ hz1).1 h
  have hre (θ : ℝ) : ∫ ω, (expMart θ (stopTime z fun t => B t ω)
      (stopValue z fun t => B t ω)).re ∂P = 1 := by
    have h := Complex.reCLM.integral_comp_comm (hB.integrable_expMart_stop hz θ)
    rw [hB.integral_expMart_stop hz θ] at h
    exact h
  have him (θ : ℝ) : ∫ ω, (expMart θ (stopTime z fun t => B t ω)
      (stopValue z fun t => B t ω)).im ∂P = 0 := by
    have h := Complex.imCLM.integral_comp_comm (hB.integrable_expMart_stop hz θ)
    rw [hB.integral_expMart_stop hz θ] at h
    exact h
  have hire (θ : ℝ) : Integrable (fun ω => (expMart θ (stopTime z fun t => B t ω)
      (stopValue z fun t => B t ω)).re) P :=
    Complex.reCLM.integrable_comp (hB.integrable_expMart_stop hz θ)
  have hiim (θ : ℝ) : Integrable (fun ω => (expMart θ (stopTime z fun t => B t ω)
      (stopValue z fun t => B t ω)).im) P :=
    Complex.imCLM.integrable_comp (hB.integrable_expMart_stop hz θ)
  have hi1 (θ : ℝ) : Integrable (fun ω => (expMart θ (stopTime z fun t => B t ω)
      (stopValue z fun t => B t ω)).re - 1) P := (hire θ).sub (integrable_const 1)
  have hTU : Integrable (fun ω => (stopTime z (fun t => B t ω) : ℝ) -
      stopValue z (fun t => B t ω) ^ 2) P := hT.sub hU2
  have hbound (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1 / (1 + z)) (ω : Ω) :=
    abs_expMart_sub_le hz h0 (hcond h1) (stopTime_le_one z fun t => B t ω)
      (hB.abs_stopValue_le hz ω)
  constructor
  · refine eq_zero_of_abs_le_mul (K := 2 * (1 + z) ^ 3) hθ₀ fun θ h0 h1 => ?_
    have h2 := norm_integral_le_of_norm_le_const (μ := P)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hbound θ h0 h1 ω).2)
    rw [integral_sub (hiim θ) (hU.const_mul θ), him, integral_const_mul, zero_sub, norm_neg,
      probReal_univ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos h0] at h2
    have h3 : θ * |∫ ω, stopValue z (fun t => B t ω) ∂P| ≤ θ * (2 * (1 + z) ^ 3 * θ ^ 2) := by
      refine h2.trans (le_of_eq ?_)
      ring
    have h4 := le_of_mul_le_mul_left h3 h0
    refine h4.trans ?_
    have h5 : θ ≤ 1 := by nlinarith [hcond h1]
    have h6 : θ ^ 2 ≤ θ := by nlinarith
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  · refine (sub_eq_zero.1 ?_).symm
    refine eq_zero_of_abs_le_mul (K := 4 * (1 + z) ^ 3) hθ₀ fun θ h0 h1 => ?_
    have h2 := norm_integral_le_of_norm_le_const (μ := P)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hbound θ h0 h1 ω).1)
    rw [integral_sub (hi1 θ) (hTU.const_mul (θ ^ 2 / 2)),
      integral_sub (hire θ) (integrable_const 1), hre, integral_const, probReal_univ, one_smul,
      sub_self, integral_const_mul, integral_sub hT hU2, zero_sub, norm_neg, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < θ ^ 2 / 2)] at h2
    have h3 : θ ^ 2 / 2 * |∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P -
        ∫ ω, stopValue z (fun t => B t ω) ^ 2 ∂P| ≤ θ ^ 2 / 2 * (4 * (1 + z) ^ 3 * θ) := by
      refine h2.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h3 (by positivity)

 
noncomputable def returnEvent (z : ℝ) (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  B (1 / 2) ⁻¹' Ioo z (2 * z) ∩ (B 1 - B (1 / 2)) ⁻¹' Ioo (-(2 * z)) (-z)

theorem measurableSet_returnEvent (hB : IsNormalizedBrownian B P) (z : ℝ) :
    MeasurableSet (returnEvent z B) :=
  (hB.measurable _ measurableSet_Ioo).inter
    (((hB.measurable 1).sub (hB.measurable (1 / 2))) measurableSet_Ioo)

theorem measure_returnEvent_pos (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    0 < P (returnEvent z B) := by
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have h1 := hB.isPreBrownian.hasIndepIncrements.indepFun_eval_sub (zero_le (a := 1 / 2)) hhalf
    (ae_of_all _ hB.zero)
  rw [returnEvent, h1.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo]
  have h2 := hB.isPreBrownian.hasLaw_eval (1 / 2)
  have h3 := hB.isPreBrownian.hasLaw_sub 1 (1 / 2)
  rw [← Measure.map_apply_of_aemeasurable h2.aemeasurable measurableSet_Ioo, h2.map_eq,
    ← Measure.map_apply_of_aemeasurable h3.aemeasurable measurableSet_Ioo, h3.map_eq]
  refine ENNReal.mul_pos (gaussianReal_Ioo_pos 0 (by norm_num) (by linarith)).ne'
    (gaussianReal_Ioo_pos 0 ?_ (by linarith)).ne'
  rw [ne_eq, nnDist_eq_zero]
  norm_num

theorem returnEvent_subset (hB : IsNormalizedBrownian B P) (hz : 0 < z) {ω : Ω}
    (hω : ω ∈ returnEvent z B) : stopTime z (fun t => B t ω) ≤ 1 / 2 ∧
      |stopValue z fun t => B t ω| = z ∧ |B 1 ω| < z := by
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hω
  have h5 : z ≤ |B (1 / 2) ω| := h1.le.trans (le_abs_self _)
  rw [Pi.sub_apply] at h3 h4
  refine ⟨stopTime_le_of_le_abs hz (hB.continuous ω) (hB.zero ω) hhalf h5,
    abs_stopValue_eq hz (hB.continuous ω) (hB.zero ω) ⟨1 / 2, hhalf, h5⟩, abs_lt.2 ?_⟩
  constructor <;> linarith

 
theorem integral_stopTime_lt_one (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P < 1 := by
  have := hB.isProbabilityMeasure
  have hA := hB.measurableSet_returnEvent z
  have h1 : ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P ≤
      ∫ ω, (1 - (returnEvent z B).indicator (fun _ => (1 / 2 : ℝ)) ω) ∂P := by
    refine integral_mono (hB.integrable_stopTime hz)
      ((integrable_const 1).sub ((integrable_const (1 / 2)).indicator hA)) fun ω => ?_
    by_cases hω : ω ∈ returnEvent z B
    · have h2 : (stopTime z (fun t => B t ω) : ℝ) ≤ 1 / 2 := by
        exact_mod_cast (hB.returnEvent_subset hz hω).1
      simp only [indicator_of_mem hω]
      linarith
    · have h2 : (stopTime z (fun t => B t ω) : ℝ) ≤ 1 := by
        exact_mod_cast stopTime_le_one z fun t => B t ω
      simp only [indicator_of_notMem hω, sub_zero]
      exact h2
  rw [integral_sub (integrable_const 1) ((integrable_const (1 / 2)).indicator hA),
    integral_indicator hA, setIntegral_const, integral_const, probReal_univ, one_smul,
    smul_eq_mul] at h1
  have h2 : 0 < P.real (returnEvent z B) :=
    ENNReal.toReal_pos (hB.measure_returnEvent_pos hz).ne' (measure_ne_top _ _)
  linarith

 
theorem measure_abs_stopValue_eq (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    gaussianReal 0 1 {x | z ≤ |x|} < P {ω | |stopValue z fun t => B t ω| = z} := by
  have := hB.isProbabilityMeasure
  have hS : MeasurableSet {x : ℝ | z ≤ |x|} := measurableSet_le measurable_const
    (continuous_abs.measurable)
  have h1 := hB.isPreBrownian.hasLaw_eval 1
  have hA := hB.measurableSet_returnEvent z
  rw [← h1.map_eq, Measure.map_apply_of_aemeasurable h1.aemeasurable hS]
  have h2 : Disjoint (B 1 ⁻¹' {x | z ≤ |x|}) (returnEvent z B) := by
    refine Set.disjoint_left.2 fun ω h3 h4 => ?_
    exact absurd (hB.returnEvent_subset hz h4).2.2 (not_lt.2 h3)
  refine lt_of_lt_of_le ?_ (measure_mono (union_subset (fun ω h3 => ?_) fun ω h3 =>
    (hB.returnEvent_subset hz h3).2.1 : B 1 ⁻¹' {x | z ≤ |x|} ∪ returnEvent z B ⊆ _))
  · rw [measure_union h2 hA]
    exact ENNReal.lt_add_right (measure_ne_top _ _) (hB.measure_returnEvent_pos hz).ne'
  · exact abs_stopValue_eq hz (hB.continuous ω) (hB.zero ω) ⟨1, le_rfl, h3⟩

end IsNormalizedBrownian

end CovarianceLoss.GaussianInterval
