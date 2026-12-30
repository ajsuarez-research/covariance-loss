import CovarianceLoss.GaussianInterval.ContinuousMapping
import CovarianceLoss.GaussianInterval.DirichletCLT
import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.MomentConvergence
import CovarianceLoss.GaussianInterval.RootMixture
import CovarianceLoss.GaussianInterval.TriggerVector
import CovarianceLoss.GaussianInterval.UrnClock











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

section ScaledBeta

variable {η s : ℝ}

theorem ae_pos_gammaMeasure0 (hη : 0 < η) : ∀ᵐ x ∂(gammaMeasure0 η 1), 0 < x := by
  rw [gammaMeasure0, ite_eq_right hη.ne']
  exact (measure_eq_zero_iff_ae_notMem.1 (gammaMeasure_Iic_eq_zero' hη one_pos)).mono
    fun x hx => not_le.1 hx

theorem betaMeasure0_of_pos (hη : 0 < η) (hs : 0 < s) : betaMeasure0 η s = betaMeasure η s := by
  rw [betaMeasure0, ite_eq_right hη.ne', ite_eq_right hs.ne']

 
theorem integral_abs_sub_gammaMeasure0_le (hη : 0 < η) (hs : 0 < s) :
    ∫ m, |m - s| ∂(gammaMeasure0 (η + s) 1) ≤ √(η + s + η ^ 2) := by
  have hp := add_pos hη hs
  have := isProbabilityMeasure_gammaMeasure0 hp.le one_pos
  have h1 := memLp_two_gammaMeasure0 hp.le
  have h2 : MemLp (fun m : ℝ => m - s) 2 (gammaMeasure0 (η + s) 1) := h1.sub (memLp_const _)
  refine integral_abs_le_sqrt h2 (le_of_eq ?_)
  have h3 : ∀ m : ℝ, (m - s) ^ 2 = m ^ 2 - 2 * s * m + s ^ 2 := fun m => by ring
  have h4 : Integrable (fun m : ℝ => m ^ 2) (gammaMeasure0 (η + s) 1) := h1.integrable_sq
  have h5 : Integrable (fun m : ℝ => 2 * s * m) (gammaMeasure0 (η + s) 1) :=
    (h1.integrable one_le_two).const_mul _
  have h6 : Integrable (fun m : ℝ => m ^ 2 - 2 * s * m) (gammaMeasure0 (η + s) 1) := h4.sub h5
  simp only [h3]
  rw [integral_add h6 (integrable_const _), integral_sub h4 h5, integral_const_mul,
    integral_sq_gammaMeasure0 hp.le, integral_gammaMeasure0 hp.le, integral_const, probReal_univ,
    one_smul]
  ring



theorem lintegral_abs_scaled_ratio_le (hη : 0 < η) (hs : 0 < s) :
    ∫⁻ p, ENNReal.ofReal |s * (p.1 / (p.1 + p.2)) - p.1|
      ∂((gammaMeasure0 η 1).prod (gammaMeasure0 s 1)) ≤
      ENNReal.ofReal (√(η + s + η ^ 2) * (η / (η + s))) := by
  have hp := add_pos hη hs
  have h1 := isProbabilityMeasure_gammaMeasure0 hη.le one_pos
  have h2 := isProbabilityMeasure_gammaMeasure0 hs.le one_pos
  have h3 := isProbabilityMeasure_gammaMeasure0 hp.le one_pos
  have h4 : IsProbabilityMeasure (betaMeasure η s) := isProbabilityMeasureBeta hη hs
  have h5 : ∫⁻ p, ENNReal.ofReal |s * (p.1 / (p.1 + p.2)) - p.1|
      ∂((gammaMeasure0 η 1).prod (gammaMeasure0 s 1)) =
      ∫⁻ p, ENNReal.ofReal |(gammaPairSumRatio p).1 - s| *
        ENNReal.ofReal |(gammaPairSumRatio p).2|
        ∂((gammaMeasure0 η 1).prod (gammaMeasure0 s 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure0 hη),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure0 hs)] with p hx hy
    have hxy : p.1 + p.2 ≠ 0 := (add_pos hx hy).ne'
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← abs_neg]
    simp only [gammaPairSumRatio]
    congr 2
    field_simp
    ring
  have h6 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |q.1 - s| * ENNReal.ofReal |q.2| := by
    fun_prop
  have h7 : ∫⁻ m, ENNReal.ofReal |m - s| ∂(gammaMeasure0 (η + s) 1) ≤
      ENNReal.ofReal √(η + s + η ^ 2) := by
    have h9 : Integrable (fun m : ℝ => |m - s|) (gammaMeasure0 (η + s) 1) :=
      (((memLp_two_gammaMeasure0 hp.le).integrable one_le_two).sub (integrable_const s)).abs
    rw [← ofReal_integral_eq_lintegral_ofReal h9 (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_sub_gammaMeasure0_le hη hs)
  have h8 : ∫⁻ b, ENNReal.ofReal |b| ∂(betaMeasure η s) = ENNReal.ofReal (η / (η + s)) := by
    have h9 : Integrable (fun b : ℝ => b) (betaMeasure η s) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
      filter_upwards [beta_open_interval η s] with b hb
      rw [Real.norm_eq_abs, abs_of_pos hb.1]
      exact hb.2.le
    rw [← integral_id_betaMeasure hη hs, ofReal_integral_eq_lintegral_ofReal h9
      (ae_betaMeasure_nonneg _ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_betaMeasure_nonneg η s] with b hb
    rw [abs_of_nonneg hb]
  rw [h5, ← lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal |q.1 - s| * ENNReal.ofReal |q.2|)
      h6 measurable_gammaPairSumRatio, map_gammaPairSumRatio0 hη.le hs.le hp,
    betaMeasure0_of_pos hη hs,
    lintegral_prod_mul (f := fun m : ℝ => ENNReal.ofReal |m - s|)
      (g := fun b : ℝ => ENNReal.ofReal |b|) (by fun_prop) (by fun_prop), h8,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  gcongr

theorem tendsto_scaled_ratio_bound (hη : 0 < η) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => √(η + s n + η ^ 2) * (η / (η + s n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => √(1 + η) * η * (1 / √(η + s n))) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ η hs))
    simpa using h2.const_mul (√(1 + η) * η)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hs.eventually_ge_atTop 0] with n hn
    positivity
  · filter_upwards [hs.eventually_ge_atTop 0] with n hn
    have h3 : 0 < η + s n := by positivity
    have h4 : √(η + s n + η ^ 2) ≤ √(1 + η) * √(η + s n) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hη.le hn])
    calc √(η + s n + η ^ 2) * (η / (η + s n)) ≤
          √(1 + η) * √(η + s n) * (η / (η + s n)) := by gcongr
      _ = √(1 + η) * η * (√(η + s n) / (η + s n)) := by ring
      _ = √(1 + η) * η * (1 / √(η + s n)) := by rw [Real.sqrt_div_self']

theorem map_ratio_gammaMeasure0 (hη : 0 < η) (hs : 0 < s) :
    ((gammaMeasure0 η 1).prod (gammaMeasure0 s 1)).map (fun p => p.1 / (p.1 + p.2)) =
      betaMeasure η s := by
  have := isProbabilityMeasure_gammaMeasure0 (add_pos hη hs).le one_pos
  have : IsProbabilityMeasure (betaMeasure η s) := isProbabilityMeasureBeta hη hs
  have h1 := congrArg (Measure.map Prod.snd) (map_gammaPairSumRatio0 hη.le hs.le (add_pos hη hs))
  rw [betaMeasure0_of_pos hη hs, Measure.map_map measurable_snd measurable_gammaPairSumRatio,
    Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1



theorem tendsto_scaled_betaMeasure (hη : 0 < η) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs' : Tendsto s atTop atTop) [∀ n, IsProbabilityMeasure (betaMeasure η (s n))]
    [IsProbabilityMeasure (gammaMeasure0 η 1)] :
    Tendsto (fun n => ((betaMeasure η (s n)).map fun w => s n * w).toProbabilityMeasure) atTop
      (𝓝 (gammaMeasure0 η 1).toProbabilityMeasure) := by
  have h1 (n : ℕ) := isProbabilityMeasure_gammaMeasure0 (hs n).le one_pos
  have h2 := tendsto_map_of_lintegral_abs_sub
    (P := fun n => (gammaMeasure0 η 1).prod (gammaMeasure0 (s n) 1))
    (X := fun n p => s n * (p.1 / (p.1 + p.2))) (Y := fun _ p => p.1)
    (ν := (gammaMeasure0 η 1).toProbabilityMeasure) (fun n => by fun_prop) (fun n => measurable_fst)
    (by
      refine tendsto_const_nhds.congr fun n => ?_
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Measure.coe_toProbabilityMeasure]
      rw [Measure.map_fst_prod, measure_univ, one_smul])
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal (tendsto_scaled_ratio_bound hη hs'))
      (fun _ => zero_le) fun n => lintegral_abs_scaled_ratio_le hη (hs n))
  refine h2.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Measure.coe_toProbabilityMeasure]
  rw [← map_ratio_gammaMeasure0 hη (hs n), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end ScaledBeta

section Transform

variable {u w : ℝ}

 
theorem transform_mem (hw : w ∈ Ioo (0 : ℝ) 1) (hu : 0 ≤ u) :
    w / (1 - (1 - w) * Real.exp (-u)) ∈ Icc (0 : ℝ) 1 := by
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
  have h2 : w ≤ 1 - (1 - w) * Real.exp (-u) := by nlinarith [hw.2]
  exact ⟨div_nonneg hw.1.le (hw.1.le.trans h2), div_le_one_of_le₀ h2 (hw.1.le.trans h2)⟩

 
theorem abs_transform_sub_le (hw : w ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) :
    |w / (1 - (1 - w) * Real.exp (-u)) - w / (w + u)| ≤ u + (Real.exp u - 1) := by
  obtain ⟨hw0, hw1⟩ := hw
  set e := Real.exp (-u) with he
  set b := Real.exp u with hb
  have h1 : b * e = 1 := by rw [he, hb, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 0 < e := Real.exp_pos _
  have h3 : 1 + u ≤ b := by linarith [Real.add_one_le_exp u]
  have h4 : 1 - u ≤ e := by linarith [Real.add_one_le_exp (-u)]
  have h5 : u ≤ (1 + u) * (1 - e) := by nlinarith
  have h6 : e < 1 := by nlinarith
  have hd : 0 < 1 - (1 - w) * e := by nlinarith
  have hu' : 0 < w + u := by positivity
  have h7 : (1 - e) * w ≤ (1 - (1 - w) * e) * (w + u) :=
    mul_le_mul (by nlinarith) (by linarith) hw0.le hd.le
  have h8 : w * e * w ≤ (1 - (1 - w) * e) * (w + u) :=
    mul_le_mul (by nlinarith) (by linarith) hw0.le hd.le
  have h9 : w / (1 - (1 - w) * e) - w / (w + u) =
      w * (u - (1 - e) + w * (1 - e)) / ((1 - (1 - w) * e) * (w + u)) := by
    rw [div_sub_div _ _ hd.ne' hu'.ne']
    congr 1
    ring
  have h10 : 0 ≤ w * (u - (1 - e) + w * (1 - e)) :=
    mul_nonneg hw0.le (add_nonneg (by linarith) (mul_nonneg hw0.le (by linarith)))
  rw [h9, abs_of_nonneg (div_nonneg h10 (mul_pos hd hu').le), div_le_iff₀ (mul_pos hd hu')]
  have h11 : w * (u - (1 - e)) ≤ u * ((1 - (1 - w) * e) * (w + u)) :=
    (by nlinarith : w * (u - (1 - e)) ≤ u * ((1 - e) * w)).trans
      (mul_le_mul_of_nonneg_left h7 hu.le)
  have h12 : w * (w * (1 - e)) ≤ (b - 1) * ((1 - (1 - w) * e) * (w + u)) :=
    (by nlinarith : w * (w * (1 - e)) ≤ (b - 1) * (w * e * w)).trans
      (mul_le_mul_of_nonneg_left h8 (by linarith))
  calc w * (u - (1 - e) + w * (1 - e)) = w * (u - (1 - e)) + w * (w * (1 - e)) := by ring
    _ ≤ u * ((1 - (1 - w) * e) * (w + u)) + (b - 1) * ((1 - (1 - w) * e) * (w + u)) :=
        add_le_add h11 h12
    _ = _ := by ring

theorem abs_transform_pow_sub_le (hw : w ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (k : ℕ) :
    |(w / (1 - (1 - w) * Real.exp (-u))) ^ k - (w / (w + u)) ^ k| ≤
      (u + (Real.exp u - 1)) * k := by
  have h1 := transform_mem hw hu.le
  have h2 : w / (w + u) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw.1.le (add_pos hw.1 hu).le,
      div_le_one_of_le₀ (by linarith) (add_pos hw.1 hu).le⟩
  refine (abs_pow_sub_pow_le _ _ k).trans ?_
  have h3 : max |w / (1 - (1 - w) * Real.exp (-u))| |w / (w + u)| ^ (k - 1) ≤ 1 := by
    refine pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le ?_ ?_)
    · rw [abs_of_nonneg h1.1]
      exact h1.2
    · rw [abs_of_nonneg h2.1]
      exact h2.2
  have h4 := abs_transform_sub_le hw hu
  have h5 : 0 ≤ u + (Real.exp u - 1) := (abs_nonneg _).trans h4
  calc _ ≤ (u + (Real.exp u - 1)) * k * 1 := by gcongr
    _ = _ := mul_one _

 
theorem tendsto_integral_transform {η : ℝ} (hη : 0 < η) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs' : Tendsto s atTop atTop) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun n => ∫ w, (w / (1 - (1 - w) * Real.exp (-(t / s n)))) ^ k ∂(betaMeasure η (s n)))
      atTop (𝓝 (∫ g, (g / (g + t)) ^ k ∂(gammaMeasure0 η 1))) := by
  have hP (n : ℕ) : IsProbabilityMeasure (betaMeasure η (s n)) := isProbabilityMeasureBeta hη (hs n)
  have hG := isProbabilityMeasure_gammaMeasure0 hη.le one_pos
  have hden (x : ℝ) : 0 < max x 0 + t := add_pos_of_nonneg_of_pos (le_max_right _ _) ht
  have hmem (x : ℝ) : max x 0 / (max x 0 + t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_max_right _ _) (hden x).le, div_le_one_of_le₀ (by linarith) (hden x).le⟩
  have hcont : Continuous fun x : ℝ => (max x 0 / (max x 0 + t)) ^ k :=
    ((continuous_id.max continuous_const).div ((continuous_id.max continuous_const).add
      continuous_const) fun x => (hden x).ne').pow k
  set h : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1 (fun x => by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hmem x).1]
      exact pow_le_one₀ (hmem x).1 (hmem x).2) with hh
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_scaled_betaMeasure hη hs hs')) h
  have h2 : ∫ g, h g ∂((gammaMeasure0 η 1).toProbabilityMeasure : Measure ℝ) =
      ∫ g, (g / (g + t)) ^ k ∂(gammaMeasure0 η 1) := by
    rw [Measure.coe_toProbabilityMeasure]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_gammaMeasure0 hη] with g hg
    change (max g 0 / (max g 0 + t)) ^ k = _
    rw [max_eq_left hg.le]
  have h3 (n : ℕ) : ∫ x, h x ∂(((betaMeasure η (s n)).map fun w => s n * w).toProbabilityMeasure :
      Measure ℝ) = ∫ w, (w / (w + t / s n)) ^ k ∂(betaMeasure η (s n)) := by
    rw [Measure.coe_toProbabilityMeasure, integral_map (by fun_prop)
      h.continuous.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [beta_open_interval η (s n)] with w hw
    change (max (s n * w) 0 / (max (s n * w) 0 + t)) ^ k = _
    have h4 := hs n
    have h5 := mul_pos h4 hw.1
    rw [max_eq_left h5.le]
    congr 1
    have h6 : 0 < w + t / s n := add_pos hw.1 (div_pos ht h4)
    rw [div_eq_div_iff (add_pos h5 ht).ne' h6.ne']
    field_simp
  rw [h2] at h1
  simp only [h3] at h1
  have h7 : Tendsto (fun n => (t / s n + (Real.exp (t / s n) - 1)) * k) atTop (𝓝 0) := by
    have h8 : Tendsto (fun n => t / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs'
    have h9 : Tendsto (fun x : ℝ => (x + (Real.exp x - 1)) * k) (𝓝 0) (𝓝 0) := by
      have h10 : Continuous fun x : ℝ => (x + (Real.exp x - 1)) * k := by fun_prop
      simpa using h10.tendsto 0
    exact h9.comp h8
  refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h7)
  have hu : 0 < t / s n := div_pos ht (hs n)
  have hi1 : Integrable (fun w : ℝ => (w / (w + t / s n)) ^ k) (betaMeasure η (s n)) := by
    have hm : Measurable fun w : ℝ => (w / (w + t / s n)) ^ k := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [beta_open_interval η (s n)] with w hw
    have h8 : 0 ≤ w / (w + t / s n) := div_nonneg hw.1.le (add_pos hw.1 hu).le
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg h8]
    exact pow_le_one₀ h8 (div_le_one_of_le₀ (by linarith) (add_pos hw.1 hu).le)
  have hi2 : Integrable (fun w : ℝ => (w / (1 - (1 - w) * Real.exp (-(t / s n)))) ^ k)
      (betaMeasure η (s n)) := by
    have hm : Measurable fun w : ℝ => (w / (1 - (1 - w) * Real.exp (-(t / s n)))) ^ k := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [beta_open_interval η (s n)] with w hw
    have h8 := transform_mem hw hu.le
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg h8.1]
    exact pow_le_one₀ h8.1 h8.2
  rw [Real.dist_eq, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (t / s n + (Real.exp (t / s n) - 1)) * k)
    ?_).trans (by rw [probReal_univ, mul_one])
  filter_upwards [beta_open_interval η (s n)] with w hw
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_transform_pow_sub_le hw hu k

 
theorem integral_exp_ratio_gamma {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k) :
    ∫ p, Real.exp (-(t * (p.1 / p.2))) ∂((gammaMeasure0 k 1).prod (gammaMeasure0 η 1)) =
      ∫ g, (g / (g + t)) ^ k ∂(gammaMeasure0 η 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := isProbabilityMeasure_gammaMeasure0 hη.le one_pos
  have h2 := isProbabilityMeasure_gammaMeasure0 hk'.le one_pos
  have h3 : Integrable (fun p : ℝ × ℝ => Real.exp (-(t * (p.1 / p.2))))
      ((gammaMeasure0 k 1).prod (gammaMeasure0 η 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure0 hk'),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure0 hη)] with p hx hy
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (div_pos hx hy).le))
  rw [integral_prod_symm _ h3]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_gammaMeasure0 hη] with g hg
  have h4 := mgf_gammaMeasure_one hk' (t := -(t / g)) (by
    have := div_nonneg ht hg.le
    linarith)
  have h5 : gammaMeasure0 (k : ℝ) 1 = gammaMeasure k 1 := by
    rw [gammaMeasure0, ite_eq_right hk'.ne']
  have h6 : (1 / (1 - -(t / g))) = g / (g + t) := by
    rw [sub_neg_eq_add, one_div, ← inv_div (g + t) g, add_div, div_self hg.ne']
  rw [h5, ← h6, ← Real.rpow_natCast, ← h4, mgf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [id]
  congr 1
  ring

end Transform

section Clock

variable {η : ℝ}



noncomputable def clockLaw (η s : ℝ) (j : ℕ) : Measure ℕ :=
  (betaMeasure η s ⊗ₘ coinSequence).map fun t => misses t.2 j

theorem measurable_misses_snd (j : ℕ) : Measurable fun t : ℝ × (ℕ → Bool) => misses t.2 j :=
  (measurable_misses j).comp measurable_snd

instance isProbabilityMeasure_clockLaw (s : ℝ) (j : ℕ) [IsProbabilityMeasure (betaMeasure η s)] :
    IsProbabilityMeasure (clockLaw η s j) := by
  unfold clockLaw
  infer_instance

 
theorem integral_clockLaw (s : ℝ) (j : ℕ) [IsProbabilityMeasure (betaMeasure η s)] {f : ℕ → ℝ}
    {C : ℝ} (hf : ∀ m, |f m| ≤ C) :
    ∫ m, f m ∂(clockLaw η s j) = ∫ w, ∫ m, f m ∂(missesLaw w j) ∂(betaMeasure η s) := by
  have h1 : Integrable (fun t : ℝ × (ℕ → Bool) => f (misses t.2 j))
      (betaMeasure η s ⊗ₘ coinSequence) :=
    Integrable.of_bound ((measurable_of_countable f).comp
      (measurable_misses_snd j)).aestronglyMeasurable C (ae_of_all _ fun t => hf _)
  rw [clockLaw, integral_map (measurable_misses_snd j).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, Measure.integral_compProd h1]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact (integral_map (μ := coinSequence w) (measurable_misses j).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable).symm

variable {s : ℕ → ℝ} (hη : 0 < η) (hs : ∀ n, 0 < s n) (hs' : Tendsto s atTop atTop) (j : ℕ)

include hη hs hs'

 
theorem tendsto_integral_exp_clock {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ m : ℕ, Real.exp (-(t * (m / s n))) ∂(clockLaw η (s n) j)) atTop
      (𝓝 (∫ p, Real.exp (-(t * (p.1 / p.2)))
        ∂((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)))) := by
  have hP (n : ℕ) : IsProbabilityMeasure (betaMeasure η (s n)) := isProbabilityMeasureBeta hη (hs n)
  have hG := isProbabilityMeasure_gammaMeasure0 hη.le one_pos
  have hK := isProbabilityMeasure_gammaMeasure0 (a := (j + 1 : ℕ)) (Nat.cast_nonneg _) one_pos
  rcases ht.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, neg_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  rw [integral_exp_ratio_gamma hη ht (Nat.succ_pos j)]
  refine (tendsto_integral_transform hη hs hs' h (j + 1)).congr fun n => ?_
  have hu : 0 ≤ t / s n := div_nonneg ht (hs n).le
  rw [integral_clockLaw (C := 1) (s n) j fun m => by
    rw [Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht
      (div_nonneg (Nat.cast_nonneg _) (hs n).le)))]
  refine integral_congr_ae ?_
  filter_upwards [beta_open_interval η (s n)] with w hw
  rw [← integral_exp_missesLaw hw hu]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  simp only []
  congr 1
  ring

variable [∀ n, IsProbabilityMeasure (betaMeasure η (s n))]
  [IsProbabilityMeasure (gammaMeasure0 η 1)]
  [IsProbabilityMeasure (gammaMeasure0 (j + 1 : ℕ) 1)]

 
theorem tendsto_map_exp_clock :
    Tendsto (fun n => ((clockLaw η (s n) j).map fun m : ℕ =>
        Real.exp (-((m : ℝ) / s n))).toProbabilityMeasure) atTop
      (𝓝 (((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p =>
        Real.exp (-(p.1 / p.2))).toProbabilityMeasure) := by
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hm : Measurable fun p : ℝ × ℝ => Real.exp (-(p.1 / p.2)) := by fun_prop
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun ψ => ?_
  have h1 := tendsto_integral_mul_of_moments (P := fun n => clockLaw η (s n) j)
    (U := fun n m => Real.exp (-((m : ℝ) / s n))) (W := fun _ _ => 1) (l := atTop)
    (fun n => measurable_of_countable _) (fun n => measurable_const)
    (Eventually.of_forall fun n m => ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (hs n).le))⟩, by simp⟩)
    (β := ((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p =>
      Real.exp (-(p.1 / p.2)))
    (by
      refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure0 hj),
        Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure0 hη)] with p hx hy
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (div_pos hx hy).le)⟩)
    (c := 1) (by simp)
    (fun r => by
      rw [integral_map hm.aemeasurable (by fun_prop), mul_one]
      simp only [mul_one, ← Real.exp_natCast_mul, mul_neg]
      exact tendsto_integral_exp_clock hη hs hs' j (Nat.cast_nonneg r))
    ψ.continuous
  simp only [mul_one] at h1
  rw [Measure.coe_toProbabilityMeasure, integral_map hm.aemeasurable
    ψ.continuous.aestronglyMeasurable]
  rw [integral_map hm.aemeasurable ψ.continuous.aestronglyMeasurable] at h1
  refine h1.congr fun n => ?_
  rw [Measure.coe_toProbabilityMeasure, integral_map (measurable_of_countable _).aemeasurable
    ψ.continuous.aestronglyMeasurable]



theorem tendsto_clock_ratio :
    Tendsto (fun n => ((clockLaw η (s n) j).map fun m : ℕ =>
        (m : ℝ) / s n).toProbabilityMeasure) atTop
      (𝓝 (((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p =>
        p.1 / p.2).toProbabilityMeasure) := by
  have hm : Measurable fun p : ℝ × ℝ => Real.exp (-(p.1 / p.2)) := by fun_prop
  have hf : Measurable fun u : ℝ => -Real.log u := Real.measurable_log.neg
  have h1 := tendsto_map_of_ae_continuousAt (tendsto_map_exp_clock hη hs hs' j) hf (by
    rw [Measure.coe_toProbabilityMeasure]
    have h2 : MeasurableSet {u : ℝ | u ≠ 0} := (measurableSet_singleton 0).compl
    refine ((ae_map_iff hm.aemeasurable h2).2 (ae_of_all _ fun p => (Real.exp_pos _).ne')).mono
      fun u hu => (Real.continuousAt_log hu).neg)
  have h3 : ((((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p : ℝ × ℝ =>
      Real.exp (-(p.1 / p.2))).toProbabilityMeasure).map (fun u : ℝ => -Real.log u) =
      (((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p : ℝ × ℝ =>
        p.1 / p.2).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, Measure.map_map hf hm]
    congr 1
    funext p
    simp only [Function.comp_apply, Real.log_exp, neg_neg]
  rw [h3] at h1
  refine h1.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, Measure.map_map hf (measurable_of_countable _)]
  congr 1
  funext m
  simp only [Function.comp_apply, Real.log_exp, neg_neg]

variable [IsProbabilityMeasure (betaMeasure (j + 1 : ℕ) η)]

 
theorem tendsto_clock_fraction :
    Tendsto (fun n => ((clockLaw η (s n) j).map fun m : ℕ =>
        (m : ℝ) / (s n + m)).toProbabilityMeasure) atTop
      (𝓝 (betaMeasure (j + 1 : ℕ) η).toProbabilityMeasure) := by
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hm : Measurable fun p : ℝ × ℝ => p.1 / p.2 := by fun_prop
  have hf : Measurable fun x : ℝ => x / (1 + x) := by fun_prop
  have hpos : ∀ᵐ p ∂((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)),
      0 < p.1 ∧ 0 < p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure0 hj),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure0 hη)] with p hx hy
    exact ⟨hx, hy⟩
  have h1 := tendsto_map_of_ae_continuousAt (tendsto_clock_ratio hη hs hs' j) hf (by
    rw [Measure.coe_toProbabilityMeasure]
    refine ((ae_map_iff hm.aemeasurable measurableSet_Ioi).2 (hpos.mono fun p hp =>
      (div_pos hp.1 hp.2 : p.1 / p.2 ∈ Ioi (0 : ℝ)))).mono fun x hx => ?_
    have h2 : 1 + x ≠ 0 := by
      have : (0 : ℝ) < x := hx
      positivity
    exact continuousAt_id.div (continuousAt_const.add continuousAt_id) h2)
  have h3 : (((gammaMeasure0 (j + 1 : ℕ) 1).prod (gammaMeasure0 η 1)).map fun p : ℝ × ℝ =>
      p.1 / p.2).toProbabilityMeasure.map (fun x : ℝ => x / (1 + x)) =
      (betaMeasure (j + 1 : ℕ) η).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, Measure.map_map hf hm, ← map_ratio_gammaMeasure0 hj hη]
    refine Measure.map_congr (hpos.mono fun p hp => ?_)
    have h4 := hp.2.ne'
    have h5 : p.1 + p.2 ≠ 0 := (add_pos hp.1 hp.2).ne'
    simp only [Function.comp_apply]
    rw [one_add_div h4, div_div_div_cancel_right₀ h4, add_comm]
  rw [h3] at h1
  refine h1.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, Measure.map_map hf (measurable_of_countable _)]
  congr 1
  funext m
  have h4 := (hs n).ne'
  simp only [Function.comp_apply]
  rw [one_add_div h4, div_div_div_cancel_right₀ h4]

end Clock

end CovarianceLoss.GaussianInterval
