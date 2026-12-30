import CovarianceLoss.GaussianInterval.Wasserstein
import CovarianceLoss.GaussianInterval.QuantileConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
theorem norm_cexp_sub_cexp_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

section Slutsky

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ}

 
theorem tendsto_map_of_lintegral_abs_sub (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => ((P n).map (Y n)).toProbabilityMeasure) atTop (𝓝 ν))
    (hd : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |X n ω - Y n ω| ∂(P n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((P n).map (X n)).toProbabilityMeasure) atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim t
  have hr : Tendsto (fun n => ENNReal.ofReal |t| * ∫⁻ ω, ENNReal.ofReal |X n ω - Y n ω| ∂(P n))
      atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |t|) hd
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h2
  have hr' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hr
  rw [ENNReal.toReal_zero] at hr'
  refine h1.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hr')
  filter_upwards [hr.eventually (gt_mem_nhds one_pos)] with n hn
  have hmX : Measurable fun ω => Complex.exp (t * X n ω * Complex.I) := by
    have := hX n
    fun_prop
  have hmY : Measurable fun ω => Complex.exp (t * Y n ω * Complex.I) := by
    have := hY n
    fun_prop
  have hbound : ∀ x : ℝ, ‖Complex.exp (t * x * Complex.I)‖ ≤ 1 := fun x => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hiX : Integrable (fun ω => Complex.exp (t * X n ω * Complex.I)) (P n) :=
    Integrable.of_bound hmX.aestronglyMeasurable 1 (ae_of_all _ fun ω => hbound _)
  have hiY : Integrable (fun ω => Complex.exp (t * Y n ω * Complex.I)) (P n) :=
    Integrable.of_bound hmY.aestronglyMeasurable 1 (ae_of_all _ fun ω => hbound _)
  rw [Function.comp_apply, dist_eq_norm, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, charFun_apply_real, charFun_apply_real,
    integral_map (hY n).aemeasurable (by fun_prop), integral_map (hX n).aemeasurable (by fun_prop),
    ← integral_sub hiY hiX]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono (hn.trans_le le_top).ne ?_)
  rw [← lintegral_const_mul _ (by have := hX n; have := hY n; fun_prop)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg t), ← abs_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := norm_cexp_sub_cexp_le (t * Y n ω) (t * X n ω)
  push_cast at h3
  refine h3.trans (le_of_eq ?_)
  rw [abs_sub_comm]
  congr 1
  ring

end Slutsky

 
theorem tendsto_wassersteinTwo_of_second_moment {νs : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (h : Tendsto νs atTop (𝓝 ν))
    (h2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs n : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(ν : Measure ℝ))))
    (hfin : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(ν : Measure ℝ) ≠ ∞) :
    Tendsto (fun n => wassersteinTwo (νs n : Measure ℝ) (ν : Measure ℝ)) atTop (𝓝 0) := by
  set q : ℝ → ℝ := lawQuantile (ν : Measure ℝ) with hq
  set qn : ℕ → ℝ → ℝ := fun n => lawQuantile (νs n : Measure ℝ) with hqn
  have hqm : Measurable q := measurable_lawQuantile_right _
  have hqnm : ∀ n, Measurable (qn n) := fun n => measurable_lawQuantile_right _
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(ν : Measure ℝ) with hA
  have hsq : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := by fun_prop
  have hA' : ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (q p ^ 2) = A :=
    lintegral_comp_lawQuantile (ν : Measure ℝ) hsq
  have hAn : ∀ n, ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (qn n p ^ 2) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs n : Measure ℝ) := fun n =>
    lintegral_comp_lawQuantile (νs n : Measure ℝ) hsq
  set S : ℕ → ℝ≥0∞ := fun n => ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((qn n p + q p) ^ 2) with hS
  set D : ℕ → ℝ≥0∞ := fun n => ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((qn n p - q p) ^ 2) with hD
  have hpar : ∀ n, S n + D n =
      2 * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs n : Measure ℝ) + 2 * A := by
    intro n
    have hm1 : Measurable fun p => ENNReal.ofReal ((qn n p + q p) ^ 2) :=
      (((hqnm n).add hqm).pow_const 2).ennreal_ofReal
    have hm2 : Measurable fun p => ENNReal.ofReal (qn n p ^ 2) :=
      ((hqnm n).pow_const 2).ennreal_ofReal
    have hm3 : Measurable fun p => ENNReal.ofReal (q p ^ 2) := (hqm.pow_const 2).ennreal_ofReal
    rw [← hAn n, ← hA', ← lintegral_const_mul _ hm2, ← lintegral_const_mul _ hm3,
      ← lintegral_add_left (hm2.const_mul 2), hS, hD]
    simp only
    rw [← lintegral_add_left hm1]
    refine lintegral_congr fun p => ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hfatou : 4 * A ≤ liminf S atTop := by
    have h3 : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), 4 * ENNReal.ofReal (q p ^ 2) ≤
        liminf (fun n => ENNReal.ofReal ((qn n p + q p) ^ 2)) atTop := by
      filter_upwards [ae_tendsto_lawQuantile h] with p hp
      have h4 : Tendsto (fun n => ENNReal.ofReal ((qn n p + q p) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((q p + q p) ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((hp.add_const (q p)).pow 2)
      rw [h4.liminf_eq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    calc 4 * A = ∫⁻ p in Ioo (0 : ℝ) 1, 4 * ENNReal.ofReal (q p ^ 2) := by
          rw [lintegral_const_mul _ (hqm.pow_const 2).ennreal_ofReal, hA']
      _ ≤ ∫⁻ p in Ioo (0 : ℝ) 1, liminf (fun n => ENNReal.ofReal ((qn n p + q p) ^ 2)) atTop :=
          lintegral_mono_ae h3
      _ ≤ liminf S atTop := lintegral_liminf_le fun n =>
          (((hqnm n).add hqm).pow_const 2).ennreal_ofReal
  have hD0 : Tendsto D atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have h4A : 4 * A ≠ ∞ := ENNReal.mul_ne_top (by simp) hfin
    have h5 : Tendsto (fun n => 2 * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs n : Measure ℝ) + 2 * A) atTop
        (𝓝 (4 * A)) := by
      have h6 := (ENNReal.Tendsto.const_mul (a := 2) h2 (Or.inr (by simp))).add_const (2 * A)
      rwa [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num] at h6
    have h7 : ∀ᶠ n in atTop, S n + D n < 4 * A + ε / 2 := by
      filter_upwards [h5.eventually (gt_mem_nhds (ENNReal.lt_add_right h4A hε2))] with n hn
      rwa [hpar n]
    have h8 : ∀ᶠ n in atTop, 4 * A ≤ S n + ε / 2 := by
      rcases eq_or_ne (4 * A) 0 with h0 | h0
      · exact Eventually.of_forall fun n => by simp [h0]
      · have h9 : 4 * A - ε / 2 < liminf S atTop :=
          (ENNReal.sub_lt_self h4A h0 hε2).trans_le hfatou
        filter_upwards [eventually_lt_of_lt_liminf h9] with n hn
        exact tsub_le_iff_right.mp hn.le
    filter_upwards [h7, h8] with n h9 h10
    have hSn : S n ≠ ∞ := ((le_self_add.trans_lt h9).trans_le le_top).ne
    refine (ENNReal.add_le_add_iff_left hSn).mp ?_
    calc S n + D n ≤ 4 * A + ε / 2 := h9.le
      _ ≤ S n + ε / 2 + ε / 2 := by gcongr
      _ = S n + ε := by rw [add_assoc, ENNReal.add_halves]
  have hr := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hD0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  refine hr.congr fun n => ?_
  rw [Function.comp_apply, wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile]

end CovarianceLoss.GaussianInterval
