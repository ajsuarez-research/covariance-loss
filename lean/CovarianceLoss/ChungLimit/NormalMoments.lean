import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real













namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped Topology ENNReal NNReal Nat

section Numbers

 
noncomputable def normalMoment (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | r + 2 => (r + 1) * v * normalMoment v r

theorem normalMoment_add_two (v : ℝ) (r : ℕ) :
    normalMoment v (r + 2) = (r + 1) * v * normalMoment v r := by
  rw [normalMoment]

 
theorem normalMoment_odd (v : ℝ) (s : ℕ) : normalMoment v (2 * s + 1) = 0 := by
  induction s with
  | zero => rw [mul_zero, zero_add, normalMoment]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by ring, normalMoment_add_two, ih, mul_zero]

 
theorem normalMoment_even (v : ℝ) (s : ℕ) :
    normalMoment v (2 * s) = v ^ s * ((2 * s - 1)‼ : ℕ) := by
  induction s with
  | zero => simp [normalMoment]
  | succ s ih =>
    have h1 : (2 * (s + 1) - 1)‼ = (2 * s + 1) * (2 * s - 1)‼ := by
      rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, Nat.doubleFactorial_add_one]
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, normalMoment_add_two, ih,
      show 2 * s + 2 - 1 = 2 * (s + 1) - 1 by omega, h1]
    push_cast
    ring

 
theorem normalMoment_even_div (v : ℝ) (s : ℕ) :
    normalMoment v (2 * s) / (2 * s)! = (v / 2) ^ s / s ! := by
  induction s with
  | zero => simp [normalMoment]
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, normalMoment_add_two, Nat.factorial_succ,
      Nat.factorial_succ (2 * s), Nat.factorial_succ s, pow_succ]
    push_cast
    have h1 : ((2 * s)! : ℝ) ≠ 0 := by positivity
    have h2 : (s ! : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2] at ih
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * (s : ℝ) + 1) * v * (s + 1) * ih

 
theorem sum_normalMoment (v t : ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m), (k ! : ℂ)⁻¹ * (t * I) ^ k * (normalMoment v k : ℝ) =
      ∑ s ∈ range m, (-(v * t ^ 2 / 2 : ℝ) : ℂ) ^ s / s ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      normalMoment_odd, sum_range_succ]
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) (normalMoment_even_div v m)
    push_cast at h1 ⊢
    rw [mul_zero, add_zero, add_right_inj, mul_pow, pow_mul I, I_sq]
    calc ((2 * m)! : ℂ)⁻¹ * ((t : ℂ) ^ (2 * m) * (-1) ^ m) * (normalMoment v (2 * m) : ℂ)
        = (t : ℂ) ^ (2 * m) * (-1) ^ m * ((normalMoment v (2 * m) : ℂ) / ((2 * m)! : ℂ)) := by
          rw [div_eq_mul_inv]
          ring
      _ = _ := by
          rw [h1, pow_mul]
          rw [show (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) = (-1) * ((v : ℂ) / 2 * (t : ℂ) ^ 2) by ring,
            mul_pow, mul_pow]
          ring

theorem tendsto_sum_normalMoment (v t : ℝ) :
    Tendsto (fun m => ∑ k ∈ range (2 * m), (k ! : ℂ)⁻¹ * (t * I) ^ k * (normalMoment v k : ℝ))
      atTop (𝓝 (exp (-(v * t ^ 2 / 2 : ℝ) : ℂ))) := by
  simp only [sum_normalMoment]
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (-(v * t ^ 2 / 2 : ℝ) : ℂ)).tendsto_sum_nat
  rwa [← Complex.exp_eq_exp_ℂ] at h1

 
theorem tendsto_normalMoment_remainder (v t : ℝ) :
    Tendsto (fun s : ℕ => normalMoment v (2 * s + 2) * t ^ (2 * s + 2) / (2 * s + 1)!) atTop
      (𝓝 0) := by
  have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop (v * t ^ 2 / 2)).const_mul (v * t ^ 2)
  rw [mul_zero] at h1
  refine h1.congr fun s => ?_
  have h2 := normalMoment_even_div v s
  have h3 : ((2 * s)! : ℝ) ≠ 0 := by positivity
  have h4 : (s ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h3 h4] at h2
  rw [normalMoment_add_two, Nat.factorial_succ, mul_div_assoc', div_eq_div_iff h4 (by positivity)]
  push_cast
  rw [show v * t ^ 2 / 2 = (v / 2) * t ^ 2 by ring, mul_pow, ← pow_mul,
    show t ^ (2 * s + 2) = t ^ (2 * s) * t ^ 2 by rw [pow_add]]
  linear_combination (-(2 * (s : ℝ) + 1) * v * t ^ 2 * t ^ (2 * s)) * h2

end Numbers

section Taylor

 
theorem norm_charFun_sub_sum_le {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hint : MemLp id (n + 1 : ℕ) μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun μ t - ∑ k ∈ range (n + 1), (k ! : ℂ)⁻¹ * (t * I) ^ k * ∫ x, x ^ k ∂μ‖ ≤
      (∫ x, |x| ^ (n + 1) ∂μ) * t ^ (n + 1) / n ! := by
  have hint' : MemLp id n μ := hint.mono_exponent (by exact_mod_cast n.le_succ)
  have hf : ContDiff ℝ (n + 1 : ℕ) (charFun μ) := contDiff_charFun hint
  rcases ht.eq_or_lt with rfl | ht
  · have h1 : ∑ k ∈ range (n + 1), (k ! : ℂ)⁻¹ * ((0 : ℝ) * I) ^ k * ∫ x, x ^ k ∂μ =
        charFun μ 0 := by
      rw [sum_range_succ']
      simp
    rw [h1, sub_self, norm_zero, zero_pow n.succ_ne_zero, mul_zero, zero_div]
  · have hu := uniqueDiffOn_Icc ht
    have h1 : taylorWithinEval (charFun μ) n (Set.Icc 0 t) 0 t =
        ∑ k ∈ range (n + 1), (k ! : ℂ)⁻¹ * (t * I) ^ k * ∫ x, x ^ k ∂μ := by
      rw [← taylorWithinEval_charFun_zero hint' t, taylor_within_apply, taylor_within_apply]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n + 1 := (mem_range.1 hk).le
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv hu
        ((hf.of_le (by exact_mod_cast hk')).contDiffAt) (Set.left_mem_Icc.2 ht.le)]
    have h2 := taylor_mean_remainder_bound (f := charFun μ) (a := 0) (b := t) (x := t) (n := n)
      (C := ∫ x, |x| ^ (n + 1) ∂μ) (by exact_mod_cast hf.contDiffOn) (Set.right_mem_Icc.2 ht.le)
      fun y hy => by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hy, iteratedDeriv_charFun hint,
          norm_mul, norm_pow, norm_I, one_pow, one_mul]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change ‖(x : ℂ) ^ (n + 1) * exp (y * x * I)‖ = |x| ^ (n + 1)
        rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, ← ofReal_mul, norm_exp_ofReal_mul_I,
          mul_one]
    rwa [h1, sub_zero] at h2

end Taylor

section Method

 
theorem tendsto_charFun_of_moments {μ : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (μ n)] {v : ℝ}
    (hint : ∀ r n : ℕ, MemLp id r (μ n))
    (h : ∀ r : ℕ, Tendsto (fun n => ∫ x, x ^ r ∂(μ n)) atTop (𝓝 (normalMoment v r))) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (exp (-(v * t ^ 2 / 2 : ℝ) : ℂ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨s, h1, h2⟩ := (((Metric.tendsto_nhds.1 ((tendsto_sum_normalMoment v t).comp
    (tendsto_add_atTop_nat 1)) _ hε')).and
    ((tendsto_normalMoment_remainder v t).eventually (gt_mem_nhds hε'))).exists
  have h3 : Tendsto (fun n => ∑ k ∈ range (2 * (s + 1)),
      (k ! : ℂ)⁻¹ * (t * I) ^ k * ((∫ x, x ^ k ∂(μ n) : ℝ) : ℂ)) atTop
      (𝓝 (∑ k ∈ range (2 * (s + 1)), (k ! : ℂ)⁻¹ * (t * I) ^ k * (normalMoment v k : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ((continuous_ofReal.tendsto _).comp (h k)).const_mul _
  have h4 : Tendsto (fun n => (∫ x, |x| ^ (2 * s + 2) ∂(μ n)) * t ^ (2 * s + 2) / (2 * s + 1)!)
      atTop (𝓝 (normalMoment v (2 * s + 2) * t ^ (2 * s + 2) / (2 * s + 1)!)) := by
    refine (((h (2 * s + 2)).congr fun n => ?_).mul_const _).div_const _
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact ((even_two_mul (s + 1)).pow_abs x).symm
  filter_upwards [Metric.tendsto_nhds.1 h3 _ hε', h4.eventually (gt_mem_nhds h2)] with n h5 h6
  have h7 : dist (charFun (μ n) t) (∑ k ∈ range (2 * (s + 1)),
      (k ! : ℂ)⁻¹ * (t * I) ^ k * ((∫ x, x ^ k ∂(μ n) : ℝ) : ℂ))
      ≤ (∫ x, |x| ^ (2 * s + 2) ∂(μ n)) * t ^ (2 * s + 2) / (2 * s + 1)! := by
    rw [dist_eq_norm]
    exact norm_charFun_sub_sum_le (hint (2 * s + 1 + 1) n) ht
  rw [Function.comp_apply] at h1
  have h8 := dist_triangle4 (charFun (μ n) t) (∑ k ∈ range (2 * (s + 1)),
    (k ! : ℂ)⁻¹ * (t * I) ^ k * ((∫ x, x ^ k ∂(μ n) : ℝ) : ℂ)) (∑ k ∈ range (2 * (s + 1)),
    (k ! : ℂ)⁻¹ * (t * I) ^ k * (normalMoment v k : ℝ)) (exp (-(v * t ^ 2 / 2 : ℝ) : ℂ))
  exact h8.trans_lt (by linarith [h7.trans_lt h6])



theorem tendsto_gaussianReal_of_moments {μ : ℕ → ProbabilityMeasure ℝ} {v : ℝ≥0}
    (hint : ∀ r n : ℕ, MemLp id r (μ n : Measure ℝ))
    (h : ∀ r : ℕ, Tendsto (fun n => ∫ x, x ^ r ∂(μ n : Measure ℝ)) atTop (𝓝 (normalMoment v r))) :
    Tendsto μ atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 (t : ℝ) : charFun (gaussianReal 0 v) t = exp (-(v * t ^ 2 / 2 : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  rw [Measure.coe_toProbabilityMeasure, h1]
  rcases le_total 0 t with ht | ht
  · exact tendsto_charFun_of_moments hint h ht
  · have h2 := (continuous_conj.tendsto _).comp
      (tendsto_charFun_of_moments hint h (neg_nonneg.2 ht))
    refine (h2.congr fun n => ?_).trans (le_of_eq ?_)
    · rw [Function.comp_apply, ← charFun_neg, neg_neg]
    · rw [← exp_conj, neg_sq, map_neg, conj_ofReal]

end Method

end CovarianceLoss.ChungLimit
