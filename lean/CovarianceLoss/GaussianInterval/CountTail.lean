import CovarianceLoss.GaussianInterval.BetaTail
import CovarianceLoss.GaussianInterval.TriggerContiguity
import Mathlib.Analysis.Complex.ExponentialBounds










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {A : Set E}
  [DecidablePred (· ∈ A)]

omit [MeasurableSpace E] in
theorem half_pow_hitCount {n : ℕ} (x : Fin n → E) :
    (1 / 2 : ℝ) ^ hitCount A x = ∏ i, if x i ∈ A then (1 / 2 : ℝ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hitCount]

 
theorem integral_half_pow_hitCount (hA : MeasurableSet A) (n : ℕ) :
    ∫ x, (1 / 2 : ℝ) ^ hitCount A x ∂(Measure.pi fun _ : Fin n => P) =
      (1 - P.real A / 2) ^ n := by
  have h1 : ∫ y, (if y ∈ A then (1 / 2 : ℝ) else 1) ∂P = 1 - P.real A / 2 := by
    have h2 : (fun y => if y ∈ A then (1 / 2 : ℝ) else 1) =
        fun y => 1 - A.indicator (fun _ => (1 / 2 : ℝ)) y := by
      funext y
      by_cases h : y ∈ A
      · rw [ite_eq_left h, indicator_of_mem h]
        norm_num
      · rw [ite_eq_right h, indicator_of_notMem h, sub_zero]
    rw [h2, integral_sub (integrable_const _) ((integrable_const _).indicator hA), integral_const,
      probReal_univ, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul]
    ring
  simp only [half_pow_hitCount]
  rw [integral_fintype_prod_eq_pow (fun y => if y ∈ A then (1 / 2 : ℝ) else 1), h1,
    Fintype.card_fin]

 
theorem real_hitCount_le (hA : MeasurableSet A) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P).real {x | (hitCount A x : ℝ) ≤ n * P.real A / 2} ≤
      Real.exp (-(n * P.real A / 8)) := by
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set p := P.real A with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set c : ℝ := Real.exp (-(n * p / 2 * Real.log 2)) with hc
  have hint : Integrable (fun x => (1 / 2 : ℝ) ^ hitCount A x) μ := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · have h1 : Measurable fun k : ℕ => (1 / 2 : ℝ) ^ k := measurable_of_countable _
      exact (h1.comp (measurable_hitCount hA n)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : {x : Fin n → E | (hitCount A x : ℝ) ≤ n * p / 2} ⊆
      {x | c ≤ (1 / 2 : ℝ) ^ hitCount A x} := by
    intro x hx
    have h1 : (1 / 2 : ℝ) ^ hitCount A x = Real.exp (-(hitCount A x * Real.log 2)) := by
      rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ hitCount A x),
        ← Real.exp_neg, Real.log_pow]
    change c ≤ _
    rw [h1, hc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx
      (Real.log_nonneg one_le_two)))
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x =>
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ hitCount A x)) hint c
  rw [integral_half_pow_hitCount P hA n, ← hp] at h2
  have hc0 : 0 < c := Real.exp_pos _
  have h3 : (1 - p / 2) ^ n ≤ Real.exp (-(n * p / 2)) := by
    have h4 : 1 - p / 2 ≤ Real.exp (-(p / 2)) := by
      have := Real.add_one_le_exp (-(p / 2))
      linarith
    refine (pow_le_pow_left₀ (by linarith) h4 n).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h5 : μ.real {x | c ≤ (1 / 2 : ℝ) ^ hitCount A x} ≤
      Real.exp (-(n * p / 2)) / c := by
    rw [le_div_iff₀ hc0, mul_comm]
    exact h2.trans h3
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (h5.trans ?_)
  rw [hc, ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h7 : 0 ≤ n * p := mul_nonneg hn0 hp0
  nlinarith

 
theorem infinitePi_real_hitCount_le (hA : MeasurableSet A) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | (hitCount A (samplePrefix n ω) : ℝ) ≤ n * P.real A / 2} ≤
        Real.exp (-(n * P.real A / 8)) := by
  have h1 : MeasurableSet {x : Fin n → E | (hitCount A x : ℝ) ≤ n * P.real A / 2} :=
    measurableSet_le (measurable_from_nat.comp (measurable_hitCount hA n)) measurable_const
  have h2 := real_hitCount_le P hA n
  rw [← map_samplePrefix P n, map_measureReal_apply (measurable_samplePrefix n) h1] at h2
  exact h2

end CovarianceLoss.GaussianInterval
