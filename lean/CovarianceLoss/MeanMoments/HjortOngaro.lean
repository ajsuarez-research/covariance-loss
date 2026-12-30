import CovarianceLoss.MeanMoments.Contraction
import CovarianceLoss.AffineMoments
import CovarianceLoss.GaussianInterval.LoCoupling
import CovarianceLoss.Ferguson.DirichletProcess






















































open MeasureTheory ProbabilityTheory
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {f : E → ℝ}



theorem integrable_pow_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ} {n k : ℕ} (hg : MemLp g n ν) (hk : k ≤ n) :
    Integrable (fun a ↦ g a ^ k) ν := by
  have h1 : MemLp g k ν := hg.mono_exponent (by exact_mod_cast hk)
  refine h1.integrable_norm_pow'.mono' (h1.aestronglyMeasurable.pow k) (ae_of_all _ fun a ↦ ?_)
  rw [norm_pow]





theorem stickMean_pow_eq_sum (hs : 0 < s) (hf : Measurable f) {n : ℕ} (hi : MemLp f n q) :
    ∫ p, (∫ x, f x ∂(p : Measure E)) ^ n ∂stickLaw s hs q =
      ∑ j ∈ Finset.range (n + 1), mixCoeff s n j *
        (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) * ∫ x, f x ^ (n - j) ∂q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : mixCoeff s 0 0 = 1 := by
      rw [mixCoeff_diag hs 0, Nat.cast_zero, add_zero, div_self hs.ne']
    simp [h]
  have hY : StronglyMeasurable fun p : ProbabilityMeasure E ↦ ∫ x, f x ∂(p : Measure E) :=
    hf.stronglyMeasurable.integral_kernel (κ := evaluation E)
  have hYn : MemLp (fun p : ProbabilityMeasure E ↦ ∫ x, f x ∂(p : Measure E)) n
      (stickLaw s hs q) :=
    memLp_stickMean hs (by exact_mod_cast hn) (ENNReal.natCast_ne_top n) hi
  have hYk (k : ℕ) (hk : k ≤ n) :
      Integrable (fun p : ProbabilityMeasure E ↦ (∫ x, f x ∂(p : Measure E)) ^ k)
        (stickLaw s hs q) := integrable_pow_of_memLp hYn hk
  have hfk (k : ℕ) (hk : k ≤ n) : Integrable (fun x ↦ f x ^ k) q := integrable_pow_of_memLp hi hk
  have hf1 : Integrable f q := by simpa using hfk 1 hn
  have hae := ae_integrable_stickLaw_of_integrable hs hf1
  refine (stick_refresh_integral hs (hY.measurable.pow_const n) (hYk n le_rfl)).trans ?_
  have key : ∀ᵐ w ∂betaMeasure s 1,
      (∫ x, ∫ p, (∫ y, f y ∂(refresh ((w, x), p) : Measure E)) ^ n ∂stickLaw s hs q ∂q) =
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) *
          (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) * ∫ x, f x ^ (n - j) ∂q) *
            (w ^ j * (1 - w) ^ (n - j)) := by
    filter_upwards [beta_open_interval s 1] with w hw
    have h1 (x : E) :
        (∫ p, (∫ y, f y ∂(refresh ((w, x), p) : Measure E)) ^ n ∂stickLaw s hs q) =
          ∑ j ∈ Finset.range (n + 1), (w ^ j * (1 - w) ^ (n - j) * n.choose j *
            ∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) * f x ^ (n - j) := by
      have hr : Integrable f (atom x : Measure E) :=
        integrable_dirac' hf.stronglyMeasurable eNorm_lt_top
      have hd : ∫ y, f y ∂(atom x : Measure E) = f x := integral_dirac' f x hf.stronglyMeasurable
      have h2 : ∀ᵐ p : ProbabilityMeasure E ∂stickLaw s hs q,
          (∫ y, f y ∂(refresh ((w, x), p) : Measure E)) ^ n =
            ∑ j ∈ Finset.range (n + 1), (w ^ j * (1 - w) ^ (n - j) * n.choose j *
              f x ^ (n - j)) * (∫ x, f x ∂(p : Measure E)) ^ j := by
        filter_upwards [hae] with p hp
        change (∫ y, f y ∂(combine w p (atom x) : Measure E)) ^ n = _
        rw [integral_combine hw hp hr, hd, smul_eq_mul, smul_eq_mul, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, mul_pow]
        ring
      rw [integral_congr_ae h2, integral_finsetSum _ fun j hj ↦
        (hYk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun j _ ↦ (hfk (n - j) (Nat.sub_le n j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [integral_congr_ae key, integral_finsetSum _ fun j _ ↦
    (beta_power_integrable hs j (n - j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, beta_mixed_moment hs (by norm_num : (0 : ℝ) < 1), mixCoeff]
  ring

 
theorem affineTest_mean (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    AffineTest (fun p : ProbabilityMeasure E ↦ ∫ x, f x ∂(p : Measure E)) B := by
  have hb' : ∀ x, ‖f x‖ ≤ B := hb
  have hi (p : ProbabilityMeasure E) : Integrable f (p : Measure E) :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb')
  refine ⟨(hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable, fun p ↦ ?_,
    fun w hw m r ↦ ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := (p : Measure E)) (ae_of_all _ hb')
    rwa [probReal_univ, mul_one] at h
  · simpa using integral_combine hw (hi m) (hi r)



theorem stickMean_mixes (hs : 0 < s) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Mixes s (fun n ↦ ∫ p, (∫ x, f x ∂(p : Measure E)) ^ n ∂stickLaw s hs q)
      (fun n ↦ ∫ x, f x ^ n ∂q)
      (fun n ↦ ∫ p, (∫ x, f x ∂(p : Measure E)) ^ n ∂stickLaw s hs q) := by
  have hd (x : E) : ∫ y, f y ∂(atom x : Measure E) = f x :=
    integral_dirac' f x hf.stronglyMeasurable
  intro n
  have hn := (affineTest_mean hf hb).stickLaw_mixes hs q n
  simp only [moment, Function.comp_def, Pi.pow_apply, hd] at hn
  exact hn



theorem stickMean_pow_succ (hs : 0 < s) (hf : Measurable f) {n : ℕ}
    (hi : MemLp f (n + 1 : ℕ) q) :
    ∫ p, (∫ x, f x ∂(p : Measure E)) ^ (n + 1) ∂stickLaw s hs q =
      ∑ j ∈ Finset.range (n + 1), mixCoeff s n j *
        (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) *
          ∫ x, f x ^ (n + 1 - j) ∂q := by
  have h := stickMean_pow_eq_sum hs hf hi
  rw [Finset.sum_range_succ, mixCoeff_diag hs (n + 1), Nat.sub_self] at h
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have hd : (0 : ℝ) < s + (n + 1 : ℕ) := by positivity
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∑ j ∈ Finset.range (n + 1), mixCoeff s (n + 1) j *
      (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) * ∫ x, f x ^ (n + 1 - j) ∂q =
        ((n + 1 : ℕ) : ℝ) / (s + (n + 1 : ℕ)) * ∑ j ∈ Finset.range (n + 1), mixCoeff s n j *
          (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) *
            ∫ x, f x ^ (n + 1 - j) ∂q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mixCoeff_next hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  rw [hsum] at h
  generalize (∫ p, (∫ x, f x ∂(p : Measure E)) ^ (n + 1) ∂stickLaw s hs q) = m at h ⊢
  generalize (∑ j ∈ Finset.range (n + 1), mixCoeff s n j *
    (∫ p, (∫ x, f x ∂(p : Measure E)) ^ j ∂stickLaw s hs q) *
      ∫ x, f x ^ (n + 1 - j) ∂q) = S at h ⊢
  have h2 : (s + (n + 1 : ℕ)) * m = ((n + 1 : ℕ) : ℝ) * S + s * m := by
    calc (s + (n + 1 : ℕ)) * m
        = (s + (n + 1 : ℕ)) * (((n + 1 : ℕ) : ℝ) / (s + (n + 1 : ℕ)) * S +
          s / (s + (n + 1 : ℕ)) * m) := by rw [← h]
      _ = ((n + 1 : ℕ) : ℝ) * S + s * m := by field_simp
  apply mul_left_cancel₀ hn
  linear_combination h2



theorem mixCoeff_eq_div (hs : 0 < s) {j n : ℕ} (hj : j ≤ n) :
    mixCoeff s n j = n.factorial / (ascPochhammer ℝ n).eval (s + 1) *
      ((ascPochhammer ℝ j).eval s / j.factorial) := by
  have h := momentScale_mix hs hj
  have h1 : (0 : ℝ) < (ascPochhammer ℝ n).eval (s + 1) := ascPochhammer_pos n _ (by positivity)
  simp only [momentScale] at h
  rw [← h]
  field_simp





theorem hjortOngaro (hs : 0 < s) (hf : Measurable f) {n : ℕ} (hn : n ≠ 0) (hi : MemLp f n q) :
    ∫ p, (∫ x, f x ∂(p : Measure E)) ^ n ∂stickLaw s hs q =
      (n - 1).factorial / (ascPochhammer ℝ (n - 1)).eval (s + 1) *
        ∑ k ∈ Finset.range n, (ascPochhammer ℝ k).eval s *
          ((∫ p, (∫ x, f x ∂(p : Measure E)) ^ k ∂stickLaw s hs q) / k.factorial) *
            ∫ x, f x ^ (n - k) ∂q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [stickMean_pow_succ hs hf hi, Finset.mul_sum, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mixCoeff_eq_div hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  ring



theorem hjortOngaro_sum (hs : 0 < s) (hf : Measurable f) {n : ℕ} (hi : MemLp f n q) :
    (ascPochhammer ℝ n).eval (s + 1) *
        (∫ p, (∫ x, f x ∂(p : Measure E)) ^ n ∂stickLaw s hs q) / n.factorial =
      ∑ k ∈ Finset.range (n + 1), (ascPochhammer ℝ k).eval s *
        ((∫ p, (∫ x, f x ∂(p : Measure E)) ^ k ∂stickLaw s hs q) / k.factorial) *
          ∫ x, f x ^ (n - k) ∂q := by
  have h1 : (0 : ℝ) < (ascPochhammer ℝ n).eval (s + 1) := ascPochhammer_pos n _ (by positivity)
  rw [stickMean_pow_eq_sum hs hf hi, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mixCoeff_eq_div hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  field_simp

 
theorem eval_ascPochhammer_two (x : ℝ) : (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]

 
theorem eval_ascPochhammer_three (x : ℝ) :
    (ascPochhammer ℝ 3).eval x = x * (x + 1) * (x + 2) := by
  rw [ascPochhammer_succ_eval, eval_ascPochhammer_two, Nat.cast_ofNat]




theorem stickMean_pow_two (hs : 0 < s) (hf : Measurable f) (hi : MemLp f 2 q) :
    (s + 1) * ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 2 ∂stickLaw s hs q =
      ∫ x, f x ^ 2 ∂q + s * (∫ x, f x ∂q) ^ 2 := by
  have h := hjortOngaro hs hf (n := 2) two_ne_zero (by exact_mod_cast hi)
  have h1 : ∫ p, (∫ x, f x ∂(p : Measure E)) ∂stickLaw s hs q = ∫ x, f x ∂q :=
    stick_feature_mean hs (hi.integrable one_le_two)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero, ascPochhammer_one,
    Polynomial.eval_one, Polynomial.eval_X, pow_zero, pow_one, integral_const, probReal_univ,
    smul_eq_mul, mul_one, div_one, one_mul, h1] at h
  have hp : 0 < s + 1 := by positivity
  rw [h]
  field_simp



theorem stickMean_pow_three (hs : 0 < s) (hf : Measurable f) (hi : MemLp f 3 q) :
    (s + 1) * (s + 2) * ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 3 ∂stickLaw s hs q =
      2 * ∫ x, f x ^ 3 ∂q + 3 * s * (∫ x, f x ∂q) * ∫ x, f x ^ 2 ∂q +
        s ^ 2 * (∫ x, f x ∂q) ^ 3 := by
  have h := hjortOngaro hs hf (n := 3) (by norm_num) (by exact_mod_cast hi)
  have hi2 : MemLp f 2 q := hi.mono_exponent (by norm_num)
  have h1 : ∫ p, (∫ x, f x ∂(p : Measure E)) ∂stickLaw s hs q = ∫ x, f x ∂q :=
    stick_feature_mean hs (hi2.integrable one_le_two)
  have hp : 0 < s + 1 := by positivity
  have h2 : ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 2 ∂stickLaw s hs q =
      (∫ x, f x ^ 2 ∂q + s * (∫ x, f x ∂q) ^ 2) / (s + 1) := by
    rw [eq_div_iff hp.ne', mul_comm]
    exact stickMean_pow_two hs hf hi2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial_two, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_zero, ascPochhammer_one, eval_ascPochhammer_two, Polynomial.eval_one,
    Polynomial.eval_X, pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
    div_one, one_mul, h1, h2] at h
  rw [h]
  field_simp
  ring




theorem stickMean_pow_four (hs : 0 < s) (hf : Measurable f) (hi : MemLp f 4 q) :
    (s + 1) * (s + 2) * (s + 3) * ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 4 ∂stickLaw s hs q =
      6 * ∫ x, f x ^ 4 ∂q + 8 * s * (∫ x, f x ∂q) * ∫ x, f x ^ 3 ∂q +
        3 * s * (∫ x, f x ^ 2 ∂q) ^ 2 + 6 * s ^ 2 * (∫ x, f x ∂q) ^ 2 * ∫ x, f x ^ 2 ∂q +
          s ^ 3 * (∫ x, f x ∂q) ^ 4 := by
  have h := hjortOngaro hs hf (n := 4) (by norm_num) (by exact_mod_cast hi)
  have hi3 : MemLp f 3 q := hi.mono_exponent (by norm_num)
  have hi2 : MemLp f 2 q := hi.mono_exponent (by norm_num)
  have h1 : ∫ p, (∫ x, f x ∂(p : Measure E)) ∂stickLaw s hs q = ∫ x, f x ∂q :=
    stick_feature_mean hs (hi2.integrable one_le_two)
  have hp : 0 < s + 1 := by positivity
  have hp2 : 0 < s + 2 := by positivity
  have h2 : ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 2 ∂stickLaw s hs q =
      (∫ x, f x ^ 2 ∂q + s * (∫ x, f x ∂q) ^ 2) / (s + 1) := by
    rw [eq_div_iff hp.ne', mul_comm]
    exact stickMean_pow_two hs hf hi2
  have h3 : ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 3 ∂stickLaw s hs q =
      (2 * ∫ x, f x ^ 3 ∂q + 3 * s * (∫ x, f x ∂q) * ∫ x, f x ^ 2 ∂q +
        s ^ 2 * (∫ x, f x ∂q) ^ 3) / ((s + 1) * (s + 2)) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact stickMean_pow_three hs hf hi3
  have e6 : Nat.factorial 3 = 6 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, e6,
    Nat.factorial_two, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_zero, ascPochhammer_one, eval_ascPochhammer_two, eval_ascPochhammer_three,
    Polynomial.eval_one, Polynomial.eval_X, pow_zero, pow_one, integral_const, probReal_univ,
    smul_eq_mul, mul_one, div_one, one_mul, h1, h2, h3] at h
  rw [h]
  field_simp
  ring





theorem stickMean_centered_fourth (hs : 0 < s) (hf : Measurable f) (hi : MemLp f 4 q)
    (hc : ∫ x, f x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) * ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 4 ∂stickLaw s hs q =
      3 * s * (∫ x, f x ^ 2 ∂q) ^ 2 + 6 * ∫ x, f x ^ 4 ∂q := by
  rw [stickMean_pow_four hs hf hi, hc]
  ring



theorem stickMean_sub_fourth (hs : 0 < s) (hf : Measurable f) (hi : MemLp f 4 q) :
    (s + 1) * (s + 2) * (s + 3) *
        ∫ p, (∫ x, f x ∂(p : Measure E) - ∫ x, f x ∂q) ^ 4 ∂stickLaw s hs q =
      3 * s * (∫ x, (f x - ∫ y, f y ∂q) ^ 2 ∂q) ^ 2 + 6 * ∫ x, (f x - ∫ y, f y ∂q) ^ 4 ∂q := by
  have hi1 : Integrable f q := hi.integrable (by norm_num)
  have h0 : ∫ x, (f x - ∫ y, f y ∂q) ∂q = 0 := by
    rw [integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  rw [← stickMean_centered_fourth hs (hf.sub_const _) (hi.sub (memLp_const _)) h0]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_stickLaw_of_integrable hs hi1] with p hp
  rw [integral_sub hp (integrable_const _), integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure q] in


theorem integral_integral_inner_sq_real (f : E → ℝ) :
    ∫ x, ∫ y, ⟪f x, f y⟫ ^ 2 ∂q ∂q = (∫ x, f x ^ 2 ∂q) ^ 2 := by
  simp only [RCLike.inner_apply, conj_trivial, mul_pow, integral_mul_const, integral_const_mul]
  ring




theorem stick_centered_fourth_real (hs : 0 < s) (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hc : ∫ x, f x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) * ∫ p, (∫ x, f x ∂(p : Measure E)) ^ 4 ∂stickLaw s hs q =
      3 * s * (∫ x, f x ^ 2 ∂q) ^ 2 + 6 * ∫ x, f x ^ 4 ∂q := by
  have h := stick_centered_fourth (X := f) hs hf.stronglyMeasurable hb hc
  have e4 (a : ℝ) : ‖a‖ ^ 4 = a ^ 4 := by
    rw [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) a
  have e2 (a : ℝ) : ‖a‖ ^ 2 = a ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  simp only [e4, e2, integral_integral_inner_sq_real] at h
  rw [h]
  ring



theorem integral_abs_stickMean_pow_le (hs : 0 < s) (hf : Measurable f) {n : ℕ} (hn : n ≠ 0)
    (hi : MemLp f n q) :
    ∫ p, |∫ x, f x ∂(p : Measure E)| ^ n ∂stickLaw s hs q ≤ ∫ x, |f x| ^ n ∂q := by
  have h1 : Integrable (fun x ↦ ‖f x‖ ^ (n : ℝ)) q := by
    simpa using hi.integrable_norm_rpow (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
  have h := integral_norm_stickMean_rpow_le hs hf.aestronglyMeasurable (r := n)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn) h1
  simpa [Real.rpow_natCast] using h

end CovarianceLoss.Dirichlet

namespace CovarianceLoss.Ferguson

open CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {q : Measure E}
  [IsProbabilityMeasure q] {s : ℝ} {f : E → ℝ} {μ : Measure (ProbabilityMeasure E)}



theorem IsDirichletProcess.hjortOngaro (hs : 0 < s)
    (hμ : IsDirichletProcess (ENNReal.ofReal s • q) μ) (hf : Measurable f) {n : ℕ} (hn : n ≠ 0)
    (hi : MemLp f n q) :
    ∫ P, (∫ x, f x ∂(P : Measure E)) ^ n ∂μ =
      (n - 1).factorial / (ascPochhammer ℝ (n - 1)).eval (s + 1) *
        ∑ k ∈ Finset.range n, (ascPochhammer ℝ k).eval s *
          ((∫ P, (∫ x, f x ∂(P : Measure E)) ^ k ∂μ) / k.factorial) * ∫ x, f x ^ (n - k) ∂q := by
  obtain rfl : μ = stickLaw s hs q := hμ.eq (isDirichletProcess_stickLaw hs q)
  exact Dirichlet.hjortOngaro hs hf hn hi





theorem IsDirichletProcess.hjortOngaro_real {α : Measure ℝ} [IsProbabilityMeasure α] {t : ℝ}
    (ht : 0 < t) {μ : Measure (ProbabilityMeasure ℝ)}
    (hμ : IsDirichletProcess (ENNReal.ofReal t • α) μ) {n : ℕ} (hn : n ≠ 0)
    (hB : Integrable (fun x : ℝ ↦ |x| ^ n) α) :
    ∫ P, (∫ x, x ∂(P : Measure ℝ)) ^ n ∂μ =
      (n - 1).factorial / (ascPochhammer ℝ (n - 1)).eval (t + 1) *
        ∑ k ∈ Finset.range n, (ascPochhammer ℝ k).eval t *
          ((∫ P, (∫ x, x ∂(P : Measure ℝ)) ^ k ∂μ) / k.factorial) * ∫ x, x ^ (n - k) ∂α := by
  have hm : MemLp (fun x : ℝ ↦ x) n α := by
    rw [← integrable_norm_rpow_iff (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
      (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
    simpa [Real.rpow_natCast] using hB
  exact hμ.hjortOngaro ht measurable_id hn hm

end CovarianceLoss.Ferguson
