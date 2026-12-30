import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

private theorem norm_ofReal_mul_I (y : ℝ) : ‖(y : ℂ) * Complex.I‖ = |y| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

 
theorem norm_cexp_sub_linear_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ 3 * y ^ 2 := by
  rcases le_or_gt |y| 1 with hy | hy
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := (y : ℂ) * Complex.I)
      (by rwa [norm_ofReal_mul_I])
    rw [norm_ofReal_mul_I, sq_abs] at h
    nlinarith [sq_nonneg y]
  · have h1 : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ 1 + 1 + |y| := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
      · rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      · rw [norm_ofReal_mul_I]
    nlinarith [sq_abs y]

 
theorem norm_cexp_sub_quadratic_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ 4 * |y| ^ 3 := by
  rcases le_or_gt |y| 1 with hy | hy
  · have h := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rwa [norm_ofReal_mul_I])
      (n := 3) (by norm_num)
    have he : Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2 =
        Complex.exp (y * Complex.I) -
          ∑ m ∈ Finset.range 3, ((y : ℂ) * Complex.I) ^ m / m.factorial := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_pow,
        Complex.I_sq, Nat.factorial]
      push_cast
      ring
    rw [he]
    refine h.trans ?_
    rw [norm_ofReal_mul_I]
    have h3 : 0 ≤ |y| ^ 3 := by positivity
    have hf : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 4 := by
      norm_num [Nat.factorial]
    calc |y| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹)
        ≤ |y| ^ 3 * 4 := mul_le_mul_of_nonneg_left hf h3
      _ = 4 * |y| ^ 3 := by ring
  · have h1 : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤
        1 + 1 + |y| + |y| ^ 2 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans ?_) ?_)) ?_)
      · rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      · rw [norm_ofReal_mul_I]
      · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        norm_num
    have h2 : |y| ^ 2 ≤ |y| ^ 3 := pow_le_pow_right₀ hy.le (by norm_num)
    have h3 : |y| ≤ |y| ^ 3 := by simpa using pow_le_pow_right₀ hy.le (show 1 ≤ 3 by norm_num)
    have h4 : 1 ≤ |y| ^ 3 := one_le_pow₀ hy.le
    linarith

 
theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hB : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have he : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, b i + a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hB
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) haj).trans ih'



theorem norm_prod_one_add_sub_exp_le {ι : Type*} (s : Finset ι) {w : ι → ℂ}
    (h1 : ∀ i ∈ s, ‖1 + w i‖ ≤ 1) (h2 : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖∏ i ∈ s, (1 + w i) - Complex.exp (∑ i ∈ s, w i)‖ ≤ ∑ i ∈ s, ‖w i‖ ^ 2 := by
  rw [Complex.exp_sum]
  refine (norm_prod_sub_prod_le_sum s h1 fun i hi => ?_).trans (Finset.sum_le_sum fun i hi => ?_)
  · rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h := (Complex.re_le_norm (1 + w i)).trans (h1 i hi)
    rw [Complex.add_re, Complex.one_re] at h
    linarith
  · have h := Complex.norm_exp_sub_one_sub_id_le (h2 i hi)
    rw [← norm_neg]
    convert h using 2
    ring

section Array

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {Ω : ∀ n, ι n → Type*}
  [∀ n i, MeasurableSpace (Ω n i)] {Q : ∀ n i, Measure (Ω n i)}
  [∀ n i, IsProbabilityMeasure (Q n i)] {Z : ∀ n i, Ω n i → ℝ}

private theorem integrable_cexp {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (hZ : Measurable Z) (t : ℝ) :
    Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I)) Q := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

private theorem increment_linear {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (hZ : Measurable Z) (h3 : MemLp Z 3 Q)
    (hmean : ∫ x, Z x ∂Q = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1‖ ≤
      3 * t ^ 2 * ∫ x, Z x ^ 2 ∂Q := by
  have h1 : Integrable Z Q := h3.integrable (by norm_num)
  have h2 : Integrable (fun x => Z x ^ 2) Q := (h3.mono_exponent (by norm_num)).integrable_sq
  have hc := integrable_cexp (Q := Q) hZ t
  have hl : Integrable (fun x => ((t * Z x : ℝ) : ℂ) * Complex.I) Q :=
    ((h1.const_mul t).ofReal).mul_const _
  have hc1 : Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1) Q :=
    hc.sub (integrable_const _)
  have he : (∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 =
      ∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q := by
    rw [integral_sub hc1 hl, integral_sub hc (integrable_const _),
      integral_mul_const, integral_complex_ofReal, integral_const_mul, hmean]
    simp
  rw [he]
  calc ‖∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q‖
      ≤ ∫ x, 3 * (t * Z x) ^ 2 ∂Q := by
        refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => norm_cexp_sub_linear_le _)
        simp only [mul_pow]
        exact (h2.const_mul _).const_mul _
    _ = 3 * t ^ 2 * ∫ x, Z x ^ 2 ∂Q := by
        simp only [mul_pow]
        rw [integral_const_mul, integral_const_mul, mul_assoc]

private theorem increment_quadratic {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (hZ : Measurable Z) (h3 : MemLp Z 3 Q)
    (hmean : ∫ x, Z x ∂Q = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 +
      ((t ^ 2 / 2 * ∫ x, Z x ^ 2 ∂Q : ℝ) : ℂ)‖ ≤ 4 * |t| ^ 3 * ∫ x, |Z x| ^ 3 ∂Q := by
  have h1 : Integrable Z Q := h3.integrable (by norm_num)
  have h2 : Integrable (fun x => Z x ^ 2) Q := (h3.mono_exponent (by norm_num)).integrable_sq
  have h3' : Integrable (fun x => |Z x| ^ 3) Q := by
    have h := MemLp.integrable_norm_pow (p := 3) (by exact_mod_cast h3) (by norm_num)
    simpa only [Real.norm_eq_abs] using h
  have hc := integrable_cexp (Q := Q) hZ t
  have hl : Integrable (fun x => ((t * Z x : ℝ) : ℂ) * Complex.I) Q :=
    ((h1.const_mul t).ofReal).mul_const _
  have hq : Integrable (fun x => ((t * Z x : ℝ) : ℂ) ^ 2 / 2) Q := by
    have h : (fun x => ((t * Z x : ℝ) : ℂ) ^ 2 / 2) =
        fun x => ((t ^ 2 / 2 * Z x ^ 2 : ℝ) : ℂ) := by
      funext x
      push_cast
      ring
    rw [h]
    exact (h2.const_mul _).ofReal
  have hc1 : Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1) Q :=
    hc.sub (integrable_const _)
  have hc2 : Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
      ((t * Z x : ℝ) : ℂ) * Complex.I) Q := hc1.sub hl
  have he : (∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 +
      ((t ^ 2 / 2 * ∫ x, Z x ^ 2 ∂Q : ℝ) : ℂ) =
      ∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I + ((t * Z x : ℝ) : ℂ) ^ 2 / 2) ∂Q := by
    rw [integral_add hc2 hq, integral_sub hc1 hl, integral_sub hc (integrable_const _),
      integral_mul_const, integral_complex_ofReal, integral_const_mul, hmean]
    have h : (fun x => ((t * Z x : ℝ) : ℂ) ^ 2 / 2) =
        fun x => ((t ^ 2 / 2 * Z x ^ 2 : ℝ) : ℂ) := by
      funext x
      push_cast
      ring
    rw [h, integral_complex_ofReal, integral_const_mul]
    simp
  rw [he]
  calc ‖∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I + ((t * Z x : ℝ) : ℂ) ^ 2 / 2) ∂Q‖
      ≤ ∫ x, 4 * |t * Z x| ^ 3 ∂Q := by
        refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => norm_cexp_sub_quadratic_le _)
        simp only [abs_mul, mul_pow]
        exact (h3'.const_mul _).const_mul _
    _ = 4 * |t| ^ 3 * ∫ x, |Z x| ^ 3 ∂Q := by
        simp only [abs_mul, mul_pow]
        rw [integral_const_mul, integral_const_mul, mul_assoc]

private theorem norm_characteristic_le_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (t : ℝ) :
    ‖∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp

 
theorem charFun_rowSum {κ : Type*} [Fintype κ] {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)] {Z : ∀ i, Ω i → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (t : ℝ) :
    charFun ((Measure.pi Q).map fun x => ∑ i, Z i (x i)) t =
      ∏ i, ∫ x, Complex.exp (((t * Z i x : ℝ) : ℂ) * Complex.I) ∂(Q i) := by
  have hS : Measurable fun x : ∀ i, Ω i => ∑ i, Z i (x i) :=
    Finset.measurable_fun_sum _ fun i _ => (hZ i).comp (measurable_pi_apply i)
  rw [charFun_apply_real, integral_map hS.aemeasurable (by fun_prop),
    ← integral_fintype_prod_eq_prod
      (f := fun i x => Complex.exp (((t * Z i x : ℝ) : ℂ) * Complex.I))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← Complex.exp_sum, ← Finset.sum_mul]
  congr 2
  push_cast
  rw [Finset.mul_sum]





theorem tendsto_rowSum_gaussianReal (hZ : ∀ n i, Measurable (Z n i))
    (h3 : ∀ n i, MemLp (Z n i) 3 (Q n i)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {v : ℝ≥0}
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ x, Z n i x ∂(Q n i) = 0)
    (hsmall : ∀ᶠ n in atTop, ∀ i, ∫ x, Z n i x ^ 2 ∂(Q n i) ≤ c n)
    (hthird : ∀ᶠ n in atTop, ∀ i, ∫ x, |Z n i x| ^ 3 ∂(Q n i) ≤ c n * ∫ x, Z n i x ^ 2 ∂(Q n i))
    (hvar : Tendsto (fun n => ∑ i, ∫ x, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((Measure.pi (Q n)).map fun x => ∑ i, Z n i (x i)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  simp only [charFun_rowSum (hZ _)]
  set s : ∀ n, ι n → ℝ := fun n i => ∫ x, Z n i x ^ 2 ∂(Q n i) with hs
  set w : ∀ n, ι n → ℂ :=
    fun n i => (∫ x, Complex.exp (((t * Z n i x : ℝ) : ℂ) * Complex.I) ∂(Q n i)) - 1 with hw
  have hs0 : ∀ n i, 0 ≤ s n i := fun n i => integral_nonneg fun x => sq_nonneg _
  have hSc : Tendsto (fun n => c n * ∑ i, s n i) atTop (𝓝 0) := by simpa using hc.mul hvar
  have hsum : Tendsto (fun n => ∑ i, w n i) atTop
      (𝓝 (((-(t ^ 2 / 2 * v) : ℝ)) : ℂ)) := by
    have h1 : Tendsto (fun n => ∑ i, w n i + ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => 4 * |t| ^ 3 * (c n * ∑ i, s n i)) ?_
        (by simpa using hSc.const_mul (4 * |t| ^ 3))
      filter_upwards [hmean, hthird] with n h0 h3'
      have he : ∑ i, w n i + ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ) =
          ∑ i, (w n i + ((t ^ 2 / 2 * s n i : ℝ) : ℂ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        push_cast
        rfl
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖w n i + ((t ^ 2 / 2 * s n i : ℝ) : ℂ)‖
          ≤ ∑ i, 4 * |t| ^ 3 * (c n * s n i) := Finset.sum_le_sum fun i _ =>
            (increment_quadratic (hZ n i) (h3 n i) (h0 i) t).trans
              (mul_le_mul_of_nonneg_left (h3' i) (by positivity))
        _ = 4 * |t| ^ 3 * (c n * ∑ i, s n i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : Tendsto (fun n => ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ)) atTop
        (𝓝 ((t ^ 2 / 2 * v : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hvar.const_mul _)
    have h3 := h1.sub h2
    simpa using h3
  have hsq : Tendsto (fun n => ∑ i, ‖w n i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n => 9 * t ^ 4 * (c n * ∑ i, s n i))
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
      (by simpa using hSc.const_mul (9 * t ^ 4))
    filter_upwards [hmean, hsmall] with n h0 h2
    calc ∑ i, ‖w n i‖ ^ 2 ≤ ∑ i, 9 * t ^ 4 * (c n * s n i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := increment_linear (hZ n i) (h3 n i) (h0 i) t
          calc ‖w n i‖ ^ 2 ≤ (3 * t ^ 2 * s n i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
            _ = 9 * t ^ 4 * (s n i * s n i) := by ring
            _ ≤ 9 * t ^ 4 * (c n * s n i) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right (h2 i) (hs0 n i)
      _ = 9 * t ^ 4 * (c n * ∑ i, s n i) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hdiff : Tendsto (fun n => ∏ i, (1 + w n i) - Complex.exp (∑ i, w n i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq
    have hc1 : Tendsto (fun n => 3 * t ^ 2 * c n) atTop (𝓝 0) := by
      simpa using hc.const_mul (3 * t ^ 2)
    filter_upwards [hmean, hsmall, hc1.eventually (eventually_le_nhds zero_lt_one)]
      with n h0 h2 hcn
    refine norm_prod_one_add_sub_exp_le _ (fun i _ => ?_) fun i _ => ?_
    · rw [hw, add_sub_cancel]
      exact norm_characteristic_le_one t
    · refine (increment_linear (hZ n i) (h3 n i) (h0 i) t).trans (le_trans ?_ hcn)
      exact mul_le_mul_of_nonneg_left (h2 i) (by positivity)
  have hexp : Tendsto (fun n => Complex.exp (∑ i, w n i)) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ))) :=
    (Complex.continuous_exp.tendsto _).comp hsum
  have hfin := hdiff.add hexp
  rw [charFun_gaussianReal]
  have he : Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ) =
      Complex.exp (t * (0 : ℝ) * Complex.I - (v : ℝ≥0) * t ^ 2 / 2) := by
    congr 1
    push_cast
    ring
  rw [← he]
  refine (hfin.congr fun n => ?_).trans (by rw [zero_add])
  rw [sub_add_cancel]
  exact Finset.prod_congr rfl fun i _ => by rw [hw, add_sub_cancel]

end Array

end CovarianceLoss.GaussianInterval
