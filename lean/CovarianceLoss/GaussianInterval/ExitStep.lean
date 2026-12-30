import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.RepeatExit
import CovarianceLoss.GaussianInterval.StoppedLaw











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

section Scalar

theorem abs_sin_add_sub_le (u v : ℝ) :
    |Real.sin (u + v) - (Real.sin u * (1 - v ^ 2 / 2) + v * Real.cos u)| ≤ 4 * |v| ^ 3 := by
  have h3 : Real.sin (u + v) - (Real.sin u * (1 - v ^ 2 / 2) + v * Real.cos u) =
      (Complex.exp ((u : ℂ) * Complex.I) * (Complex.exp ((v : ℂ) * Complex.I) - 1 -
        (v : ℂ) * Complex.I + (v : ℂ) ^ 2 / 2)).im := by
    have h4 : Complex.exp ((v : ℂ) * Complex.I) - 1 - (v : ℂ) * Complex.I + (v : ℂ) ^ 2 / 2 =
        Complex.exp ((v : ℂ) * Complex.I) -
          (((1 - v ^ 2 / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h4, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Real.sin_add]
    ring
  rw [h3]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_cexp_sub_quadratic_le v

 
theorem abs_integral_sin_step_le {E : Type*} [MeasurableSpace E] {Q : Measure E}
    [IsProbabilityMeasure Q] {g : E → ℝ} (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (u r : ℝ) :
    |∫ y, Real.sin (u + r * (g y - ∫ t, g t ∂Q)) ∂Q -
      Real.sin u * (1 - r ^ 2 * (1 - (∫ t, g t ∂Q) ^ 2) / 2)| ≤ 4 * (2 * |r|) ^ 3 := by
  have hC (x : E) : |g x| ≤ 1 := by
    have h := hg1 x
    rw [abs_le]
    constructor <;> nlinarith
  have hgi : Integrable g Q := integrable_of_abs_le hg hC
  set c : ℝ := ∫ t, g t ∂Q with hc
  have hc1 : |c| ≤ 1 := abs_integral_le_of_abs_le hC
  have hv (y : E) : |r * (g y - c)| ≤ 2 * |r| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg r)
    exact (abs_sub _ _).trans (by linarith [hC y])
  have h2 (y : E) : Real.sin u * (1 - (r * (g y - c)) ^ 2 / 2) + r * (g y - c) * Real.cos u =
      (Real.sin u * (1 - r ^ 2 * (1 + c ^ 2) / 2) - r * c * Real.cos u) +
        (Real.sin u * r ^ 2 * c + r * Real.cos u) * g y := by
    have h3 := hg1 y
    linear_combination (-(Real.sin u * r ^ 2 / 2)) * h3
  have hpol : Integrable (fun y => Real.sin u * (1 - (r * (g y - c)) ^ 2 / 2) +
      r * (g y - c) * Real.cos u) Q := by
    simp only [h2]
    exact (integrable_const _).add (hgi.const_mul _)
  have h1 : ∫ y, (Real.sin u * (1 - (r * (g y - c)) ^ 2 / 2) + r * (g y - c) * Real.cos u) ∂Q =
      Real.sin u * (1 - r ^ 2 * (1 - c ^ 2) / 2) := by
    simp only [h2]
    rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← hc]
    ring
  have hsin : Integrable (fun y => Real.sin (u + r * (g y - c))) Q :=
    Integrable.of_bound ((Real.measurable_sin.comp (((hg.sub_const c).const_mul r).const_add
      u))).aestronglyMeasurable 1 (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
  rw [← h1, ← integral_sub hsin hpol]
  have h8 := norm_integral_le_of_norm_le_const (μ := Q) (C := 4 * (2 * |r|) ^ 3)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le
      ((abs_sin_add_sub_le u (r * (g y - c))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hv y) 3) (by norm_num))))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h8

 
noncomputable def clockStep (a n m : ℝ) : ℝ := (a + n) / ((a + m) * (a + m + 1))

variable {a n m : ℝ}

theorem clockStep_nonneg (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) : 0 ≤ clockStep a n m := by
  have : 0 ≤ m := hn.trans hm
  unfold clockStep
  positivity

theorem clockStep_eq (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) :
    (a + n) / (a + m) - (a + n) / (a + m + 1) = clockStep a n m := by
  have : 0 < a + m := by linarith
  unfold clockStep
  field_simp
  ring

theorem clockStep_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) : clockStep a n m ≤ (a + n)⁻¹ := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  rw [clockStep, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h1]
  nlinarith

theorem sq_gain_le_clockStep (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) :
    n / (a + m + 1) ^ 2 ≤ clockStep a n m := by
  have h2 : 0 < a + m := by linarith
  rw [clockStep, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : n * ((a + m) * (a + m + 1)) ≤ (a + n) * ((a + m + 1) * (a + m + 1)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity) (by positivity)
  rw [pow_two]
  exact h3

theorem clockStep_sub_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) :
    clockStep a n m - n / (a + m + 1) ^ 2 ≤ clockStep a n m * ((a + 1) / (a + n)) := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  have h3 : clockStep a n m * ((a + 1) / (a + n)) = (a + 1) / ((a + m) * (a + m + 1)) := by
    unfold clockStep
    field_simp
  have h4 : clockStep a n m - n / (a + m + 1) ^ 2 =
      (a * (a + m) + (a + n)) / ((a + m) * (a + m + 1) ^ 2) := by
    unfold clockStep
    field_simp
    ring
  rw [h3, h4, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (a * (a + m) + (a + n)) ≤ (a + 1) * (a + m + 1) := by nlinarith
  calc (a * (a + m) + (a + n)) * ((a + m) * (a + m + 1))
      ≤ (a + 1) * (a + m + 1) * ((a + m) * (a + m + 1)) := by gcongr
    _ = (a + 1) * ((a + m) * (a + m + 1) ^ 2) := by ring

theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have h := abs_exp_sub_exp_le (neg_nonpos.2 hx) (neg_nonpos.2 hy)
  rwa [Real.exp_zero, one_mul, neg_sub_neg, abs_sub_comm y x] at h

 
theorem abs_frozen_step_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) (θ x : ℝ) :
    |Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m + 1)))) * x -
      Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m)))) * x| ≤
        θ ^ 2 / 2 * clockStep a n m * |x| := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  refine (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [abs_sub_comm, ← mul_sub, clockStep_eq ha hn hm,
    abs_of_nonneg (mul_nonneg (by positivity) (clockStep_nonneg ha hn hm))]

 
theorem abs_urn_step_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) {θ x c I : ℝ} (hx : |x| ≤ 1)
    (hI : |I - x * (1 - (θ * (√n / (a + m + 1))) ^ 2 * (1 - c ^ 2) / 2)| ≤
      4 * (2 * |θ * (√n / (a + m + 1))|) ^ 3) :
    |Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m + 1)))) * I -
      Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m)))) * x| ≤
        clockStep a n m * (θ ^ 2 / 2 * ((a + 1) / (a + n) + c ^ 2) + (θ ^ 2 / 2) ^ 2 / (a + n) +
          32 * |θ| ^ 3 * (√n / (a + n))) := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  have h3 : 0 < a + m + 1 := by linarith
  set Δ := clockStep a n m with hΔ
  have hΔ0 : 0 ≤ Δ := clockStep_nonneg ha hn hm
  set l := θ ^ 2 / 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hs2 : (√n / (a + m + 1)) ^ 2 = n / (a + m + 1) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn]
  have hsplit : Real.exp (-(l * ((a + n) / (a + m)))) =
      Real.exp (-(l * ((a + n) / (a + m + 1)))) * Real.exp (-(l * Δ)) := by
    rw [← Real.exp_add, hΔ, ← clockStep_eq ha hn hm]
    congr 1
    ring
  have he1 : Real.exp (-(l * ((a + n) / (a + m + 1)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hv : (θ * (√n / (a + m + 1))) ^ 2 * (1 - c ^ 2) / 2 =
      l * (n / (a + m + 1) ^ 2 * (1 - c ^ 2)) := by
    rw [mul_pow, hs2, hl]
    ring
  rw [hv] at hI
  have hcube : 4 * (2 * |θ * (√n / (a + m + 1))|) ^ 3 ≤
      Δ * (32 * |θ| ^ 3 * (√n / (a + n))) := by
    have h4 : 0 ≤ √n / (a + m + 1) := by positivity
    have h5 : √n / (a + m + 1) ≤ √n / (a + n) :=
      div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
    have h6 : (√n / (a + m + 1)) ^ 2 ≤ Δ := hs2.trans_le (sq_gain_le_clockStep ha hn hm)
    rw [abs_mul, abs_of_nonneg h4]
    calc 4 * (2 * (|θ| * (√n / (a + m + 1)))) ^ 3
        = 32 * |θ| ^ 3 * ((√n / (a + m + 1)) ^ 2 * (√n / (a + m + 1))) := by ring
      _ ≤ 32 * |θ| ^ 3 * (Δ * (√n / (a + n))) := by gcongr
      _ = Δ * (32 * |θ| ^ 3 * (√n / (a + n))) := by ring
  have hlin : |(1 - l * (n / (a + m + 1) ^ 2 * (1 - c ^ 2))) - Real.exp (-(l * Δ))| ≤
      Δ * (l * ((a + 1) / (a + n) + c ^ 2) + l ^ 2 / (a + n)) := by
    have h4 := abs_exp_neg_sub_linear_le (mul_nonneg hl0 hΔ0)
    have h5 : (l * Δ) ^ 2 ≤ Δ * (l ^ 2 / (a + n)) := by
      have h6 : Δ * Δ ≤ Δ * (a + n)⁻¹ :=
        mul_le_mul_of_nonneg_left (clockStep_le ha hn hm) hΔ0
      calc (l * Δ) ^ 2 = l ^ 2 * (Δ * Δ) := by ring
        _ ≤ l ^ 2 * (Δ * (a + n)⁻¹) := by gcongr
        _ = Δ * (l ^ 2 / (a + n)) := by ring
    have h6 := sq_gain_le_clockStep ha hn hm
    have h7 := clockStep_sub_le ha hn hm
    have h8 : 0 ≤ n / (a + m + 1) ^ 2 := by positivity
    have h9 : 0 ≤ Δ - n / (a + m + 1) ^ 2 * (1 - c ^ 2) := by
      nlinarith [mul_nonneg h8 (sq_nonneg c)]
    have h10 : Δ - n / (a + m + 1) ^ 2 * (1 - c ^ 2) ≤ Δ * ((a + 1) / (a + n) + c ^ 2) := by
      have h11 : n / (a + m + 1) ^ 2 * c ^ 2 ≤ Δ * c ^ 2 :=
        mul_le_mul_of_nonneg_right h6 (sq_nonneg c)
      linarith
    have h11 := mul_le_mul_of_nonneg_left h10 hl0
    have h12 := mul_nonneg hl0 h9
    rw [abs_le] at h4 ⊢
    constructor
    · linarith [h4.2]
    · linarith [h4.1]
  rw [hsplit, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) he1).trans ?_
  have h4 : I - Real.exp (-(l * Δ)) * x =
      (I - x * (1 - l * (n / (a + m + 1) ^ 2 * (1 - c ^ 2)))) +
        x * ((1 - l * (n / (a + m + 1) ^ 2 * (1 - c ^ 2))) - Real.exp (-(l * Δ))) := by ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h5 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans hlin
  have h6 := hI.trans hcube
  linarith

end Scalar

end CovarianceLoss.GaussianInterval
