import Mathlib.Probability.Distributions.Beta

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {a b : ℝ}

theorem beta_add_left (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  unfold beta
  rw [show a + 1 + b = a + b + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem beta_add_right (ha : 0 < a) (hb : 0 < b) :
    beta a (b + 1) = b / (a + b) * beta a b := by
  unfold beta
  rw [← add_assoc, Real.Gamma_add_one hb.ne', Real.Gamma_add_one (add_pos ha hb).ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem beta_mixed_moment (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
    (∫ x : ℝ, x ^ m * (1 - x) ^ n ∂betaMeasure a b) =
      beta (a + m) (b + n) / beta a b := by
  have ha' : 0 < a + m := by positivity
  have hb' : 0 < b + n := by positivity
  have hmeas (c d : ℝ) : Measurable (betaPDF c d) := (measurable_betaPDFReal c d).ennreal_ofReal
  have he : (∫ x : ℝ, (betaPDF (a + m) (b + n) x).toReal) = 1 := by
    rw [integral_toReal (hmeas _ _).aemeasurable
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top),
      lintegral_betaPDF_eq_one ha' hb', ENNReal.toReal_one]
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    (hmeas _ _) (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ ((integral_const_mul (beta (a + m) (b + n) / beta a b)
    (fun x ↦ (betaPDF (a + m) (b + n) x).toReal)).trans (by rw [he, mul_one]))
  apply integral_congr_ae
  filter_upwards with x
  simp only [betaPDF, smul_eq_mul]
  by_cases hx : 0 < x ∧ x < 1
  · rw [ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha hb).le,
      ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha' hb').le]
    simp only [betaPDFReal, ite_eq_left hx]
    rw [show a + m - 1 = a - 1 + m by ring, show b + n - 1 = b - 1 + n by ring,
      Real.rpow_add hx.1, Real.rpow_add (sub_pos.2 hx.2), Real.rpow_natCast, Real.rpow_natCast]
    have hp := beta_pos ha' hb'
    field_simp
  · simp [betaPDFReal, hx]

theorem beta_second_moment (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 ∂betaMeasure a b) = a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have h := beta_mixed_moment ha hb 2 0
  simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  rw [h, show a + 2 = a + 1 + 1 by ring, beta_add_left (by positivity) hb,
    beta_add_left ha hb, show a + 1 + b = a + b + 1 by ring]
  have hp := beta_pos ha hb
  field_simp

theorem beta_residual_weight (ha : 0 < a) :
    (∫ x : ℝ, (1 - x) ^ 2 ∂betaMeasure a 1) = 2 / ((a + 1) * (a + 2)) := by
  have h := beta_mixed_moment ha (by norm_num : (0 : ℝ) < 1) 0 2
  simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero, pow_zero, one_mul] at h
  rw [h, show (1 : ℝ) + 2 = 1 + 1 + 1 by ring, beta_add_right ha (by norm_num),
    beta_add_right ha (by norm_num)]
  have hp := beta_pos ha (by norm_num : (0 : ℝ) < 1)
  norm_num
  field_simp

end CovarianceLoss.HilbertCoupling
