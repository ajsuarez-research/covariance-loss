import CovarianceLoss.StickLaw

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

open CovarianceLoss.HilbertCoupling

variable {s : ℝ}

theorem beta_power (hs : 0 < s) (n : ℕ) :
    (∫ w, w ^ n ∂betaMeasure s 1) = s / (s + n) := by
  have h := beta_mixed_moment hs (by norm_num : (0 : ℝ) < 1) n 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  have hp : 0 < s + n := by positivity
  rw [h, beta, beta, Real.Gamma_add_one hs.ne', Real.Gamma_add_one hp.ne',
    Real.Gamma_one]
  have h₁ := Real.Gamma_pos_of_pos hp
  have h₂ := Real.Gamma_pos_of_pos hs
  field_simp

theorem beta_power_integrable (hs : 0 < s) (j k : ℕ) :
    Integrable (fun w ↦ w ^ j * (1 - w) ^ k) (betaMeasure s 1) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [beta_open_interval s 1] with w hw
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.1.le _)
    (pow_nonneg (sub_nonneg.mpr hw.2.le) _))]
  have hj : w ^ j ≤ 1 := pow_le_one₀ hw.1.le hw.2.le
  have hk : (1 - w) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hw.2.le) (sub_le_self _ hw.1.le)
  exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hw.1.le j)).trans (by rwa [mul_one])

noncomputable def mixCoeff (s : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (beta (s + j) (1 + (n - j : ℕ)) / beta s 1)

theorem mixCoeff_diag (hs : 0 < s) (n : ℕ) : mixCoeff s n n = s / (s + n) := by
  have h := beta_mixed_moment hs (by norm_num : (0 : ℝ) < 1) n 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, beta_power hs] at h
  simpa [mixCoeff] using h.symm

theorem mixCoeff_step (hs : 0 < s) {j n : ℕ} (hj : j ≤ n) :
    (s + (n + 1 : ℕ)) * mixCoeff s (n + 1) j = (n + 1 : ℕ) * mixCoeff s n j := by
  have hc : (n.choose j : ℝ) * (n + 1 : ℕ) =
      ((n + 1).choose j : ℝ) * ((n + 1 - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n j
  have he : n + 1 - j = n - j + 1 := Nat.succ_sub hj
  have hd : s + j + (1 + (n - j : ℕ)) = s + (n + 1 : ℕ) := by
    rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, Nat.cast_add (n - j), Nat.cast_one, add_comm ((n-j : ℕ) : ℝ)] at hc
  unfold mixCoeff
  rw [he, Nat.cast_add (n - j), Nat.cast_one, ← add_assoc 1,
    beta_add_right (by positivity) (by positivity), hd]
  have hp : 0 < s + (n + 1 : ℕ) := by positivity
  have hb := beta_pos hs (by norm_num : (0 : ℝ) < 1)
  field_simp
  rw [← hc]
  ring

noncomputable def mixMoment (s x y : ℝ) (n : ℕ) : ℝ :=
  ∫ w, (w * x + (1 - w) * y) ^ n ∂betaMeasure s 1

theorem mixMoment_sum (hs : 0 < s) (x y : ℝ) (n : ℕ) :
    mixMoment s x y n =
      ∑ j ∈ Finset.range (n + 1), mixCoeff s n j * x ^ j * y ^ (n - j) := by
  have he (w : ℝ) : (w * x + (1 - w) * y) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (x ^ j * y ^ (n - j) * n.choose j) * (w ^ j * (1 - w) ^ (n - j)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow]; ring
  unfold mixMoment
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ ↦ (beta_power_integrable hs j (n - j)).const_mul
    (x ^ j * y ^ (n - j) * n.choose j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, beta_mixed_moment hs (by norm_num), mixCoeff]
  ring

theorem mixMoment_step (hs : 0 < s) (x y : ℝ) (n : ℕ) :
    (s + (n + 1 : ℕ)) * mixMoment s x y (n + 1) =
      s * x ^ (n + 1) + (n + 1 : ℕ) * y * mixMoment s x y n := by
  rw [mixMoment_sum hs, mixMoment_sum hs, Finset.sum_range_succ, mul_add, add_comm,
    mixCoeff_diag hs, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · have h : 0 < s + (n + 1 : ℕ) := by positivity
    field_simp
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← mul_assoc, ← mul_assoc, mixCoeff_step hs hj', Nat.succ_sub hj', pow_succ]
  ring

theorem binary_mix_step (hs : 0 < s) (x : ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) (n : ℕ) :
    (s + (n + 1 : ℕ)) * mixMoment s x y (n + 1) =
      s * x ^ (n + 1) + (n + 1 : ℕ) *
        (mixMoment s x y n - s / (s + n) * (x ^ n * (1 - y))) := by
  rw [mixMoment_step hs]
  rcases hy with rfl | rfl
  · have he : mixMoment s x 0 n = s / (s + n) * x ^ n := by
      simp only [mixMoment, mul_zero, add_zero, mul_pow, integral_mul_const, beta_power hs]
    rw [he]
    ring
  · ring

end CovarianceLoss.Dirichlet
