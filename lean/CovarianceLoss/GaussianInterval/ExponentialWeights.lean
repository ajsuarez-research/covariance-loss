import CovarianceLoss.GaussianInterval.ExponentialScaling
import Mathlib.Probability.Moments.Variance










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private noncomputable def tiltConstant (n k : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) * ENNReal.ofReal (1 + s)⁻¹ ^ (n + (k + 1))

private theorem measurable_tilt_integrand {n k : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal (z.2 ^ k) *
      (ENNReal.ofReal (Real.exp (-(z.2 * ∑ j, z.1 j))) * F z.1) := by
  have hsum : Measurable fun z : (Fin n → ℝ) × ℝ => ∑ j, z.1 j :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst
  have h1 : Measurable fun z : (Fin n → ℝ) × ℝ => ENNReal.ofReal (z.2 ^ k) :=
    (measurable_snd.pow_const k).ennreal_ofReal
  have h2 : Measurable fun z : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-(z.2 * ∑ j, z.1 j))) :=
    (Real.measurable_exp.comp (measurable_snd.mul hsum).neg).ennreal_ofReal
  exact h1.mul (h2.mul (hF.comp measurable_fst))

private theorem factorial_mul_lintegral {n k : ℕ} (hn : 0 < n) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F)
    (hom : ∀ c : ℝ, 0 < c → ∀ e, F (c • e) = ENNReal.ofReal c ^ (k + 1) * F e) :
    ENNReal.ofReal (k.factorial) *
        ∫⁻ e, F e / ENNReal.ofReal (∑ j, e j) ^ (k + 1) ∂(unitExponentials n) =
      tiltConstant n k * ∫⁻ e, F e ∂(unitExponentials n) := by
  have hj := measurable_tilt_integrand (k := k) hF
  have hsum : Measurable fun e : Fin n → ℝ => ∑ j, e j :=
    Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
  have hin : ∀ᵐ e ∂(unitExponentials n),
      ENNReal.ofReal (k.factorial) * (F e / ENNReal.ofReal (∑ j, e j) ^ (k + 1)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) *
          (ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) * F e) := by
    filter_upwards [ae_sum_pos hn] with e he
    simp only [← mul_assoc]
    rw [lintegral_mul_const, lintegral_pow_mul_exp_neg k he]
    · simp only [div_eq_mul_inv]
      ring
    · exact ((measurable_id.pow_const k).ennreal_ofReal).mul
        (Real.measurable_exp.comp (measurable_id.mul_const _).neg).ennreal_ofReal
  have hout : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ e, ENNReal.ofReal (s ^ k) *
      (ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) * F e) ∂(unitExponentials n) =
        ENNReal.ofReal (s ^ k) * ENNReal.ofReal (1 + s)⁻¹ ^ (n + (k + 1)) *
          ∫⁻ e, F e ∂(unitExponentials n) := fun s hs => by
    rw [lintegral_const_mul, lintegral_exp_neg_sum_mul hF hom (le_of_lt hs), mul_assoc]
    exact (Real.measurable_exp.comp (hsum.const_mul s).neg).ennreal_ofReal.mul hF
  have hm : Measurable fun s : ℝ =>
      ENNReal.ofReal (s ^ k) * ENNReal.ofReal (1 + s)⁻¹ ^ (n + (k + 1)) :=
    ((measurable_id.pow_const k).ennreal_ofReal).mul
      ((measurable_id.const_add 1).inv.ennreal_ofReal.pow_const _)
  have hq : Measurable fun e : Fin n → ℝ => F e / ENNReal.ofReal (∑ j, e j) ^ (k + 1) :=
    hF.div (hsum.ennreal_ofReal.pow_const _)
  rw [← lintegral_const_mul _ hq, lintegral_congr_ae hin,
    lintegral_lintegral_swap hj.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi hout,
    lintegral_mul_const _ hm, tiltConstant]




theorem lintegral_div_sum_pow {n k : ℕ} (hn : 0 < n) {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hom : ∀ c : ℝ, 0 < c → ∀ e, H (c • e) = ENNReal.ofReal c ^ (k + 1) * H e) :
    (∫⁻ e, H e / ENNReal.ofReal (∑ j, e j) ^ (k + 1) ∂(unitExponentials n)) *
        ∫⁻ e, ENNReal.ofReal (∑ j, e j) ^ (k + 1) ∂(unitExponentials n) =
      ∫⁻ e, H e ∂(unitExponentials n) := by
  have hSm : Measurable fun e : Fin n → ℝ => ENNReal.ofReal (∑ j, e j) ^ (k + 1) :=
    (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j).ennreal_ofReal.pow_const _
  have hS := factorial_mul_lintegral hn hSm fun c hc e => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ENNReal.ofReal_mul hc.le, mul_pow]
  have hone : ∫⁻ e, ENNReal.ofReal (∑ j, e j) ^ (k + 1) / ENNReal.ofReal (∑ j, e j) ^ (k + 1)
      ∂(unitExponentials n) = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1), lintegral_one, measure_univ]
    filter_upwards [ae_sum_pos hn] with e he
    exact ENNReal.div_self (pow_ne_zero _ (ENNReal.ofReal_pos.mpr he).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [hone, mul_one] at hS
  have hH' := factorial_mul_lintegral hn hH hom
  have hf0 : ENNReal.ofReal (k.factorial) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by exact_mod_cast k.factorial_pos)).ne'
  refine (ENNReal.mul_right_inj hf0 ENNReal.ofReal_ne_top).mp ?_
  rw [← mul_assoc, hH', mul_right_comm, ← hS]

section Moments

 
theorem lintegral_pow_expMeasure (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ k) ∂(expMeasure 1) = ENNReal.ofReal (k.factorial) := by
  have h := lintegral_pow_mul_exp_neg k one_pos
  rw [ENNReal.ofReal_one, one_pow, div_one] at h
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ k) :=
    (measurable_id.pow_const k).ennreal_ofReal
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by
    simp [ae_iff]
  rw [expMeasure_one_eq, lintegral_withDensity_eq_lintegral_mul _ measurable_exponentialPDF_one hm,
    ← h, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with x hx
  rw [Pi.mul_apply]
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [exponentialPDF_of_neg hx, zero_mul, indicator_of_notMem (by simp [hx.le])]
  · rw [exponentialPDF_of_nonneg hx.le, indicator_of_mem (mem_Ioi.mpr hx), mul_comm]
    congr 2
    ring_nf

theorem integrable_pow_expMeasure (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (expMeasure 1) := by
  refine ⟨(measurable_id.pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal, lintegral_pow_expMeasure]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_pos_expMeasure] with x hx
    exact pow_nonneg hx.le k

theorem integral_pow_expMeasure (k : ℕ) : ∫ x, x ^ k ∂(expMeasure 1) = k.factorial := by
  rw [integral_eq_lintegral_of_nonneg_ae, lintegral_pow_expMeasure,
    ENNReal.toReal_ofReal (by positivity)]
  · filter_upwards [ae_pos_expMeasure] with x hx
    exact pow_nonneg hx.le k
  · exact (measurable_id.pow_const k).aestronglyMeasurable

theorem integral_expMeasure : ∫ x, x ∂(expMeasure 1) = 1 := by
  simpa using integral_pow_expMeasure 1

theorem memLp_two_expMeasure : MemLp (fun x : ℝ => x) 2 (expMeasure 1) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (integrable_pow_expMeasure 2)

theorem variance_expMeasure : Var[fun x : ℝ => x; expMeasure 1] = 1 := by
  rw [variance_eq_sub memLp_two_expMeasure, integral_expMeasure]
  have h := integral_pow_expMeasure 2
  simp only [Pi.pow_apply]
  rw [h]
  norm_num [Nat.factorial]

 
theorem memLp_two_linear {n : ℕ} (a : Fin n → ℝ) :
    MemLp (fun e : Fin n → ℝ => ∑ j, a j * e j) 2 (unitExponentials n) :=
  memLp_finsetSum _ fun j _ => MemLp.const_mul
    (memLp_two_expMeasure.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => expMeasure 1) j)) (a j)

theorem integral_linear {n : ℕ} (a : Fin n → ℝ) :
    ∫ e, ∑ j, a j * e j ∂(unitExponentials n) = ∑ j, a j := by
  have hi : ∀ j : Fin n, Integrable (fun e : Fin n → ℝ => a j * e j) (unitExponentials n) :=
    fun j => (integrable_comp_eval (μ := fun _ : Fin n => expMeasure 1) (i := j)
      (memLp_two_expMeasure.integrable (by norm_num))).const_mul (a j)
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∫ e : Fin n → ℝ, e j ∂(unitExponentials n) = ∫ x, x ∂(expMeasure 1) :=
    integral_comp_eval (μ := fun _ : Fin n => expMeasure 1) (i := j)
      measurable_id.aestronglyMeasurable
  rw [integral_const_mul, h1, integral_expMeasure, mul_one]

theorem integral_sq_linear {n : ℕ} (a : Fin n → ℝ) :
    ∫ e, (∑ j, a j * e j) ^ 2 ∂(unitExponentials n) = ∑ j, a j ^ 2 + (∑ j, a j) ^ 2 := by
  have hv := variance_sum_pi (μ := fun _ : Fin n => expMeasure 1) (X := fun j x => a j * x)
    fun j => memLp_two_expMeasure.const_mul (a j)
  have hfun : (∑ j, fun e : Fin n → ℝ => a j * e j) = fun e => ∑ j, a j * e j := by
    funext e
    rw [Finset.sum_apply]
  have hvj : ∀ j : Fin n, Var[fun x : ℝ => a j * x; expMeasure 1] = a j ^ 2 := fun j => by
    rw [variance_const_mul, variance_expMeasure, mul_one]
  rw [hfun] at hv
  simp only [hvj] at hv
  have h := variance_eq_sub (memLp_two_linear a)
  rw [integral_linear] at h
  simp only [Pi.pow_apply] at h
  rw [unitExponentials] at h ⊢
  linarith

theorem lintegral_sq_linear {n : ℕ} (a : Fin n → ℝ) :
    ∫⁻ e, ENNReal.ofReal ((∑ j, a j * e j) ^ 2) ∂(unitExponentials n) =
      ENNReal.ofReal (∑ j, a j ^ 2 + (∑ j, a j) ^ 2) := by
  rw [← integral_sq_linear a, ofReal_integral_eq_lintegral_ofReal (memLp_two_linear a).integrable_sq
    (ae_of_all _ fun e => sq_nonneg _)]

theorem lintegral_sq_sum {n : ℕ} (hn : 0 < n) :
    ∫⁻ e, ENNReal.ofReal (∑ j, e j) ^ 2 ∂(unitExponentials n) =
      ENNReal.ofReal (n * (n + 1)) := by
  have h := lintegral_sq_linear (n := n) fun _ => 1
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [show (n : ℝ) * (n + 1) = n + (n : ℝ) ^ 2 by ring, ← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sum_pos hn] with e he
  rw [ENNReal.ofReal_pow he.le]



theorem lintegral_sq_weighted {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∫⁻ e, ENNReal.ofReal (((∑ j, a j * e j) / ∑ j, e j) ^ 2) ∂(unitExponentials n) =
      ENNReal.ofReal ((∑ j, a j ^ 2 + (∑ j, a j) ^ 2) / (n * (n + 1))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n * (n + 1) := by positivity
  have hlin : Measurable fun e : Fin n → ℝ => ∑ j, a j * e j := by fun_prop
  have h := lintegral_div_sum_pow (k := 1) hn
    (H := fun e => ENNReal.ofReal ((∑ j, a j * e j) ^ 2)) (hlin.pow_const 2).ennreal_ofReal
    fun c hc e => by
      have h1 : ∑ j, a j * (c • e) j = c * ∑ j, a j * e j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, mul_pow, ENNReal.ofReal_mul (sq_nonneg c), ENNReal.ofReal_pow hc.le]
  have h2 : ∫⁻ e, ENNReal.ofReal (((∑ j, a j * e j) / ∑ j, e j) ^ 2) ∂(unitExponentials n) =
      ∫⁻ e, ENNReal.ofReal ((∑ j, a j * e j) ^ 2) / ENNReal.ofReal (∑ j, e j) ^ (1 + 1)
        ∂(unitExponentials n) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sum_pos hn] with e he
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow he.le]
  rw [lintegral_sq_sum hn, lintegral_sq_linear, ← h2] at h
  rw [ENNReal.ofReal_div_of_pos hN, ← h]
  exact (ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hN).ne' ENNReal.ofReal_ne_top).symm

theorem measurable_weighted {n : ℕ} (a : Fin n → ℝ) :
    Measurable fun e : Fin n → ℝ => (∑ j, a j * e j) / ∑ j, e j := by
  fun_prop

theorem integrable_sq_weighted {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    Integrable (fun e : Fin n → ℝ => ((∑ j, a j * e j) / ∑ j, e j) ^ 2) (unitExponentials n) := by
  refine ⟨((measurable_weighted a).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun e => sq_nonneg _), lintegral_sq_weighted hn]
  exact ENNReal.ofReal_lt_top

theorem integral_sq_weighted {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∫ e, ((∑ j, a j * e j) / ∑ j, e j) ^ 2 ∂(unitExponentials n) =
      (∑ j, a j ^ 2 + (∑ j, a j) ^ 2) / (n * (n + 1)) := by
  have h0 : 0 ≤ (∑ j, a j ^ 2 + (∑ j, a j) ^ 2) / ((n : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))
      (by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun e => sq_nonneg _)
    ((measurable_weighted a).pow_const 2).aestronglyMeasurable, lintegral_sq_weighted hn,
    ENNReal.toReal_ofReal h0]

 
theorem integral_weight_mul_weight {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ∫ e, (e i / ∑ l, e l) * (e j / ∑ l, e l) ∂(unitExponentials n) =
      (if i = j then 2 else 1) / (n * (n + 1)) := by
  have hs : ∀ (l : Fin n) (e : Fin n → ℝ), ∑ m, (Pi.single l (1 : ℝ) : Fin n → ℝ) m * e m = e l :=
    fun l e => by simp [Pi.single_apply]
  have h1 := integral_sq_weighted hn (Pi.single i 1 + Pi.single j 1 : Fin n → ℝ)
  have h2 := integral_sq_weighted hn (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ)
  have hi1 := integrable_sq_weighted hn (Pi.single i 1 + Pi.single j 1 : Fin n → ℝ)
  have hi2 := integrable_sq_weighted hn (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ)
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hs] at h1 h2 hi1 hi2
  have he : ∀ e : Fin n → ℝ, (e i / ∑ l, e l) * (e j / ∑ l, e l) =
      4⁻¹ * (((e i + e j) / ∑ l, e l) ^ 2 - ((e i - e j) / ∑ l, e l) ^ 2) := fun e => by
    ring
  simp only [he]
  rw [integral_const_mul, integral_sub hi1 hi2, h1, h2]
  have hsum : ∀ l : Fin n, ∑ m, (Pi.single l (1 : ℝ) : Fin n → ℝ) m = 1 := fun l => by simp
  have hsq : ∑ m, ((Pi.single i (1 : ℝ) : Fin n → ℝ) m + (Pi.single j (1 : ℝ) : Fin n → ℝ) m) ^ 2 -
      ∑ m, ((Pi.single i (1 : ℝ) : Fin n → ℝ) m - (Pi.single j (1 : ℝ) : Fin n → ℝ) m) ^ 2 =
        4 * if i = j then 1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    have h3 : ∀ m, ((Pi.single i (1 : ℝ) : Fin n → ℝ) m + (Pi.single j (1 : ℝ) : Fin n → ℝ) m) ^ 2 -
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) m - (Pi.single j (1 : ℝ) : Fin n → ℝ) m) ^ 2 =
          4 * ((Pi.single i (1 : ℝ) : Fin n → ℝ) m * (Pi.single j (1 : ℝ) : Fin n → ℝ) m) :=
      fun m => by ring
    simp only [h3]
    rw [← Finset.mul_sum, hs]
    simp [Pi.single_apply]
  rw [hsum, hsum, ← sub_div]
  have h4 : ∀ x y : ℝ, x + (1 + 1) ^ 2 - (y + (1 - 1) ^ 2) = (x - y) + 4 := fun x y => by ring
  rw [h4, hsq]
  split_ifs <;> ring

 
theorem integral_weight {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ e, e i / ∑ l, e l ∂(unitExponentials n) = 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ j : Fin n, Integrable (fun e : Fin n → ℝ => (e i / ∑ l, e l) * (e j / ∑ l, e l))
      (unitExponentials n) := fun j => by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_weight_mul_weight hn]
    split_ifs <;> positivity
  have h1 : ∫ e, e i / ∑ l, e l ∂(unitExponentials n) =
      ∫ e, ∑ j, (e i / ∑ l, e l) * (e j / ∑ l, e l) ∂(unitExponentials n) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_sum_pos hn] with e he
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self he.ne', mul_one]
  rw [h1, integral_finsetSum _ fun j _ => hi j]
  simp only [integral_weight_mul_weight hn]
  rw [← Finset.sum_div]
  have h2 : ∑ j : Fin n, (if i = j then (2 : ℝ) else 1) = n + 1 := by
    have h3 : ∀ j : Fin n, (if i = j then (2 : ℝ) else 1) = 1 + if i = j then 1 else 0 :=
      fun j => by split_ifs <;> norm_num
    simp only [h3]
    rw [Finset.sum_add_distrib]
    simp
  rw [h2]
  field_simp

end Moments

end CovarianceLoss.GaussianInterval
