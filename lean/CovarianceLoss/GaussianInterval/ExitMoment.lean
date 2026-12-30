import CovarianceLoss.GaussianInterval.ExitSeries









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real

variable {z : ℝ}

 
noncomputable def shiftMoment (z : ℝ) (m : ℤ) : ℝ :=
  ∫ x in -z..z, stdPDF (x - 2 * m * z) * (z ^ 2 - x ^ 2)

theorem intervalIntegrable_shiftMoment (z : ℝ) (m : ℤ) : IntervalIntegrable
    (fun x => stdPDF (x - 2 * m * z) * (z ^ 2 - x ^ 2)) volume (-z) z :=
  Continuous.intervalIntegrable ((continuous_stdPDF.comp (by fun_prop)).mul (by fun_prop)) _ _

theorem shiftMoment_neg (z : ℝ) (m : ℤ) : shiftMoment z (-m) = shiftMoment z m := by
  rw [shiftMoment, shiftMoment]
  conv_rhs => rw [← neg_neg z, ← intervalIntegral.integral_comp_neg, neg_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← stdPDF_neg]
  congr 2
  · push_cast
    ring
  · ring

theorem shiftMoment_eq (z : ℝ) (m : ℤ) : shiftMoment z m =
    (z ^ 2 - (2 * m * z) ^ 2 - 1) * (stdCDF (z - 2 * m * z) - stdCDF (-z - 2 * m * z)) +
      ((z + 2 * m * z) * stdPDF (z - 2 * m * z) -
        (-z + 2 * m * z) * stdPDF (-z - 2 * m * z)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (z ^ 2 - (2 * m * z) ^ 2 - 1) * stdCDF (x - 2 * m * z) +
      (x + 2 * m * z) * stdPDF (x - 2 * m * z))
      (stdPDF (x - 2 * m * z) * (z ^ 2 - x ^ 2)) x := fun x => by
    have h1 := ((hasDerivAt_stdCDF (x - 2 * m * z)).comp_sub_const x (2 * m * z)).const_mul
      (z ^ 2 - (2 * m * z) ^ 2 - 1)
    have h2 := ((hasDerivAt_id' x).add_const (2 * m * z)).fun_mul
      ((hasDerivAt_stdPDF (x - 2 * m * z)).comp_sub_const x (2 * m * z))
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  rw [shiftMoment, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (intervalIntegrable_shiftMoment z m)]
  ring

theorem shiftMoment_nonneg (hz : 0 < z) (m : ℤ) : 0 ≤ shiftMoment z m := by
  refine intervalIntegral.integral_nonneg (by linarith) fun x hx => ?_
  exact mul_nonneg (stdPDF_pos _).le (by nlinarith [hx.1, hx.2])

theorem shiftMoment_succ_le (hz : 0 < z) (n : ℕ) :
    shiftMoment z ((n : ℤ) + 1) ≤ shiftMoment z n := by
  refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_shiftMoment z _)
    (intervalIntegrable_shiftMoment z _) fun x hx => ?_
  refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hx.1, hx.2])
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (x - 2 * ((n : ℤ) : ℝ) * z) ^ 2 ≤ (x - 2 * (((n : ℤ) + 1 : ℤ) : ℝ) * z) ^ 2 := by
    push_cast
    have h2 : 0 ≤ z * ((2 * n + 1) * z - x) := by
      refine mul_nonneg hz.le ?_
      nlinarith [hx.2]
    nlinarith
  rcases h1.lt_or_eq with h2 | h2
  · exact (stdPDF_lt_of_sq_lt h2).le
  · rw [stdPDF_eq, stdPDF_eq, neg_div, neg_div, h2]

variable {ν : Measure ℝ}

 
theorem IsExitLaw.one_sub_integral_sq (hν : IsExitLaw z ν) (hz : 0 < z) :
    1 - ∫ x, x ^ 2 ∂ν = 1 - z ^ 2 + ∫ x in -z..z, exitDensity z x * (z ^ 2 - x ^ 2) := by
  have := hν.isProbabilityMeasure
  have h1 : ∫ x, (z ^ 2 - x ^ 2) ∂ν = z ^ 2 - ∫ x, x ^ 2 ∂ν := by
    have h2 : Integrable (fun x : ℝ => x ^ 2) ν := by
      refine Integrable.of_bound (by fun_prop) (z ^ 2) (hν.abs_le.mono fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [integral_sub (integrable_const _) h2, integral_const, probReal_univ, one_smul]
  have h3 : ∫ x, (z ^ 2 - x ^ 2) ∂ν = ∫ x in -z..z, exitDensity z x * (z ^ 2 - x ^ 2) := by
    rw [hν.eq_exitMeasure hz, integral_exitMeasure hz (by fun_prop)]
    ring
  linarith

 
theorem integral_exitDensity_mul_sq_mem (hz : 0 < z) :
    ∫ x in -z..z, exitDensity z x * (z ^ 2 - x ^ 2) ∈
      Icc (shiftMoment z 0 - 2 * shiftMoment z 1)
        (shiftMoment z 0 - 2 * shiftMoment z 1 + 2 * shiftMoment z 2) := by
  have h1 : HasSum (fun m : ℤ => (-1 : ℝ) ^ m * shiftMoment z m)
      (∫ x in -z..z, exitDensity z x * (z ^ 2 - x ^ 2)) :=
    hasSum_integral_exitDensity hz (ψ := fun x => z ^ 2 - x ^ 2) (by fun_prop)
  have hinj : Function.Injective fun n : ℕ => (n : ℤ) + 1 := fun i j hij => by
    simpa using hij
  have h2 := (h1.summable.comp_injective hinj).neg.hasSum
  set A := ∑' n : ℕ, -((fun m : ℤ => (-1 : ℝ) ^ m * shiftMoment z m) ∘
    fun n : ℕ => (n : ℤ) + 1) n with hA
  have h3 : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * shiftMoment z ((n : ℤ) + 1)) A := by
    refine h2.congr_fun fun n => ?_
    simp only [Function.comp_apply]
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]
    ring
  have hpos : HasSum (fun n : ℕ => (-1 : ℝ) ^ ((n : ℤ) + 1) * shiftMoment z ((n : ℤ) + 1))
      (-A) := by
    refine h3.neg.congr_fun fun n => ?_
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]
    ring
  have hneg : HasSum (fun n : ℕ => (-1 : ℝ) ^ (-((n : ℤ) + 1)) * shiftMoment z (-((n : ℤ) + 1)))
      (-A) := by
    refine hpos.congr_fun fun n => ?_
    rw [shiftMoment_neg, zpow_neg, ← inv_zpow, inv_neg_one]
  have h4 := h1.unique (HasSum.of_add_one_of_neg_add_one
    (f := fun m : ℤ => (-1 : ℝ) ^ m * shiftMoment z m) hpos hneg)
  have hanti : Antitone fun n : ℕ => shiftMoment z ((n : ℤ) + 1) :=
    antitone_nat_of_succ_le fun n => by exact_mod_cast shiftMoment_succ_le hz (n + 1)
  have h5 := hanti.alternating_series_le_tendsto h3.tendsto_sum_nat 1
  have h6 := hanti.tendsto_le_alternating_series h3.tendsto_sum_nat 0
  norm_num [Finset.sum_range_succ] at h5 h6
  rw [h4, zpow_zero, one_mul, mem_Icc]
  constructor <;> linarith



theorem IsExitLaw.one_sub_integral_sq_mem (hν : IsExitLaw z ν) (hz : 0 < z) :
    1 - ∫ x, x ^ 2 ∂ν ∈ Icc
      (4 * (1 - stdCDF z) * (1 + z ^ 2) - 4 * z * stdPDF z +
        (2 * z * stdPDF (3 * z) - 2 * (1 + 3 * z ^ 2) * (1 - stdCDF (3 * z))))
      (4 * (1 - stdCDF z) * (1 + z ^ 2) - 4 * z * stdPDF z +
        (2 * z * stdPDF (3 * z) - 2 * (1 + 2 * z ^ 2) * (1 - stdCDF (3 * z)))) := by
  have h0 : shiftMoment z 0 = (z ^ 2 - 1) * (2 * stdCDF z - 1) + 2 * z * stdPDF z := by
    rw [shiftMoment_eq]
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, add_zero]
    rw [stdCDF_neg, stdPDF_neg]
    ring
  have h1 : shiftMoment z 1 = 3 * z * stdPDF z - z * stdPDF (3 * z) -
      (1 + 3 * z ^ 2) * (stdCDF (3 * z) - stdCDF z) := by
    rw [shiftMoment_eq, show z - 2 * ((1 : ℤ) : ℝ) * z = -z by push_cast; ring,
      show -z - 2 * ((1 : ℤ) : ℝ) * z = -(3 * z) by push_cast; ring, stdCDF_neg, stdCDF_neg,
      stdPDF_neg, stdPDF_neg]
    push_cast
    ring
  have h2 : shiftMoment z 2 ≤ z ^ 2 * (1 - stdCDF (3 * z)) := by
    have h3 : shiftMoment z 2 ≤ ∫ x in -z..z, stdPDF (x - 2 * ((2 : ℤ) : ℝ) * z) * z ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_shiftMoment z _)
        (Continuous.intervalIntegrable ((continuous_stdPDF.comp (by fun_prop)).mul
          continuous_const) _ _) fun x _ => ?_
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (stdPDF_pos _).le
    rw [intervalIntegral.integral_mul_const, integral_stdPDF_shift,
      show z - 2 * ((2 : ℤ) : ℝ) * z = -(3 * z) by push_cast; ring, stdCDF_neg] at h3
    have h4 : 0 ≤ stdCDF (-z - 2 * ((2 : ℤ) : ℝ) * z) := cdf_nonneg _ _
    nlinarith [sq_nonneg z]
  have h3 := integral_exitDensity_mul_sq_mem hz
  rw [hν.one_sub_integral_sq hz, mem_Icc]
  rw [h0, h1, mem_Icc] at h3
  constructor
  · linarith [h3.1]
  · linarith [h3.2]

end CovarianceLoss.GaussianInterval
