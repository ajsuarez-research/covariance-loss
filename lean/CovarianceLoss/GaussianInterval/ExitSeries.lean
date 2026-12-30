import CovarianceLoss.GaussianInterval.ExitForm
import CovarianceLoss.GaussianInterval.NormalTail










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real

variable {z : ℝ}

 
noncomputable def oddTail (z : ℝ) (n : ℕ) : ℝ := 1 - stdCDF ((2 * n + 1) * z)

theorem oddTail_pos (z : ℝ) (n : ℕ) : 0 < oddTail z n :=
  sub_pos.2 ((strictMono_stdCDF (lt_add_one _)).trans_le (cdf_le_one (gaussianReal 0 1) _))

theorem strictAnti_oddTail (hz : 0 < z) : StrictAnti (oddTail z) :=
  strictAnti_nat_of_succ_lt fun n => by
    rw [oddTail, oddTail]
    have h : stdCDF ((2 * n + 1) * z) < stdCDF ((2 * (n + 1 : ℕ) + 1) * z) := by
      refine strictMono_stdCDF ?_
      push_cast
      nlinarith
    linarith

theorem oddTail_lt (hz : 0 < z) (n : ℕ) :
    oddTail z n < stdPDF ((2 * n + 1) * z) / ((2 * n + 1) * z) :=
  one_sub_stdCDF_lt (by positivity)

theorem summable_oddTail (hz : 0 < z) : Summable (oddTail z) := by
  have h1 : Summable fun n : ℕ => shiftBound z z (n : ℤ) :=
    (summable_shiftBound hz z).comp_injective Nat.cast_injective
  refine Summable.of_nonneg_of_le (fun n => (oddTail_pos z n).le) (fun n => ?_)
    (h1.mul_right z⁻¹)
  refine (oddTail_lt hz n).le.trans ?_
  have h2 : stdPDF ((2 * n + 1) * z) ≤ shiftBound z z (n : ℤ) := by
    have h3 := stdPDF_shift_le z (x := -z) (R := z) (by rw [abs_neg, abs_of_pos hz]) (n : ℤ)
    refine le_trans (le_of_eq ?_) h3
    rw [← stdPDF_neg]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv]
  have h4 : ((2 * n + 1) * z)⁻¹ ≤ z⁻¹ := by
    refine inv_anti₀ hz ?_
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact mul_le_mul h2 h4 (by positivity) ((stdPDF_pos _).le.trans h2)

 
noncomputable def hitCorrection (z : ℝ) : ℝ :=
  ∑' j : ℕ, (-1) ^ j * (1 - stdCDF ((2 * (j + 1 : ℕ) + 1) * z))

theorem hasSum_hitCorrection (hz : 0 < z) :
    HasSum (fun j : ℕ => (-1) ^ j * oddTail z (j + 1)) (hitCorrection z) := by
  have h1 : Summable fun j : ℕ => (-1 : ℝ) ^ j * oddTail z (j + 1) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).2 (summable_oddTail hz)) fun j => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_pos (oddTail_pos z _)]
  exact h1.hasSum

 
theorem hitCorrection_mem_Ioc (hz : 0 < z) : hitCorrection z ∈ Ioc 0 (1 - stdCDF (3 * z)) := by
  have hanti : Antitone fun j : ℕ => oddTail z (j + 1) := fun i j hij =>
    (strictAnti_oddTail hz).antitone (by omega)
  have hlim := (hasSum_hitCorrection hz).tendsto_sum_nat
  have h1 := hanti.alternating_series_le_tendsto hlim 1
  have h2 := hanti.tendsto_le_alternating_series hlim 0
  have h3 : oddTail z 2 < oddTail z 1 := strictAnti_oddTail hz (by norm_num)
  have h4 : oddTail z 1 = 1 - stdCDF (3 * z) := by
    rw [oddTail]
    norm_num
  simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, pow_zero,
    one_mul, pow_one] at h1 h2
  rw [← h4]
  exact ⟨by linarith, h2⟩

theorem integral_stdPDF_shift (z : ℝ) (m : ℤ) : ∫ x in -z..z, stdPDF (x - 2 * m * z) =
    stdCDF (z - 2 * m * z) - stdCDF (-z - 2 * m * z) := by
  rw [intervalIntegral.integral_comp_sub_right]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_stdCDF x)
    (continuous_stdPDF.intervalIntegrable _ _)

 
theorem interiorMass_eq (hz : 0 < z) :
    interiorMass z = 1 - 4 * (1 - stdCDF z) + 4 * hitCorrection z := by
  have h1 := hasSum_integral_exitDensity hz (ψ := fun _ => 1) continuous_const
  simp only [mul_one, integral_stdPDF_shift] at h1
  rw [← interiorMass] at h1
  have hS := hasSum_hitCorrection hz
  have ht0 : oddTail z 0 = 1 - stdCDF z := by
    rw [oddTail]
    norm_num
  have hT : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * oddTail z n) (oddTail z 0 - hitCorrection z) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.sum_range_one, pow_zero, one_mul]
    rw [sub_sub_cancel_left]
    refine hS.neg.congr_fun fun j => ?_
    rw [pow_succ]
    ring
  have hside : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (oddTail z n - oddTail z (n + 1)))
      (2 * hitCorrection z - oddTail z 0) := by
    have h2 := hS.sub hT
    have h3 : hitCorrection z - (oddTail z 0 - hitCorrection z) =
        2 * hitCorrection z - oddTail z 0 := by ring
    rw [h3] at h2
    refine h2.congr_fun fun n => ?_
    rw [pow_succ]
    ring
  have hpos : HasSum (fun n : ℕ => (-1 : ℝ) ^ ((n : ℤ) + 1) *
      (stdCDF (z - 2 * ((n : ℤ) + 1 : ℤ) * z) - stdCDF (-z - 2 * ((n : ℤ) + 1 : ℤ) * z)))
      (2 * hitCorrection z - oddTail z 0) := by
    refine hside.congr_fun fun n => ?_
    have h2 : z - 2 * (((n : ℤ) + 1 : ℤ) : ℝ) * z = -((2 * n + 1) * z) := by
      push_cast
      ring
    have h3 : -z - 2 * (((n : ℤ) + 1 : ℤ) : ℝ) * z = -((2 * (n + 1 : ℕ) + 1) * z) := by
      push_cast
      ring
    rw [h2, h3, stdCDF_neg, stdCDF_neg, oddTail, oddTail]
    norm_cast
  have hneg : HasSum (fun n : ℕ => (-1 : ℝ) ^ (-((n : ℤ) + 1)) *
      (stdCDF (z - 2 * (-((n : ℤ) + 1) : ℤ) * z) - stdCDF (-z - 2 * (-((n : ℤ) + 1) : ℤ) * z)))
      (2 * hitCorrection z - oddTail z 0) := by
    refine hside.congr_fun fun n => ?_
    have h2 : z - 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) * z = (2 * (n + 1 : ℕ) + 1) * z := by
      push_cast
      ring
    have h3 : -z - 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) * z = (2 * n + 1) * z := by
      push_cast
      ring
    rw [h2, h3, zpow_neg, ← inv_zpow, inv_neg_one, oddTail, oddTail]
    norm_cast
    ring
  have h4 := HasSum.of_add_one_of_neg_add_one (f := fun m : ℤ => (-1 : ℝ) ^ m *
    (stdCDF (z - 2 * m * z) - stdCDF (-z - 2 * m * z))) hpos hneg
  have h5 := h1.unique h4
  rw [h5]
  simp only [zpow_zero, one_mul, Int.cast_zero, mul_zero, zero_mul, sub_zero]
  rw [ht0, stdCDF_neg]
  ring

end CovarianceLoss.GaussianInterval
