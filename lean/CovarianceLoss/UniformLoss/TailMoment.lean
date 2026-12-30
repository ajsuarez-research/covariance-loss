import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Variance








namespace CovarianceLoss.UniformLoss

open MeasureTheory Set

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

 
theorem lintegral_le_of_tail {X : Ω → ℝ} (hX : AEMeasurable X μ) (h0 : ∀ ω, 0 ≤ X ω) {b B p : ℝ}
    (hb : ∀ ω, X ω ≤ b) (hB : 0 < B) (hp : 0 ≤ p)
    (h : ∀ v, 0 < v → μ {ω | v < X ω} ≤ ENNReal.ofReal (B / v ^ 2 + p)) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal (2 * √B + b * p) := by
  have hq : 0 < √B := Real.sqrt_pos.2 hB
  have hb0 : 0 ≤ b := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (h0 ω).trans (hb ω)
  have h1 (v : ℝ) (hv : 0 < v) : μ {ω | v < X ω} ≤
      ENNReal.ofReal (B * v ^ (-2 : ℝ)) + (Ioc 0 b).indicator (fun _ => ENNReal.ofReal p) v := by
    have h2 : B / v ^ 2 = B * v ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hv.le, div_eq_mul_inv]
      norm_cast
    by_cases h3 : v ≤ b
    · rw [indicator_of_mem (show v ∈ Ioc 0 b from ⟨hv, h3⟩),
        ← ENNReal.ofReal_add (by positivity) hp, ← h2]
      exact h v hv
    · have h4 : {ω | v < X ω} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => h3 (hω.le.trans (hb ω))
      rw [h4, measure_empty]
      exact zero_le
  have h5 : ∫⁻ v in Ioi √B, ENNReal.ofReal (B * v ^ (-2 : ℝ)) = ENNReal.ofReal √B := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hq).const_mul B)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
        mul_nonneg hB.le (Real.rpow_nonneg (hq.trans hv).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    exact (Real.sq_sqrt hB.le).symm
  have h6 : ∫⁻ v in Ioi √B, (Ioc 0 b).indicator (fun _ => ENNReal.ofReal p) v ≤
      ENNReal.ofReal (b * p) := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hp, mul_comm]
  have h7 : ∫⁻ v in Ioc 0 √B, μ {ω | v < X ω} ≤ ENNReal.ofReal √B := by
    calc ∫⁻ v in Ioc 0 √B, μ {ω | v < X ω} ≤ ∫⁻ _ in Ioc 0 √B, 1 :=
          lintegral_mono fun v => prob_le_one
      _ = ENNReal.ofReal √B := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, one_mul]
  have h8 : ∫⁻ v in Ioi √B, μ {ω | v < X ω} ≤ ENNReal.ofReal √B + ENNReal.ofReal (b * p) := by
    calc ∫⁻ v in Ioi √B, μ {ω | v < X ω} ≤ ∫⁻ v in Ioi √B, (ENNReal.ofReal (B * v ^ (-2 : ℝ)) +
          (Ioc 0 b).indicator (fun _ => ENNReal.ofReal p) v) :=
          setLIntegral_mono' measurableSet_Ioi fun v hv => h1 v (hq.trans hv)
      _ = ENNReal.ofReal √B +
            ∫⁻ v in Ioi √B, (Ioc 0 b).indicator (fun _ => ENNReal.ofReal p) v := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioc), h5]
      _ ≤ _ := add_le_add le_rfl h6
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hX, ← Ioc_union_Ioi_eq_Ioi hq.le]
  refine (lintegral_union_le _ _ _).trans ((add_le_add h7 h8).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add hq.le (mul_nonneg hb0 hp),
    ← ENNReal.ofReal_add hq.le (by positivity)]
  congr 1
  ring

 
theorem lintegral_sq_le_of_tail {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (h0 : ∀ ω, 0 ≤ Y ω)
    {b B p : ℝ} (hb : ∀ ω, Y ω ≤ b) (hB : 0 < B) (hp : 0 ≤ p)
    (h : ∀ u, 0 < u → μ {ω | u < Y ω} ≤ ENNReal.ofReal (B / u ^ 4 + p)) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ ≤ ENNReal.ofReal (2 * √B + b ^ 2 * p) := by
  refine lintegral_le_of_tail (hY.pow_const 2) (fun ω => sq_nonneg _)
    (fun ω => pow_le_pow_left₀ (h0 ω) (hb ω) 2) hB hp fun v hv => ?_
  have h1 : {ω | v < Y ω ^ 2} = {ω | √v < Y ω} := by
    ext ω
    refine ⟨fun h2 => ?_, fun h2 => Real.lt_sq_of_sqrt_lt h2⟩
    have h3 : √v < √(Y ω ^ 2) := Real.sqrt_lt_sqrt hv.le h2
    rwa [Real.sqrt_sq (h0 ω)] at h3
  have h2 : √v ^ 4 = v ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  rw [h1, ← h2]
  exact h √v (Real.sqrt_pos.2 hv)

theorem integral_sq_le_of_tail {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (h0 : ∀ ω, 0 ≤ Y ω)
    {b B p : ℝ} (hb : ∀ ω, Y ω ≤ b) (hB : 0 < B) (hp : 0 ≤ p)
    (h : ∀ u, 0 < u → μ {ω | u < Y ω} ≤ ENNReal.ofReal (B / u ^ 4 + p)) :
    ∫ ω, Y ω ^ 2 ∂μ ≤ 2 * √B + b ^ 2 * p := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    (hY.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_sq_le_of_tail hY h0 hb hB hp h)

end CovarianceLoss.UniformLoss
