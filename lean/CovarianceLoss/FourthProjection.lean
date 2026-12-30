import CovarianceLoss.HilbertCoupling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {V U : Ω → H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem norm_sq_memLp_two (hV : MemLp V 4 μ) : MemLp (fun ω ↦ ‖V ω‖ ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hV.aestronglyMeasurable.norm.pow 2)).mpr
  change Integrable (fun ω ↦ (‖V ω‖ ^ 2) ^ 2) μ
  simp_rw [← pow_mul]
  exact hV.integrable_norm_pow (by decide : 2 * 2 ≠ 0)

theorem projected_second_moment_gap (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (hU : U =ᵐ[μ] μ[V | m]) :
    let Y := fun ω ↦ ‖V ω‖ ^ 2
    let Z := fun ω ↦ ‖U ω‖ ^ 2
    let R := μ[Y | m] - Z
    (0 ≤ᵐ[μ] R) ∧ (∫ ω, R ω ∂μ) = ∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ := by
  intro Y Z R
  have hu : MemLp U 2 μ := (hV.condExp (m := m) (by norm_num)).ae_eq hU.symm
  have hv : Integrable Y μ := hV.norm.integrable_sq
  have hz : Integrable Z μ := hu.norm.integrable_sq
  have he : (fun ω ↦ ‖μ[V | m] ω‖ ^ 2) ≤ᵐ[μ] μ[Y | m] := by
    have h : Integrable (fun ω ↦ ‖V ω‖ ^ (↑(2 : ℕ) : ℝ)) μ := by
      simpa only [Real.rpow_natCast] using hv
    simpa only [Real.rpow_natCast] using
      (Integrable.norm_condExp_rpow_le (m := m) (f := V) (by norm_num) h)
  constructor
  · filter_upwards [he, hU] with ω h h'
    exact sub_nonneg.mpr (show Z ω ≤ μ[Y | m] ω by simpa only [Z, h'] using h)
  · have hc := squared_error hm hV hU (MemLp.zero : MemLp (0 : Ω → H) 2 μ)
      aestronglyMeasurable_const
    simp only [Pi.zero_apply, sub_zero] at hc
    rw [hc]
    exact (integral_sub integrable_condExp hz).trans (by rw [integral_condExp hm])

theorem projected_fourth_moment_identity (hm : m ≤ m₀) (hV : MemLp V 4 μ)
    (hU : U =ᵐ[μ] μ[V | m]) :
    let Y := fun ω ↦ ‖V ω‖ ^ 2
    let Z := fun ω ↦ ‖U ω‖ ^ 2
    let R := μ[Y | m] - Z
    (∫ ω, ‖V ω‖ ^ 4 ∂μ) - (∫ ω, ‖U ω‖ ^ 4 ∂μ) - (∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) ^ 2 =
      (∫ ω, (Y ω - μ[Y | m] ω) ^ 2 ∂μ) + Var[R; μ] + 2 * ∫ ω, Z ω * R ω ∂μ := by
  intro Y Z R
  have hV₂ := hV.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hYr : MemLp Y 2 μ := norm_sq_memLp_two hV
  have hZr : MemLp Z 2 μ :=
    norm_sq_memLp_two ((hV.condExp (m := m) (by norm_num)).ae_eq hU.symm)
  have hC := hYr.condExp (m := m) (by norm_num)
  have hR : MemLp R 2 μ := hC.sub hZr
  have hc := squared_error hm hYr (EventuallyEq.rfl : μ[Y | m] =ᵐ[μ] μ[Y | m])
    (MemLp.zero : MemLp (0 : Ω → ℝ) 2 μ) aestronglyMeasurable_const
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs] at hc
  have hz : Integrable (fun ω ↦ Z ω * R ω) μ := hZr.integrable_mul hR
  have he : (∫ ω, μ[Y | m] ω ^ 2 ∂μ) = (∫ ω, Z ω ^ 2 ∂μ) +
      (∫ ω, R ω ^ 2 ∂μ) + 2 * ∫ ω, Z ω * R ω ∂μ := by
    have hs : Integrable (fun ω ↦ Z ω ^ 2 + R ω ^ 2) μ := hZr.integrable_sq.add hR.integrable_sq
    rw [← integral_add hZr.integrable_sq hR.integrable_sq, ← integral_const_mul,
      ← integral_add hs (hz.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [R, Pi.sub_apply]
    ring
  rw [hc, he, variance_eq_sub hR, (projected_second_moment_gap hm hV₂ hU).2]
  have hy (ω : Ω) : Y ω ^ 2 = ‖V ω‖ ^ 4 := (pow_mul _ 2 2).symm
  have hu (ω : Ω) : Z ω ^ 2 = ‖U ω‖ ^ 4 := (pow_mul _ 2 2).symm
  simp only [hy, hu, Pi.pow_apply]
  ring

theorem projected_fourth_moment (hm : m ≤ m₀) (hV : MemLp V 4 μ)
    (hU : U =ᵐ[μ] μ[V | m]) :
    (∫ ω, ‖U ω‖ ^ 4 ∂μ) + (∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ‖V ω‖ ^ 4 ∂μ := by
  have he := projected_fourth_moment_identity hm hV hU
  have hR := (projected_second_moment_gap hm (hV.mono_exponent (by norm_num)) hU).1
  apply sub_nonneg.mp
  rw [← sub_sub, he]
  refine add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (variance_nonneg _ _)) (mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_))
  filter_upwards [hR] with ω h
  exact mul_nonneg (sq_nonneg _) h

theorem nested_fourth_moment {l : MeasurableSpace Ω} (hl : l ≤ m) (hm : m ≤ m₀)
    (hV : MemLp V 4 μ) (hU : U =ᵐ[μ] μ[V | m]) {W : Ω → H}
    (hW : W =ᵐ[μ] μ[V | l]) :
    (∫ ω, ‖W ω‖ ^ 4 ∂μ) +
        ((∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) + ∫ ω, ‖U ω - W ω‖ ^ 2 ∂μ) ^ 2 ≤
      ∫ ω, ‖V ω‖ ^ 4 ∂μ := by
  have hv := hV.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hw := (hv.condExp (m := l) (by norm_num)).ae_eq hW.symm
  have hwm : AEStronglyMeasurable[m] W μ :=
    ((stronglyMeasurable_condExp.mono hl).aestronglyMeasurable).congr hW.symm
  rw [squared_error hm hv hU hw hwm, sub_add_cancel]
  exact projected_fourth_moment (hl.trans hm) hV hW

end CovarianceLoss.HilbertCoupling
