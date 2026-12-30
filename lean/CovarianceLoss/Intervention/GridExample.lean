import CovarianceLoss.GaussianInterval.ConditionalLaws
import CovarianceLoss.Intervention.GaussianKernel
import CovarianceLoss.Intervention.GridSharpness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

 
theorem smoothRatio_gaussian : SmoothRatio (gaussianReal 0 1) (gaussianReal (1 / 2) 1) stdPDF
    fun x => x / 2 - 1 / 8 where
  measurable := continuous_stdPDF.measurable
  pos := stdPDF_pos
  base := gaussianReal_of_var_ne_zero 0 one_ne_zero
  contDiff := by fun_prop
  law := by
    rw [← shiftLaw_gaussianReal, shiftLaw]
    refine congrArg _ (funext fun x => ?_)
    rw [id]
    congr 2
    ring
  integrable := by
    have h1 : deriv (fun x : ℝ => x / 2 - 1 / 8) = fun _ => 1 / 2 := by
      funext x
      simp
    have h2 : unitEnvelope (fun _ => 1 / 2) = fun _ => (1 / 2 : ℝ) := by
      have h3 : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
      funext x
      rw [unitEnvelope, h3.image_const, csSup_singleton]
      norm_num
    rw [h1, h2]
    exact integrable_const _

 
theorem integral_cos_gaussianReal (m : ℝ) :
    ∫ x, Real.cos x ∂(gaussianReal m 1) = Real.exp (-1 / 2) * Real.cos m := by
  simpa using integral_cos_mul_gaussianReal 1 m



theorem driftCoefficient_sin :
    driftCoefficient (gaussianReal (1 / 2) 1) Real.sin (fun x => x / 2 - 1 / 8) =
      -(Real.exp (-1 / 2) * Real.cos (1 / 2) / 24) := by
  have h1 : deriv (fun x : ℝ => x / 2 - 1 / 8) = fun _ => 1 / 2 := by
    funext x
    simp
  rw [driftCoefficient, h1, Real.deriv_sin, integral_mul_const, integral_cos_gaussianReal]
  ring

 
theorem abs_driftCoefficient_sin_sub_lt :
    |-(Real.exp (-1 / 2) * Real.cos (1 / 2) / 24) - (-0.02217836)| < 0.000000005 := by
  have hx : Real.exp (-1 / 2) * Real.exp (-1 / 2) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have hx0 := Real.exp_pos (-1 / 2)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hc1 := Real.sum_lt_cos (x := 1 / 2) (by norm_num) (n := 4) (by decide) (by norm_num)
  have hc2 := Real.cos_lt_sum (x := 1 / 2) (by norm_num) (n := 5) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc1 hc2
  set x := Real.exp (-1 / 2)
  set c := Real.cos (1 / 2)
  have h1 : x < 0.60653066 := by
    by_contra h
    push Not at h
    have h2 : (0.60653066 : ℝ) * 0.60653066 ≤ x * x := mul_self_le_mul_self (by norm_num) h
    nlinarith
  have h2 : 0.6065306 < x := by
    by_contra h
    push Not at h
    have h2 : x * x ≤ 0.6065306 * 0.6065306 := mul_self_le_mul_self hx0.le h
    nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

theorem driftCoefficient_sin_neg :
    driftCoefficient (gaussianReal (1 / 2) 1) Real.sin (fun x => x / 2 - 1 / 8) < 0 := by
  rw [driftCoefficient_sin]
  have h1 := (abs_lt.1 abs_driftCoefficient_sin_sub_lt).2
  norm_num at h1 ⊢
  linarith

theorem abs_deriv_sin_le (y : ℝ) : |deriv Real.sin y| ≤ 1 := by
  rw [Real.deriv_sin]
  exact Real.abs_cos_le_one y

variable {a γ c C : ℝ} {J : ℕ → ℕ}




theorem exists_gaussian_drift_bounds (hJ : Monotone J) (hp : PowerLaw J γ c C) (hc : 0 < c)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) : ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ᶠ n : ℕ in atTop,
      -(A₂ * (n : ℝ) ^ (1 / 2 - 2 * γ)) ≤ meanDrift (gaussianReal (1 / 2) 1)
        (dyadicGrid smoothRatio_gaussian.volume_ac hJ).kernel Real.sin a n ∧
      meanDrift (gaussianReal (1 / 2) 1)
        (dyadicGrid smoothRatio_gaussian.volume_ac hJ).kernel Real.sin a n ≤
          -(A₁ * (n : ℝ) ^ (1 / 2 - 2 * γ)) := by
  have hκ := driftCoefficient_sin_neg
  obtain ⟨A₁, A₂, h1, h2, h3⟩ := exists_meanDrift_bounds (a := a) smoothRatio_gaussian hJ
    Real.contDiff_sin Real.abs_sin_le_one abs_deriv_sin_le hκ.ne hp hc hγ hγ'
  set κ := driftCoefficient (gaussianReal (1 / 2) 1) Real.sin fun x => x / 2 - 1 / 8
  refine ⟨-κ * A₁, -κ * A₂, mul_pos (neg_pos.2 hκ) h1, mul_pos (neg_pos.2 hκ) h2, ?_⟩
  filter_upwards [h3] with n hn
  rw [le_div_iff_of_neg hκ, div_le_iff_of_neg hκ] at hn
  constructor <;> nlinarith [hn.1, hn.2]




theorem refining_grid_gaussian_example (ha : 0 < a) (hJ : Monotone J) (hγ : 0 < γ) (hc : 0 < c)
    (hp : PowerLaw J γ c C) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let R := (dyadicGrid smoothRatio_gaussian.volume_ac hJ).rule ha
    let P := gaussianReal (1 / 2) 1
    (1 / 4 < γ → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Real.sin y ∂P ∈ equalTailed (R.terminalLaw Real.sin n (samplePrefix n ω)) α})
        atTop (𝓝 (ENNReal.ofReal (1 - α)))) ∧
    (γ = 1 / 4 → limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Real.sin y ∂P ∈ equalTailed (R.terminalLaw Real.sin n (samplePrefix n ω)) α})
        atTop < ENNReal.ofReal (1 - α)) ∧
    (γ < 1 / 4 → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Real.sin y ∂P ∈ equalTailed (R.terminalLaw Real.sin n (samplePrefix n ω)) α})
        atTop (𝓝 0)) := by
  refine refining_grid_sharpness smoothRatio_gaussian ha hJ hγ hc hp Real.contDiff_sin
    Real.abs_sin_le_one abs_deriv_sin_le (fun h => ?_) hα
  have h1 := driftCoefficient_sin_neg
  rw [driftCoefficient, h, neg_zero, zero_div] at h1
  exact lt_irrefl _ h1

end CovarianceLoss.Intervention
