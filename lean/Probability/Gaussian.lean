import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Agreement.Probability

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {Y : Ω → ℝ} {m : ℝ} {w : ℕ → ℝ≥0} {w' : ℝ≥0}

theorem map_eq_gaussianReal_of_tendsto (hX : ∀ l, Measurable (X l)) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun l => X l ω) atTop (𝓝 (Y ω))) (hw : Tendsto w atTop (𝓝 w'))
    (hl : ∀ l, μ.map (X l) = gaussianReal m (w l)) : μ.map Y = gaussianReal m w' := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hc : Continuous fun y : ℝ => Complex.exp (t * y * Complex.I) := by fun_prop
  have e1 (l : ℕ) : charFun (μ.map (X l)) t = ∫ ω, Complex.exp (t * X l ω * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map (hX l).aemeasurable hc.aestronglyMeasurable]
  have e2 : charFun (μ.map Y) t = ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable hc.aestronglyMeasurable]
  have h1 : Tendsto (fun l => charFun (μ.map (X l)) t) atTop (𝓝 (charFun (μ.map Y) t)) := by
    simp_rw [e1, e2]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun l => (hc.measurable.comp (hX l)).aestronglyMeasurable) (integrable_const _)
      (fun l => ae_of_all _ fun ω => ?_) (h.mono fun ω hω => (hc.tendsto _).comp hω)
    have h2 := Complex.norm_exp_ofReal_mul_I (t * X l ω)
    rw [Complex.ofReal_mul] at h2
    exact h2.le
  have h2 : Tendsto (fun l => charFun (μ.map (X l)) t) atTop
      (𝓝 (charFun (gaussianReal m w') t)) := by
    simp_rw [hl, charFun_gaussianReal]
    have h3 : Tendsto (fun l => ((w l : ℝ) : ℂ)) atTop (𝓝 ((w' : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp hw)
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.sub ((h3.mul_const _).div_const _))
  exact tendsto_nhds_unique h1 h2

end Limit

section Sine

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (t φ : ℝ)

theorem integral_sin_eq_im :
    ∫ x, Real.sin (t * x + φ) ∂μ = (Complex.exp (φ * Complex.I) * charFun μ t).im := by
  have hi : Integrable (fun x : ℝ => Complex.exp (φ * Complex.I) * Complex.exp (t * x * Complex.I))
      μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [charFun_apply_real, ← integral_const_mul]
  have h := Complex.imCLM.integral_comp_comm hi
  simp only [Complex.imCLM_apply] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only []
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_im, add_comm]

variable {μ}

theorem integral_sin_gaussianReal (v : ℝ≥0) :
    ∫ y, Real.sin (t * y + φ) ∂(gaussianReal 0 v) =
      Real.exp (-(t ^ 2 / 2 * v)) * Real.sin φ := by
  have h : Complex.exp (t * (0 : ℝ) * Complex.I - v * t ^ 2 / 2) =
      ((Real.exp (-(t ^ 2 / 2 * v)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [integral_sin_eq_im, charFun_gaussianReal, h, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_im, mul_comm]

end Sine

end Agreement.Probability
