import CovarianceLoss.ZeroLossLaw
import CovarianceLoss.GaussianInterval.PolyaExit

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}

theorem terminalLaw_eq_stick_of_step_zero (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (h0 : ∀ k y, pathStepLoss (R.future n) (R.futureSmoothing n) f x k y = 0) :
    R.terminalLaw f n x = (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ z, f z ∂(p : Measure E)) := by
  rw [R.terminalLaw_eq_terminalFeature ha hf hB n x]
  apply R.terminalFeature_eq_stick_of_second ha n x hf.stronglyMeasurable
    (memLp_two_of_abs_le hf hB)
  rw [← R.terminalLaw_eq_terminalFeature ha hf hB n x, R.terminalLaw_apply hf,
    integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop)]
  have ht := (R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x
  have hv := ((R.harmonicSteps n).harmonicPath (by positivity) hf hB x).integral_terminal_sq
    (by positivity) ht 1
  simp only [R.future_zero, Nat.cast_one, Real.sqrt_one, one_mul, pathLoss, h0, integral_zero,
    zero_div, tsum_zero, sub_zero, one_div, inv_mul_eq_div] at hv
  simpa only [featureVariance, Real.norm_eq_abs, sq_abs] using hv

omit [Nonempty E] in
theorem polya_step_zero (ha : 0 < a) (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ)
    (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    pathStepLoss ((polyaRule q ha).future n) ((polyaRule q ha).futureSmoothing n) f x k y = 0 := by
  have h (z : E) : (polyaRule q ha).futureSmoothing n k (withStart x k y, z) =
      Measure.dirac z := by
    rw [futureSmoothing, Kernel.comap_apply]
    exact polyaRule_smoothing q ha _ _ z
  simp only [pathStepLoss, h, variance_dirac, integral_zero]

theorem polya_terminalLaw (ha : 0 < a) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    (polyaRule q ha).terminalLaw f n x =
      (stickLaw (a + n) (by positivity) ((polyaRule q ha).opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ z, f z ∂(p : Measure E)) :=
  (polyaRule q ha).terminalLaw_eq_stick_of_step_zero ha n x hf hB
    (polya_step_zero ha q f n x)

theorem stick_terminalBounds (ha : 0 < a) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : (n : ℝ) ≤ a) :
    let ν := (stickLaw a ha q).map (fun p : ProbabilityMeasure E ↦ ∫ z, f z ∂(p : Measure E))
    (∫ z, z ∂ν) = (∫ y, f y ∂q) ∧ TerminalBounds ν a B Var[f; q] 0 n := by
  let x : Fin 0 → E := Fin.elim0
  have hq : (polyaRule q ha).opinion 0 x = q := by
    rw [polyaRule_opinion]
    simp [div_self ha.ne']
  have hl := polya_terminalLaw ha q hf hB 0 x
  have hm := (polyaRule q ha).integral_terminalLaw ha hf hB 0 x
  have ht := ((polyaRule q ha).harmonicSteps 0).terminalBounds
    (by positivity) hf hB x (n := n) (by simpa)
  rw [← terminalLaw_apply _ hf, future_zero] at ht
  simp only [pathLoss, polya_step_zero, integral_zero, zero_div, tsum_zero, mul_zero,
    hq, Nat.cast_zero, add_zero] at ht hm hl
  rw [hl] at ht hm
  exact ⟨hm, ht⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
