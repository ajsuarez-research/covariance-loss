import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

theorem variance_sum_infinitePi {ζ : ℕ → E → ℝ} (hm : ∀ i, Measurable (ζ i))
    (hζ : ∀ i, MemLp (ζ i) 2 P) (n : ℕ) :
    Var[fun ω : ℕ → E => ∑ i ∈ range n, ζ i (ω i); Measure.infinitePi fun _ : ℕ => P] =
      ∑ i ∈ range n, Var[ζ i; P] := by
  have he (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i) (Measure.infinitePi fun _ : ℕ => P)
      P := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have h1 := IndepFun.variance_sum (μ := Measure.infinitePi fun _ : ℕ => P)
    (X := fun i ω => ζ i (ω i)) (s := range n)
    (fun i _ => (hζ i).comp_measurePreserving (he i)) fun i _ j _ hij =>
      (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := ζ) hm).indepFun hij
  have h2 : (∑ i ∈ range n, fun ω : ℕ → E => ζ i (ω i)) =
      fun ω => ∑ i ∈ range n, ζ i (ω i) := by
    funext ω
    rw [Finset.sum_apply]
  rw [h2] at h1
  rw [h1]
  exact sum_congr rfl fun i _ => (he i).variance_fun_comp (hm i).aemeasurable

end CovarianceLoss.Intervention
