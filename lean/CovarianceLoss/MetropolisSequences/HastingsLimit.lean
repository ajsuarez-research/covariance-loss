import CovarianceLoss.Intervention.MetropolisFreeze
import CovarianceLoss.MetropolisSequences.CountableLimits












namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  (H : Kernel E E) [IsMarkovKernel H]



theorem mass_mul_metropolisKernel (q : Measure E) [IsProbabilityMeasure q] {y z : E} (hz : z ≠ y) :
    q.real {y} * (metropolisKernel H q y).real {z} =
      min (q.real {y} * (H y).real {z}) (q.real {z} * (H z).real {y}) := by
  have h : q {y} * metropolisKernel H q y {z} = min (q {y} * H y {z}) (q {z} * H z {y}) :=
    mul_hastings_singleton (constProposal H Unit) (Kernel.const Unit q) () hz
  have h1 (a b : E) : q {a} * H a {b} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h2 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_min (h1 _ _) (h1 _ _), ENNReal.toReal_mul,
    ENNReal.toReal_mul] at h2

 
theorem metropolisKernel_mass_le (q : Measure E) {y z : E} (hz : z ≠ y) :
    (metropolisKernel H q y).real {z} ≤ (H y).real {z} :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (hastings_compl_le (constProposal H Unit) (Kernel.const Unit q) () y (by simpa using hz.symm))



noncomputable def acceptRate (H : Kernel E E) (q : Measure E) (x y : E) : ℝ :=
  min 1 (q.real {x} * (H x).real {y} / (q.real {y} * (H y).real {x}))



theorem metropolisKernel_mass_eq [DecidableEq E] (q : Measure E) [IsProbabilityMeasure q] {y : E}
    (hy : q.real {y} ≠ 0) (x : E) : (metropolisKernel H q y).real {x} =
      acceptRate H q x y * (H y).real {x} +
        if x = y then 1 - ∑' z, acceptRate H q z y * (H y).real {z} else 0 := by
  have hq : 0 < q.real {y} := lt_of_le_of_ne measureReal_nonneg hy.symm
  have h1 {x : E} (hx : x ≠ y) :
      (metropolisKernel H q y).real {x} = acceptRate H q x y * (H y).real {x} := by
    have h2 := mass_mul_metropolisKernel H q hx
    rcases (measureReal_nonneg (μ := H y) (s := {x})).eq_or_lt with h3 | h3
    · rw [← h3, mul_zero]
      exact le_antisymm ((metropolisKernel_mass_le H q hx).trans h3.symm.le) measureReal_nonneg
    · refine mul_left_cancel₀ hy (h2.trans ?_)
      have h4 : 0 < q.real {y} * (H y).real {x} := mul_pos hq h3
      rw [acceptRate, mul_left_comm, min_mul_of_nonneg _ _ h4.le, one_mul,
        div_mul_cancel₀ _ h4.ne']
  by_cases hx : x = y
  · subst hx
    have h2 : HasSum (fun z => (metropolisKernel H q x).real {z}) 1 := by
      have h3 := indicator_mass_series (metropolisKernel H q x) MeasurableSet.univ
      rw [Set.indicator_univ, probReal_univ] at h3
      exact h3.2 ▸ h3.1.hasSum
    have h3 : HasSum (fun z => if z = x then
        (metropolisKernel H q x).real {x} - acceptRate H q x x * (H x).real {x} else 0)
          ((metropolisKernel H q x).real {x} - acceptRate H q x x * (H x).real {x}) :=
      hasSum_ite_eq x _
    have h4 : (fun z => acceptRate H q z x * (H x).real {z}) = fun z =>
        (metropolisKernel H q x).real {z} - if z = x then
          (metropolisKernel H q x).real {x} - acceptRate H q x x * (H x).real {x} else 0 := by
      funext z
      by_cases hz : z = x
      · simp [hz]
      · simp [hz, h1 hz]
    rw [h4, (h2.sub h3).tsum_eq, ite_eq_left rfl]
    ring
  · rw [ite_eq_right hx, add_zero, h1 hx]

variable {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)] {q : Measure E}
  [IsProbabilityMeasure q]



theorem tendsto_metropolisKernel_mass
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y}))) {y : E}
    (hy : q.real {y} ≠ 0) (z : E) :
    Tendsto (fun n => (metropolisKernel H (p n) y).real {z}) atTop
      (𝓝 ((metropolisKernel H q y).real {z})) := by
  refine tendsto_mass_of_ne (y := y) (u := fun z => (H y).real {z}) ?_
    (fun n z hz => metropolisKernel_mass_le H (p n) hz) (fun z hz => ?_) z
  · simpa using (indicator_mass_series (H y) MeasurableSet.univ).1
  · have h1 {m : Measure E} [IsProbabilityMeasure m] (hm : m.real {y} ≠ 0) :
        (metropolisKernel H m y).real {z} =
          min (m.real {y} * (H y).real {z}) (m.real {z} * (H z).real {y}) / m.real {y} := by
      rw [← mass_mul_metropolisKernel H m hz, mul_div_cancel_left₀ _ hm]
    rw [h1 hy]
    refine ((((hp y).mul_const _).min ((hp z).mul_const _)).div (hp y) hy).congr' ?_
    filter_upwards [(hp y).eventually_ne hy] with n hn
    exact (h1 hn).symm



theorem tendsto_metropolisKernel_integral
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y}))) {y : E}
    (hy : q.real {y} ≠ 0) {f : E → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ z, f z ∂metropolisKernel H (p n) y) atTop
      (𝓝 (∫ z, f z ∂metropolisKernel H q y)) :=
  tendsto_integral_of_tendsto_mass_const (tendsto_metropolisKernel_mass H hp hy) hC

end CovarianceLoss.MetropolisSequences
