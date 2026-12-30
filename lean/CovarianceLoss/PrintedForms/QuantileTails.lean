import CovarianceLoss.QuantilePosterior.PrintedRecursion













namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.HilbertCoupling.QuantileProcess CovarianceLoss.QuantilePosterior
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {a c k : ℝ}
  {V : ℕ → Ω → Interior} {S : ℕ → Ω → Path}

 
theorem isTightMeasureSet_difference {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {G : Ω' → Path} (h : PrintedRecursion a c k V S P)
    (hG : IsGaussianPath G (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q)
    {n m : ℕ → ℕ} {r : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 r)) :
    IsTightMeasureSet (range fun i => P.map ((fun ω => √(n i : ℝ) • S (n i + 1) ω) -
      fun ω => √(n i : ℝ) • S (m i + 1) ω)) := by
  have h1 := tendstoInDistribution_raw h.indicatorFamily h.ranks h.tails hG
  exact tight_difference (first_tail (E := Path) h1 hn)
    (shifted_tail (E := Path) h1 hn hm (one_pos.trans hr) hR)

omit [IsProbabilityMeasure P] in


theorem indepFun_difference (h : PrintedRecursion a c k V S P) {n N : ℕ}
    (hN : n ≤ N) (s : ℝ) :
    IndepFun (fun ω => s • (S (n + 1) ω - S (N + 1) ω)) (fun ω => s • S (N + 1) ω) P :=
  (h.indepFun_tails hN).comp (φ := fun p : Path => s • p) (ψ := fun p : Path => s • p)
    (continuous_const_smul s).measurable (continuous_const_smul s).measurable

end CovarianceLoss.PrintedForms
