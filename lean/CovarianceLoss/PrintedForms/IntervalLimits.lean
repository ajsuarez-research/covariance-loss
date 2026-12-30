import CovarianceLoss.TransportDef
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real










namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

 
theorem tendsto_integral_of_Icc {Q : ℕ → Measure ℝ} (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    {G : Measure ℝ} [hG : IsProbabilityMeasure G]
    (h : ∀ s u : ℝ, Tendsto (fun n => Q n (Icc s u)) atTop (𝓝 (G (Icc s u)))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, f y ∂(Q n)) atTop (𝓝 (∫ y, f y ∂G)) := by
  classical
  let G' : ProbabilityMeasure ℝ := ⟨G, hG⟩
  let μ : ℕ → ProbabilityMeasure ℝ :=
    fun n => if h : IsProbabilityMeasure (Q n) then ⟨Q n, h⟩ else G'
  have hμ : ∀ᶠ n in atTop, (μ n : Measure ℝ) = Q n := hQ.mono fun n hn => by
    have h1 : μ n = ⟨Q n, hn⟩ := dite_eq_left hn
    rw [h1]
    rfl
  have h1 : Tendsto μ atTop (𝓝 G') := by
    refine (isPiSystem_Icc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
      ?_ ?_ ?_
    · rintro _ ⟨s, u, -, rfl⟩
      exact measurableSet_Icc
    · intro U hU x hx
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
      refine ⟨Icc (x - ε / 2) (x + ε / 2), ⟨x - ε / 2, x + ε / 2, by simp only [id]; linarith, rfl⟩,
        Icc_mem_nhds (by linarith) (by linarith), fun y hy => hεU ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rintro _ ⟨s, u, -, rfl⟩
      rw [← ENNReal.tendsto_coe]
      simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      refine (h s u).congr' (hμ.mono fun n hn => ?_)
      change Q n (Icc s u) = (μ n : Measure ℝ) (Icc s u)
      rw [hn]
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 f
  exact h2.congr' (hμ.mono fun n hn => by rw [hn])

end CovarianceLoss.PrintedForms
