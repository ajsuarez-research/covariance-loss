import CovarianceLoss.SpectralCollapse.StepContinuation








namespace CovarianceLoss.SpectralCollapse.StepWeights

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → E) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] {Φ : E → H}




theorem featureCovariance_terminal (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (w.opinion Q₀ n x)) {Θ : (ℕ → E) → H}
    (hΘ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ Φ n x k y) atTop (𝓝 (Θ y))) :
    featureCovariance (w.continuationLaw Q₀ n x) Θ =
      w.tailFactor n • featureCovariance (w.opinion Q₀ n x) Φ := by
  obtain ⟨hΘ2, -, -⟩ := w.featureVariance_terminal Q₀ n x hΦ hi hΘ
  have hdiag (u : H) : ⟪featureCovariance (w.continuationLaw Q₀ n x) Θ u, u⟫ =
      w.tailFactor n * ⟪featureCovariance (w.opinion Q₀ n x) Φ u, u⟫ := by
    have hiu : MemLp (fun z => ⟪u, Φ z⟫) 2 (w.opinion Q₀ n x) := hi.const_inner (𝕜 := ℝ) u
    have h1 : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
        Tendsto (fun k => w.meanPath Q₀ (fun z => ⟪u, Φ z⟫) n x k y) atTop (𝓝 ⟪u, Θ y⟫) := by
      have h0 : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ k, Integrable Φ (w.forecast Q₀ n x k y) :=
        ae_all_iff.2 fun k => (w.ae_memLp_forecast Q₀ n x hΦ hi k).mono fun y hy =>
          hy.integrable one_le_two
      filter_upwards [hΘ, h0] with y h2 h3
      have h4 : Tendsto (fun k => ⟪u, w.meanPath Q₀ Φ n x k y⟫) atTop (𝓝 ⟪u, Θ y⟫) :=
        ((innerSL ℝ u).continuous.tendsto _).comp h2
      refine h4.congr fun k => ?_
      exact (integral_inner (𝕜 := ℝ) (h3 k) u).symm
    have hs : StronglyMeasurable fun z => ⟪u, Φ z⟫ := stronglyMeasurable_const.inner hΦ
    have h5 := (w.featureVariance_terminal Q₀ n x (Φ := fun z => ⟪u, Φ z⟫)
      (Θ := fun y => ⟪u, Θ y⟫) hs hiu h1).2.2
    exact (featureCovariance_diagonal hΘ2 u).trans
      (h5.trans (congrArg (w.tailFactor n * ·) (featureCovariance_diagonal hi u).symm))
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  change _ = ⟪w.tailFactor n • featureCovariance (w.opinion Q₀ n x) Φ u, v⟫
  rw [real_inner_smul_left, real_polarize _ (featureCovariance_positive _ Θ) u v,
    real_polarize _ (featureCovariance_positive _ Φ) u v, hdiag, hdiag, hdiag]
  ring

end CovarianceLoss.SpectralCollapse.StepWeights
