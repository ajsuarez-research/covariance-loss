import CovarianceLoss.CountableVariation
import CovarianceLoss.GaussianInterval.DisplacementTest










namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)] {q : Measure E} [IsProbabilityMeasure q]

omit [MeasurableSingletonClass E] [IsProbabilityMeasure q] in
 
theorem ae_mass_ne_zero [IsFiniteMeasure q] : ∀ᵐ y ∂q, q.real {y} ≠ 0 := by
  rw [ae_iff_of_countable]
  intro y hy h
  exact hy ((measureReal_eq_zero_iff).1 h)



theorem tendsto_integral_of_tendsto_mass
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y}))) {g : ℕ → E → ℝ}
    {g₀ : E → ℝ} {C : ℝ} (hC : ∀ n y, |g n y| ≤ C)
    (hg : ∀ y, q.real {y} ≠ 0 → Tendsto (fun n => g n y) atTop (𝓝 (g₀ y))) :
    Tendsto (fun n => ∫ y, g n y ∂p n) atTop (𝓝 (∫ y, g₀ y ∂q)) := by
  have hm (n : ℕ) : StronglyMeasurable (g n) := (measurable_of_countable _).stronglyMeasurable
  have h1 : Tendsto (fun n => ∫ y, g n y ∂q) atTop (𝓝 (∫ y, g₀ y ∂q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hm n).aestronglyMeasurable)
      (integrable_const C) (fun n => ae_of_all _ fun y => hC n y)
      (ae_mass_ne_zero.mono fun y hy => hg y hy)
  have h2 : Tendsto (fun n => tvDist (p n) q * C) atTop (𝓝 0) := by
    have h3 := (tendsto_half_tvDist hp).const_mul (2 * C)
    rw [mul_zero] at h3
    exact h3.congr fun n => by ring
  have h3 : Tendsto (fun n => ∫ y, g n y ∂p n - ∫ y, g n y ∂q) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_integral_sub_le_tvDist (hm n) (hC n)) h2
  simpa using h3.add h1

 
theorem tendsto_integral_of_tendsto_mass_const
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y}))) {f : E → ℝ} {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) : Tendsto (fun n => ∫ y, f y ∂p n) atTop (𝓝 (∫ y, f y ∂q)) :=
  tendsto_integral_of_tendsto_mass hp (fun _ => hC) fun _ _ => tendsto_const_nhds



theorem tendsto_mass_of_ne {y : E} {u : E → ℝ} (hu : Summable u)
    (hle : ∀ n z, z ≠ y → (p n).real {z} ≤ u z)
    (h : ∀ z, z ≠ y → Tendsto (fun n => (p n).real {z}) atTop (𝓝 (q.real {z}))) (z : E) :
    Tendsto (fun n => (p n).real {z}) atTop (𝓝 (q.real {z})) := by
  rcases eq_or_ne z y with rfl | hz
  · have hs : MeasurableSet ({z}ᶜ : Set E) := (measurableSet_singleton z).compl
    have h1 (m : Measure E) [IsProbabilityMeasure m] :
        m.real {z} = 1 - ∑' x, ({z}ᶜ : Set E).indicator (fun x => m.real {x}) x := by
      rw [(indicator_mass_series m hs).2, probReal_compl_eq_one_sub (measurableSet_singleton z)]
      ring
    rw [h1 q]
    simp only [h1 (p _)]
    refine tendsto_const_nhds.sub (tendsto_tsum_of_dominated_convergence
      (hu.abs) (fun x => ?_) (Eventually.of_forall fun n x => ?_))
    · by_cases hx : x = z
      · simp [hx]
      · simpa [Set.indicator_of_mem, hx] using h x hx
    · by_cases hx : x = z
      · simp [hx]
      · rw [Set.indicator_of_mem (by simpa using hx), Real.norm_of_nonneg measureReal_nonneg]
        exact (hle n x hx).trans (le_abs_self _)
  · exact h z hz

end CovarianceLoss.MetropolisSequences
