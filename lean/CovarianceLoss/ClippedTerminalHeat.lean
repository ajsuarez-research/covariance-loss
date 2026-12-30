import CovarianceLoss.ClippedSeries

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

theorem gaussian_clip_bound (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |heat c t x - clip c x| ≤ √t * (∫ z, |z| ∂gaussianReal 0 1) := by
  have hi : Integrable (fun z => clip c (x + √t * z)) (gaussianReal 0 1) := by
    refine Integrable.of_bound ((lipschitz_clip c).continuous.comp_aestronglyMeasurable
      (by fun_prop)) c (ae_of_all _ fun z => ?_)
    exact abs_le.mpr (clip_mem hc _)
  have hi' : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  rw [heat_eq_integral hc ht, ← integral_const_mul]
  have he : clip c x = ∫ _ : ℝ, clip c x ∂gaussianReal 0 1 := by simp
  conv_lhs => rhs; rw [he]
  rw [← integral_sub hi (integrable_const _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi'.const_mul _) ?_)
  filter_upwards with z
  have hz := (lipschitz_clip c).dist_le_mul (x + √t * z) x
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] using hz

theorem SignRow.terminal_heat [IsProbabilityMeasure μ] (h : SignRow μ ℱ S Y s x c)
    {L : Ω → ℝ} (hl : ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 (L ω))) (j : ℕ) :
    ∫ ω, |heat c (remaining s j) (S j ω) - clip c (L ω)| ∂μ ≤
      √(remaining s j) * ((∫ z, |z| ∂gaussianReal 0 1) + 1) := by
  have hm := h.clock.controlled.process.memLp j 2
  have hi := ((hm.sub (h.clock.tail_sq h.clock.controlled hl j).1).integrable one_le_two).abs
  let d := √(remaining s j) * (∫ z, |z| ∂gaussianReal 0 1)
  have hp (ω : Ω) : |heat c (remaining s j) (S j ω) - clip c (L ω)| ≤ d + |S j ω - L ω| := by
    have hx := (lipschitz_clip c).dist_le_mul (S j ω) (L ω)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hx
    exact (abs_sub_le _ (clip c (S j ω)) _).trans
      (add_le_add (gaussian_clip_bound h.cutoff (h.clock.positive j) _) hx)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_const d).add hi) (ae_of_all _ hp)).trans ?_
  simp only [Pi.add_def, Pi.sub_def] at hi ⊢
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, mul_add,
    mul_one]
  exact add_le_add le_rfl (h.clock.tail_abs h.clock.controlled hl j)

end CovarianceLoss.GaussianInterval.Clipped
