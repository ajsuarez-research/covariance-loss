import CovarianceLoss.ClippedTerminalHeat
import CovarianceLoss.ClippedEnergy
import CovarianceLoss.ClippedRemainder

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

noncomputable def stoppedError (s x ε : ℝ) : ℝ :=
  √(4 * (1 / √ε) ^ 2 / s) + (1 / s + x ^ 2) * (1 / √ε / 2) +
    errorConstant ε * (10 / √s + 1 / (s+1))

theorem SignRow.integrable_heat [IsProbabilityMeasure μ] (h : SignRow μ ℱ S Y s x c)
    (j : ℕ) : Integrable (fun ω => heat c (remaining s j) (S j ω)) μ := by
  have ht := h.clock.positive j
  have hc : Continuous (heat c (remaining s j)) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_heat c ht z).continuousAt
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable
    (h.clock.controlled.process.memLp j 1).aestronglyMeasurable) (√(remaining s j) + c) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  simpa only [sub_add_cancel] using (abs_add_le
    (heat c (remaining s j) (S j ω) - clip c (S j ω)) (clip c (S j ω))).trans
    (add_le_add (abs_heat_sub_clip h.cutoff ht _) (abs_le.mpr (clip_mem h.cutoff _)))

theorem SignRow.stopped_heat [IsProbabilityMeasure μ] (h : SignRow μ ℱ S Y s x c)
    {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ remaining s j) :
    ∫ ω, |Y j ω - heat c (remaining s j) (S j ω)| ∂μ ≤ stoppedError s x ε := by
  have hm := transform_martingale h.clock.row
    (halfCurvature_adapted h.clock.row h.clock.positive c)
    (fun i => ae_of_all _ (halfCurvature_bound h.clock.positive c S i))
    h.clock.jump h.clock.ceiling
  have hi := ((hm.memLp j 1).integrable le_rfl).abs
  have hd := h.total_shortfall.1.mul_const (1 / √ε / 2)
  have hr := integrable_const (μ := μ) (errorConstant ε * (10 / √s + 1 / (s+1)))
  have ha := hi.add hd
  have hY := (h.controlled.process.memLp j 1).integrable le_rfl
  refine (integral_mono_ae (hY.sub (h.integrable_heat j)).abs (ha.add hr) ?_).trans ?_
  · filter_upwards [h.expansion j, h.driftSum_le he j hj, h.error_sum he j hj]
      with ω hh hd' hr'
    simp only [Pi.add_apply, Pi.sub_apply, hh]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_neg]
      exact add_le_add le_rfl hd'
    exact (abs_sum_le_sum_abs _ _).trans hr'
  simp only [Pi.add_def] at ha ⊢
  rw [integral_add ha hr, integral_add hi hd, integral_const, probReal_univ, one_smul,
    integral_mul_const]
  exact add_le_add (add_le_add
    (integral_abs_le_sqrt (hm.memLp j 2) (h.transform_energy he j hj))
    (mul_le_mul_of_nonneg_right h.total_shortfall.2.2 (by positivity))) le_rfl

theorem stoppedError_limit {s x : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto x atTop (𝓝 0)) (ε : ℝ) :
    Tendsto (fun n => stoppedError (s n) (x n) ε) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => 4 * (1 / √ε) ^ 2 / s n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h₂ : Tendsto (fun n => 1 / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h₃ : Tendsto (fun n => 10 / √(s n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs)
  have h₄ : Tendsto (fun n => 1 / (s n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hs)
  have ht := h₁.sqrt.add ((h₂.add (hx.pow 2)).mul_const (1 / √ε / 2))
  simpa only [stoppedError, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    Real.sqrt_zero] using ht.add ((h₃.add h₄).const_mul (errorConstant ε))

theorem tendsto_stopped_heat {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ℱ : ∀ n, Filtration ℕ (m n)} {S Y : ∀ n, ℕ → Ω n → ℝ} {s x : ℕ → ℝ}
    (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c) (hs : Tendsto s atTop atTop)
    (hx : Tendsto x atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) (j : ℕ → ℕ)
    (hj : ∀ n, ε ≤ remaining (s n) (j n)) :
    Tendsto (fun n => ∫ ω, |Y n (j n) ω - heat c (remaining (s n) (j n)) (S n (j n) ω)|
      ∂μ n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (stoppedError_limit hs hx ε)
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (h n).stopped_heat he _ (hj n))

end CovarianceLoss.GaussianInterval.Clipped
