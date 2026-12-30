import CovarianceLoss.FiniteVariation

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicPath

theorem tendsto_measure_of_row_error {Ω : ℕ → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : ∀ i, Ω i → ℝ} {t e : ℕ → ℝ} {v : ℝ}
    (hz : ∀ i, Integrable (Z i) (μ i)) (ht : Tendsto t atTop (𝓝 v))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ i, (∫ ω, |Z i ω - t i| ∂μ i) ≤ e i)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ε ≤ |Z i ω - v|}) atTop (𝓝 0) := by
  have hl : Tendsto (fun i ↦ ENNReal.ofReal ((e i + |t i - v|) / ε)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((he.add (ht.sub_const v).abs).div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ ↦ bot_le) ?_
  intro i
  have hi := ((hz i).sub (integrable_const v)).abs
  have hI : Integrable (fun ω ↦ |Z i ω - t i|) (μ i) :=
    ((hz i).sub (integrable_const _)).abs
  have hm : ε * (μ i).real {ω | ε ≤ |Z i ω - v|} ≤ e i + |t i - v| := by
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi ε).trans ?_
    refine (integral_mono hi (hI.add (integrable_const |t i - v|))
      (fun ω ↦ abs_sub_le (Z i ω) (t i) v)).trans ?_
    simp only [Pi.add_apply, integral_add hI (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact add_le_add_left (hb i) _
  beta_reduce
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε).mpr ((mul_comm _ _).trans_le hm))

theorem finite_row_limit {Ω : ℕ → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ℱ : ∀ i, Filtration ℕ (m i)} {X Y D : ∀ i, ℕ → Ω i → ℝ}
    {a B : ℝ} (ha : 0 < a) {n k : ℕ → ℕ} {c w : ℕ → ℝ}
    (h : ∀ i, HarmonicPath (μ i) (ℱ i) (X i) (Y i) (D i) (a + n i) B (c i) (w i))
    (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {v : ℝ} (hv : Tendsto (fun i ↦ w i - c i ^ 2) atTop (𝓝 v))
    (hl : Tendsto (fun i ↦ (n i : ℝ) * ∑ j ∈ range (k i),
      (∫ ω, D i j ω ∂μ i) / ((a + n i + j + 1) * (a + n i + j + 2))) atTop (𝓝 0))
    {u : ℝ≥0} (hu : (u : ℝ) = (1 - r⁻¹) * v) :
    Tendsto (fun i ↦ ((μ i).map (fun ω ↦ √(n i : ℝ) * (X i (k i) ω - c i))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 u).toProbabilityMeasure) := by
  have hB := (h 0).bound_nonneg
  have hs (i) : 0 < a + (n i : ℝ) := by positivity
  have hn' (i) : (n i : ℝ) ≤ a + n i := le_add_of_nonneg_left ha.le
  have ht : Tendsto (fun i ↦ √(a + n i)) atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_left _ a ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn))
  refine tendsto_martingaleRow_gaussianReal
    (fun i ↦ (h i).martingaleRow hB (hs i) (hn' i) (k i)) (fun _ ↦ by positivity)
    (ht.const_div_atTop _) (fun i ↦ (h i).sum_stepVariance_le (hs i) (hn' i) (k i)) ?_
  have hmain := (finite_gain_limit ha hn hr hk).mul hv
  rw [← hu] at hmain
  have he := (ht.const_div_atTop (5 * B ^ 2)).add (hl.const_mul 2)
  rw [mul_zero, add_zero] at he
  exact tendsto_measure_of_row_error
    (fun i ↦ integrable_finsetSum (range (k i)) fun _ _ ↦ integrable_condExp)
    hmain he (fun i ↦ (h i).finite_variation_error (hs i) (hn' i) (k i))

end CovarianceLoss.GaussianInterval.HarmonicPath
