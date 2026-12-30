import CovarianceLoss.GaussianInterval.SquareSumLimits
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.Convergence











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {Z : ℕ → Ω → ℝ}

 
noncomputable def condDrift (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Z : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  μ[Z (k + 1) - Z k | 𝒢 k]

 
noncomputable def tailDrift (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal |condDrift μ 𝒢 Z (n + k) ω|

 
noncomputable def totalDrift (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' k, condDrift μ 𝒢 Z k ω

theorem stronglyMeasurable_condDrift (k : ℕ) : StronglyMeasurable[𝒢 k] (condDrift μ 𝒢 Z k) :=
  stronglyMeasurable_condExp

theorem measurable_condDrift (k : ℕ) : Measurable (condDrift μ 𝒢 Z k) :=
  ((stronglyMeasurable_condDrift k).mono (𝒢.le k)).measurable

theorem integrable_condDrift (k : ℕ) : Integrable (condDrift μ 𝒢 Z k) μ := integrable_condExp

theorem measurable_tailDrift (n : ℕ) : Measurable (tailDrift μ 𝒢 Z n) :=
  Measurable.tsum fun k => (measurable_condDrift (n + k)).norm.ennreal_ofReal

 
theorem condDrift_ae_eq [IsFiniteMeasure μ] (hZa : StronglyAdapted 𝒢 Z)
    (hZi : ∀ n, Integrable (Z n) μ) (k : ℕ) :
    condDrift μ 𝒢 Z k =ᵐ[μ] μ[Z (k + 1) | 𝒢 k] - Z k := by
  refine (condExp_sub (hZi (k + 1)) (hZi k) (𝒢 k)).trans ?_
  rw [condExp_of_stronglyMeasurable (𝒢.le k) (hZa k) (hZi k)]

theorem predictablePart_apply (n : ℕ) (ω : Ω) :
    predictablePart Z 𝒢 μ n ω = ∑ k ∈ range n, condDrift μ 𝒢 Z k ω := by
  rw [predictablePart, Finset.sum_apply]
  rfl

theorem martingalePart_apply (n : ℕ) (ω : Ω) :
    martingalePart Z 𝒢 μ n ω = Z n ω - ∑ k ∈ range n, condDrift μ 𝒢 Z k ω := by
  rw [martingalePart, Pi.sub_apply, predictablePart_apply]

 
theorem martingalePart_sub_succ (k : ℕ) (ω : Ω) :
    martingalePart Z 𝒢 μ k ω - martingalePart Z 𝒢 μ (k + 1) ω =
      Z k ω - Z (k + 1) ω + condDrift μ 𝒢 Z k ω := by
  rw [martingalePart_apply, martingalePart_apply, sum_range_succ]
  ring

section Tail

 
theorem ofReal_abs_sum_sub_tsum_le {d : ℕ → ℝ} (h : ∑' k, ENNReal.ofReal |d k| ≠ ∞) (n : ℕ) :
    ENNReal.ofReal |∑ k ∈ range n, d k - ∑' k, d k| ≤ ∑' k, ENNReal.ofReal |d (n + k)| := by
  have h1 : Summable fun k => |d k| := by
    refine (ENNReal.summable_toReal h).congr fun k => ?_
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  have h2 : Summable d := h1.of_abs
  have h3 : ∑ k ∈ range n, d k - ∑' k, d k = -∑' k, d (n + k) := by
    have h4 := h2.sum_add_tsum_nat_add n
    have h5 : ∑' k, d (k + n) = ∑' k, d (n + k) := tsum_congr fun k => by rw [add_comm]
    rw [← h4, h5]
    ring
  have h6 : Summable fun k => |d (n + k)| :=
    ((summable_nat_add_iff n).2 h1).congr fun k => by rw [add_comm]
  have h7 : |∑' k, d (n + k)| ≤ ∑' k, |d (n + k)| := by
    have h8 := norm_tsum_le_tsum_norm (f := fun k => d (n + k)) (by simpa only [Real.norm_eq_abs])
    simpa only [Real.norm_eq_abs] using h8
  rw [h3, abs_neg]
  refine (ENNReal.ofReal_le_ofReal h7).trans (le_of_eq ?_)
  exact ENNReal.ofReal_tsum_of_nonneg (fun k => abs_nonneg _) h6



theorem ofReal_abs_sum_sub_totalDrift_le {ω : Ω} (h : tailDrift μ 𝒢 Z 0 ω ≠ ∞) (n : ℕ) :
    ENNReal.ofReal |∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω| ≤
      tailDrift μ 𝒢 Z n ω := by
  simp only [tailDrift, totalDrift, zero_add] at h ⊢
  exact ofReal_abs_sum_sub_tsum_le h n

theorem lintegral_tailDrift (n : ℕ) : ∫⁻ ω, tailDrift μ 𝒢 Z n ω ∂μ =
    ∑' k, ∫⁻ ω, ENNReal.ofReal |condDrift μ 𝒢 Z (n + k) ω| ∂μ :=
  lintegral_tsum fun k => (measurable_condDrift (n + k)).norm.ennreal_ofReal.aemeasurable

 
theorem tendsto_lintegral_tailDrift (h : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ ω, tailDrift μ 𝒢 Z n ω ∂μ) atTop (𝓝 0) := by
  rw [lintegral_tailDrift] at h
  simp only [zero_add] at h
  refine (ENNReal.tendsto_sum_nat_add _ h).congr fun n => ?_
  rw [lintegral_tailDrift]
  exact tsum_congr fun k => by rw [add_comm]

theorem ae_tailDrift_ne_top (h : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, tailDrift μ 𝒢 Z 0 ω ≠ ∞ := by
  filter_upwards [ae_lt_top (measurable_tailDrift 0) h] with ω hω using hω.ne

end Tail

 
theorem exists_measurable_limit_version {𝒰 : MeasurableSpace Ω} {Y : ℕ → Ω → ℝ} {Y' : Ω → ℝ}
    (hY : ∀ n, Measurable[𝒰] (Y n))
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω))) :
    ∃ Y'' : Ω → ℝ, Measurable[𝒰] Y'' ∧ Y' =ᵐ[μ] Y'' := by
  refine ⟨fun ω => (limsup (fun n => ENNReal.ofReal (Y n ω)) atTop).toReal -
    (limsup (fun n => ENNReal.ofReal (-Y n ω)) atTop).toReal,
    (Measurable.limsup fun n => (hY n).ennreal_ofReal).ennreal_toReal.sub
      (Measurable.limsup fun n => (hY n).neg.ennreal_ofReal).ennreal_toReal, ?_⟩
  filter_upwards [h] with ω hω
  have h1 := ((ENNReal.continuous_ofReal.tendsto _).comp hω).limsup_eq
  have h2 := ((ENNReal.continuous_ofReal.tendsto _).comp hω.neg).limsup_eq
  have h3 : limsup (fun n => ENNReal.ofReal (Y n ω)) atTop = ENNReal.ofReal (Y' ω) := h1
  have h4 : limsup (fun n => ENNReal.ofReal (-Y n ω)) atTop = ENNReal.ofReal (-Y' ω) := h2
  rw [h3, h4, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 (Y' ω) with h5 | h5
  · rw [max_eq_left h5, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h5, max_eq_left (by linarith), zero_sub, neg_neg]

section Convergence

theorem ae_tendsto_sum_condDrift (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ range n, condDrift μ 𝒢 Z k ω) atTop
      (𝓝 (totalDrift μ 𝒢 Z ω)) := by
  filter_upwards [ae_tailDrift_ne_top hδ] with ω hω
  have h1 : Tendsto (fun n => tailDrift μ 𝒢 Z n ω) atTop (𝓝 0) := by
    simp only [tailDrift, zero_add] at hω ⊢
    exact (ENNReal.tendsto_sum_nat_add _ hω).congr fun n => tsum_congr fun k => by rw [add_comm]
  have h2 : Tendsto (fun n => ENNReal.ofReal
      |∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      (ofReal_abs_sum_sub_totalDrift_le hω)
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at h3
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => le_of_eq ?_) h3)
  rw [Function.comp_apply, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]

theorem aestronglyMeasurable_totalDrift (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) :
    AEStronglyMeasurable (totalDrift μ 𝒢 Z) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun _ => (Finset.measurable_fun_sum _ fun k _ =>
    measurable_condDrift k).aestronglyMeasurable) (ae_tendsto_sum_condDrift hδ)

 
theorem eLpNorm_sum_sub_totalDrift_le (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) (n : ℕ) :
    eLpNorm (fun ω => ∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω) 1 μ ≤
      ∫⁻ ω, tailDrift μ 𝒢 Z n ω ∂μ := by
  have h1 : AEStronglyMeasurable (fun ω => ∑ k ∈ range n, condDrift μ 𝒢 Z k ω -
      totalDrift μ 𝒢 Z ω) μ :=
    (Finset.measurable_fun_sum _ fun k _ => measurable_condDrift k).aestronglyMeasurable.sub
      (aestronglyMeasurable_totalDrift hδ)
  rw [eLpNorm_one_eq_lintegral_eNorm h1]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_tailDrift_ne_top hδ] with ω hω
  rw [Real.eNorm_eq_ofReal_abs]
  exact ofReal_abs_sum_sub_totalDrift_le hω n

theorem integrable_totalDrift (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) :
    Integrable (totalDrift μ 𝒢 Z) μ := by
  have h1 := eLpNorm_sum_sub_totalDrift_le hδ 0
  simp only [range_zero, sum_empty, zero_sub] at h1
  have h2 : eLpNorm (fun ω => -totalDrift μ 𝒢 Z ω) 1 μ = eLpNorm (totalDrift μ 𝒢 Z) 1 μ :=
    eLpNorm_neg _ _ _
  rw [h2] at h1
  exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (h1.trans_lt hδ.lt_top))

variable [IsProbabilityMeasure μ]



theorem exists_limit_of_drift (hZa : StronglyAdapted 𝒢 Z) (hZ : UniformIntegrable Z 1 μ)
    (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) : ∃ Z' : Ω → ℝ, Measurable[⨆ n, 𝒢 n] Z' ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω)) := by
  have hZi (n : ℕ) : Integrable (Z n) μ := memLp_one_iff_integrable.1 (hZ.memLp one_ne_zero n)
  have hL := martingale_martingalePart (μ := μ) hZa hZi
  have hbdd : ⨆ n, eLpNorm (martingalePart Z 𝒢 μ n) 1 μ < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.add_lt_top.2 ⟨hZ.iSup_eLpNorm_lt,
      hδ.lt_top⟩)
    refine (eLpNorm_sub_le le_rfl).trans (add_le_add (le_iSup (fun n => eLpNorm (Z n) 1 μ) n) ?_)
    have h1 : AEStronglyMeasurable (predictablePart Z 𝒢 μ n) μ :=
      ((stronglyAdapted_predictablePart' n).mono (𝒢.le n)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm h1]
    refine lintegral_mono fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, predictablePart_apply]
    refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _, tailDrift]
    simp only [zero_add]
    exact CompleteLattice.summable.sum_le_tsum _ fun k _ => zero_le
  have h1 := hL.submartingale.ae_tendsto_limitProcess hbdd
  have h2 : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop
      (𝓝 (𝒢.limitProcess (martingalePart Z 𝒢 μ) μ ω + totalDrift μ 𝒢 Z ω)) := by
    filter_upwards [h1, ae_tendsto_sum_condDrift hδ] with ω h3 h4
    refine (h3.add h4).congr fun n => ?_
    rw [martingalePart_apply, sub_add_cancel]
  obtain ⟨Z', h3, h4⟩ := exists_measurable_limit_version (𝒰 := ⨆ n, 𝒢 n) (fun n =>
    ((hZa n).mono (le_iSup (fun n => 𝒢 n) n)).measurable) h2
  refine ⟨Z', h3, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  rwa [← h6]



theorem tendsto_eLpNorm_of_drift (hZ : UniformIntegrable Z 1 μ)
    (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞) {Z' : Ω → ℝ}
    (hZ' : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω))) : Integrable Z' μ ∧
      Tendsto (fun n => eLpNorm (Z n - Z') 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (martingalePart Z 𝒢 μ n - (Z' - totalDrift μ 𝒢 Z)) 1 μ) atTop
        (𝓝 0) := by
  have hZi (n : ℕ) : Integrable (Z n) μ := memLp_one_iff_integrable.1 (hZ.memLp one_ne_zero n)
  have h1 : MemLp Z' 1 μ := hZ.memLp_of_ae_tendsto hZ' one_ne_zero
  have h2 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hZi n).aestronglyMeasurable) h1 hZ.unifIntegrable hZ'
  refine ⟨memLp_one_iff_integrable.1 h1, h2, ?_⟩
  have h3 := h2.add (tendsto_lintegral_tailDrift hδ)
  rw [zero_add] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => ?_
  have h4 : martingalePart Z 𝒢 μ n - (Z' - totalDrift μ 𝒢 Z) = (Z n - Z') -
      fun ω => ∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω := by
    funext ω
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, martingalePart_apply]
    ring
  rw [h4]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add le_rfl (eLpNorm_sum_sub_totalDrift_le hδ n))

end Convergence

end CovarianceLoss.GaussianInterval
