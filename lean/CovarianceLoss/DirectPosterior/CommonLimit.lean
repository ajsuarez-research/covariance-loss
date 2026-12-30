import CovarianceLoss.DirectPosterior.CompactTails
import CovarianceLoss.DirectPosterior.Determining
import CovarianceLoss.DirectPosterior.IdenticallyDistributed
import CovarianceLoss.EmpiricalContinuation




















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal

universe u

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

section StrongLaw

variable (q : (k : ℕ) → Kernel (History X E k) E) [∀ k, IsMarkovKernel (q k)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B : ℝ}

 
theorem boundedMartingale_residuals (x : X) (hΦ : StronglyMeasurable Φ) (hB : ∀ e, ‖Φ e‖ ≤ B) :
    BoundedMartingale (continuation q x) (futureFiltration E x)
      (fun n y => ∑ i ∈ Finset.range n, (Φ (y i) - featureMean q Φ x i y)) fun _ => 2 * B := by
  have h1 (n : ℕ) (y : ℕ → E) :
      ∑ i ∈ Finset.range (n + 1), (Φ (y i) - featureMean q Φ x i y) -
        ∑ i ∈ Finset.range n, (Φ (y i) - featureMean q Φ x i y) =
      Φ (y n) - featureMean q Φ x n y := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have h2 (i : ℕ) (y : ℕ → E) : ‖featureMean q Φ x i y‖ ≤ B := by
    have h3 := norm_integral_le_of_norm_le_const (μ := q i (withStart x i y)) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h3
  constructor
  · exact ae_of_all _ fun y => by simp
  · intro n
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hin := Finset.mem_range.1 hi
    have hm : Measurable[futureFiltration E x n] (withStart x n : (ℕ → E) → _) :=
      Measurable.of_comap_le le_rfl
    exact (hΦ.comp_measurable ((measurable_pi_apply (⟨i, hin⟩ : Fin n)).comp
      (measurable_snd.comp hm))).sub
        ((stronglyMeasurable_featureMean hΦ x i).mono ((futureFiltration E x).mono hin.le))
  · intro n
    refine ae_of_all _ fun y => ?_
    rw [h1, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB (y n)) (h2 n y))
  · intro n
    have hu : Integrable (fun y : ℕ → E => Φ (y n)) (continuation q x) :=
      Integrable.of_bound (hΦ.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable B
        (ae_of_all _ fun y => hB (y n))
    have hv : Integrable (featureMean q Φ x n) (continuation q x) :=
      Integrable.of_bound ((stronglyMeasurable_featureMean hΦ x n).mono
        ((futureFiltration E x).le n)).aestronglyMeasurable B (ae_of_all _ (h2 n))
    have h4 := condExp_of_condDistrib (measurable_withStart x n) (measurable_pi_apply n)
      (continuation_draw q x n) (g := fun p => Φ p.2) (hΦ.comp_measurable measurable_snd) hu
    simp_rw [h1]
    refine (condExp_sub hu hv (futureFiltration E x n)).trans ?_
    rw [condExp_of_stronglyMeasurable ((futureFiltration E x).le n)
      (stronglyMeasurable_featureMean hΦ x n) hv]
    filter_upwards [h4] with y hy
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hy



theorem ae_residual_series [TopologicalSpace.SeparableSpace H] (x : X) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ e, ‖Φ e‖ ≤ B) :
    (∀ᵐ y ∂continuation q x, ∃ s : H, Tendsto (fun n => ∑ i ∈ Finset.range n,
      ((i : ℝ) + 1)⁻¹ • (Φ (y i) - featureMean q Φ x i y)) atTop (𝓝 s)) ∧
    ∀ᵐ y ∂continuation q x, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, (Φ (y i) - featureMean q Φ x i y)) atTop (𝓝 0) := by
  have h1 := ae_average_of_series (boundedMartingale_residuals q x hΦ hB)
  simpa only [Finset.sum_range_succ, add_sub_cancel_left] using h1

variable {q}



theorem ae_average_joinedPath [TopologicalSpace.SeparableSpace H] (x : X)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ e, ‖Φ e‖ ≤ B) {Θ : (ℕ → E) → H}
    (hΘ : ∀ᵐ y ∂continuation q x, Tendsto (fun k => featureMean q Φ x k y) atTop (𝓝 (Θ y)))
    {n : ℕ} (c : Fin n → E) :
    ∀ᵐ y ∂continuation q x, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ •
      ∑ i ∈ Finset.range N, Φ (joinedPath c y i)) atTop (𝓝 (Θ y)) := by
  filter_upwards [hΘ, (ae_residual_series q x hΦ hB).2] with y h1 h2
  refine tendsto_average_joinedPath c y ?_
  have h3 := h2.add h1.cesaro_smul
  rw [zero_add] at h3
  refine h3.congr fun N => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp only [sub_add_cancel]



theorem IsCid.ae_tendsto_integral [TopologicalSpace.SeparableSpace H] (h : IsCid q) (x : X)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ e, ‖Φ e‖ ≤ B) {n : ℕ} (c : Fin n → E) :
    ∀ᵐ y ∂continuation q x, ∃ u : H,
      Tendsto (fun k => ∫ e, Φ e ∂(pathOpinion q x k y : Measure E)) atTop (𝓝 u) ∧
      Tendsto (fun k => ∫ e, Φ e ∂(empiricalProbability k (joinedPath c y) : Measure E))
        atTop (𝓝 u) := by
  obtain ⟨Θ, _, _, h1, _⟩ := h.exists_bounded_feature_limit x hΦ hB
  filter_upwards [h1, ae_average_joinedPath x hΦ hB h1 c] with y h2 h3
  refine ⟨Θ y, h2, ?_⟩
  simp_rw [empiricalProbability_integral _ _ hΦ]
  exact h3.comp (tendsto_add_atTop_nat 1)

end StrongLaw

section Weak

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]

omit [StandardBorelSpace E] [Nonempty E] in
theorem lintegral_testFun_eq (z : TestIndex E) (p : ProbabilityMeasure E) :
    ∫⁻ e, testFun z e ∂(p : Measure E) =
      ENNReal.ofReal (∫ e, (testFun z e : ℝ) ∂(p : Measure E)) := by
  rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, ENNReal.ofReal_toReal]
  exact ((testFun z).lintegral_lt_top_of_nnreal _).ne




theorem IsCid.ae_exists_common_limit (h : IsCid q) (x : X) {n : ℕ} (c : Fin n → E) :
    ∀ᵐ y ∂continuation q x, ∃ p : ProbabilityMeasure E,
      Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 p) ∧
      Tendsto (fun k => empiricalProbability k (joinedPath c y)) atTop (𝓝 p) := by
  obtain ⟨D, -, hDK, -, hDq⟩ := exists_compact_tails (q 0 (start x)) (Set.finite_range c)
  have hDA (j : ℕ) : MeasurableSet (D j)ᶜ := (hDK j).measurableSet.compl
  have h1 : ∀ᵐ y ∂continuation q x, ∀ᶠ j in atTop, ∀ k,
      (pathOpinion q x k y : Measure E) (D j)ᶜ ≤ 2⁻¹ ^ j := by
    refine ae_eventually_tail_le (q := q 0 (start x))
      (fun j => h.martingale_measureReal x (hDA j)) (fun j => ?_) hDq
    have h2 (y : ℕ → E) : (pathOpinion q x 0 y : Measure E) = q 0 (start x) := by
      change q 0 (withStart x 0 y) = _
      rw [withStart_zero_eq]
    simp only [h2, integral_const, probReal_univ, one_smul]
    exact (ofReal_measureReal (measure_ne_top _ _)).le
  have h2 : ∀ᵐ y ∂continuation q x, ∀ z : TestIndex E, ∃ u : ℝ,
      Tendsto (fun k => ∫ e, (testFun z e : ℝ) ∂(pathOpinion q x k y : Measure E)) atTop (𝓝 u) ∧
      Tendsto (fun k => ∫ e, (testFun z e : ℝ)
        ∂(empiricalProbability k (joinedPath c y) : Measure E)) atTop (𝓝 u) := by
    refine ae_all_iff.2 fun z => h.ae_tendsto_integral x (B := 1) ?_ (fun e => ?_) c
    · exact (NNReal.continuous_coe.comp (testFun z).continuous).stronglyMeasurable
    · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast testFun_le_one z e
  have h3 : ∀ᵐ y ∂continuation q x, ∀ j : ℕ, ∃ u : ℝ,
      Tendsto (fun k => (pathOpinion q x k y : Measure E).real (D j)ᶜ) atTop (𝓝 u) ∧
      Tendsto (fun k => (empiricalProbability k (joinedPath c y) : Measure E).real (D j)ᶜ)
        atTop (𝓝 u) := by
    refine ae_all_iff.2 fun j => ?_
    have h4 := h.ae_tendsto_integral x (Φ := (D j)ᶜ.indicator fun _ => (1 : ℝ)) (B := 1)
      (stronglyMeasurable_const.indicator (hDA j)) (fun e => ?_) c
    · simpa only [integral_indicator_const _ (hDA j), smul_eq_mul, mul_one] using h4
    · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  choose u hu hu' using hy2
  refine exists_common_weak_limit (c := fun z => ENNReal.ofReal (u z))
    (isTight_opinions_of_tail hDK hy1) (isTight_of_eventually fun ε hε => ?_) (fun z => ?_)
    fun z => ?_
  · have h4 : Tendsto (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨j, hj, hj'⟩ := (hy1.and (h4.eventually (gt_mem_nhds hε))).exists
    obtain ⟨v, hv, hv'⟩ := hy3 j
    have h5 : ENNReal.ofReal v < ε := by
      refine lt_of_le_of_lt (le_of_tendsto (ENNReal.tendsto_ofReal hv)
        (Eventually.of_forall fun k => ?_)) hj'
      rw [ofReal_measureReal (measure_ne_top _ _)]
      exact hj k
    refine ⟨D j, hDK j, ?_⟩
    filter_upwards [(ENNReal.tendsto_ofReal hv').eventually (gt_mem_nhds h5)] with k hk
    rw [ofReal_measureReal (measure_ne_top _ _)] at hk
    exact hk.le
  · simp only [lintegral_testFun_eq]
    exact ENNReal.tendsto_ofReal (hu z)
  · simp only [lintegral_testFun_eq]
    exact ENNReal.tendsto_ofReal (hu' z)

end Weak

end CovarianceLoss.DirectPosterior
