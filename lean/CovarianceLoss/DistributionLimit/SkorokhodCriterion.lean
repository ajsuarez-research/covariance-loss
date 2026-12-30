import CovarianceLoss.DistributionLimit.SkorokhodCoordinates
import CovarianceLoss.DistributionLimit.SupFunctional
import CovarianceLoss.GaussianInterval.SkorokhodWeak












namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter unitInterval
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Oscillation

 
noncomputable def denseLevels : Set I := insert 1 (range (TopologicalSpace.denseSeq I))

instance : Countable denseLevels := ((countable_range _).insert _).to_subtype

instance : Nonempty denseLevels := ⟨⟨1, mem_insert _ _⟩⟩

 
noncomputable def blockIncrement (k : ℕ) (i : denseLevels) (g : I → ℝ) : ℝ :=
  g i - g (gridPoint k (blockIndex k i))

theorem measurable_blockIncrement (k : ℕ) (i : denseLevels) : Measurable (blockIncrement k i) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)



theorem isPathFunctional_oscillation (k : ℕ) :
    IsPathFunctional fun g => truncatedSup (blockIncrement k) g / 2 := by
  refine isPathFunctional_iSup (measurable_blockIncrement k) one_le_two fun i g g' δ h => ?_
  have h1 : blockIncrement k i g - blockIncrement k i g' = (g i - g' i) -
      (g (gridPoint k (blockIndex k i)) - g' (gridPoint k (blockIndex k i))) := by
    rw [blockIncrement, blockIncrement]
    ring
  rw [h1, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

 
theorem exists_blockIncrement_gt (f : SkorokhodSpace) (k : ℕ) {ε : ℝ} {t : I}
    (ht : ε < |f t - f (gridPoint k (blockIndex k t))|) :
    ∃ i : denseLevels, ε < |blockIncrement k i f| := by
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with h1 | h1
  · exact ⟨⟨1, mem_insert _ _⟩, by rwa [h1] at ht⟩
  have h2 : ∀ᶠ u in 𝓝[>] t, blockIndex k u = blockIndex k t :=
    tendsto_pure.1 (((isCadlag_blockIndex k).isRightContinuous t).tendsto.trans
      (nhds_discrete ℕ ▸ le_rfl))
  have h3 : ∀ᶠ u in 𝓝[>] t, ε < |f u - f (gridPoint k (blockIndex k t))| :=
    (((f.isCadlag.isRightContinuous t).tendsto.sub_const _).abs).eventually_const_lt ht
  obtain ⟨d, hd, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h1).1 (h2.and h3)
  obtain ⟨u, hut⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hd)
  obtain ⟨h5, h6⟩ := h4 hut
  exact ⟨⟨_, mem_insert_of_mem _ (mem_range_self u)⟩, by rw [blockIncrement, h5]; exact h6⟩

end Oscillation

section Criterion

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {M : ∀ n, Ω n → SkorokhodSpace} {Z : Ω' → SkorokhodSpace}

 
theorem tendsto_integral_levels (hMt : ∀ n t, Measurable fun ω => M n ω t)
    (hZt : ∀ t, Measurable fun ω => Z ω t)
    (h : ∀ H : (I → ℝ) → ℝ, IsPathFunctional H →
      Tendsto (fun n => ∫ ω, H (M n ω) ∂(μ n)) atTop (𝓝 (∫ ω, H (Z ω) ∂μ')))
    {k : ℕ} (τ : Fin k → I) (G : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (fun j => M n ω (τ j)) ∂(μ n)) atTop
      (𝓝 (∫ ω, G (fun j => Z ω (τ j)) ∂μ')) := by
  have hm (n : ℕ) : Measurable fun ω => fun j => M n ω (τ j) :=
    Measurable.of_eval fun j => hMt n (τ j)
  have hmZ : Measurable fun ω => fun j => Z ω (τ j) := Measurable.of_eval fun j => hZt (τ j)
  let ν (n : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
    ⟨(μ n).map fun ω j => M n ω (τ j),
      (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance⟩
  let ν' : ProbabilityMeasure (Fin k → ℝ) := ⟨μ'.map fun ω j => Z ω (τ j),
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance⟩
  have hν : Tendsto ν atTop (𝓝 ν') := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun F ⟨C, hC⟩ ⟨L, hL⟩ => ?_
    have hFm : Measurable F := hL.continuous.measurable
    have h1 (n : ℕ) : ∫ x, F x ∂(ν n : Measure (Fin k → ℝ)) =
        ∫ ω, F (fun j => M n ω (τ j)) ∂(μ n) :=
      integral_map (hm n).aemeasurable hFm.aestronglyMeasurable
    have h2 : ∫ x, F x ∂(ν' : Measure (Fin k → ℝ)) = ∫ ω, F (fun j => Z ω (τ j)) ∂μ' :=
      integral_map hmZ.aemeasurable hFm.aestronglyMeasurable
    simp only [h1, h2]
    set K : ℝ := max 1 (max (|F 0| + C) L) with hK
    have hK0 : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    have hKC : |F 0| + C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hKL : (L : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hH : IsPathFunctional fun g : I → ℝ => F (fun j => g (τ j)) / K := by
      refine ⟨(hFm.comp (by fun_prop)).div_const _, fun g => ?_, fun g g' δ hδ => ?_⟩
      · rw [abs_div, abs_of_pos hK0, div_le_one hK0]
        have h3 := hC (fun j => g (τ j)) 0
        rw [Real.dist_eq] at h3
        have h4 := abs_sub_abs_le_abs_sub (F fun j => g (τ j)) (F 0)
        linarith
      · rw [← sub_div, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have h3 : (fun j => g (τ j)) = fun j => g' (τ j) := funext fun j => j.elim0
          rw [h3, sub_self, abs_zero]
          exact mul_nonneg ((abs_nonneg _).trans (hδ 0)) hK0.le
        · have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (τ ⟨0, hk⟩))
          have h3 := hL.dist_le_mul (fun j => g (τ j)) fun j => g' (τ j)
          have h4 : dist (fun j => g (τ j)) (fun j => g' (τ j)) ≤ δ :=
            (dist_pi_le_iff hδ0).2 fun j => by rw [Real.dist_eq]; exact hδ (τ j)
          rw [Real.dist_eq] at h3
          calc _ ≤ (L : ℝ) * dist (fun j => g (τ j)) (fun j => g' (τ j)) := h3
            _ ≤ K * δ := mul_le_mul hKL h4 dist_nonneg hK0.le
            _ = δ * K := mul_comm _ _
    have h5 := (h _ hH).mul_const K
    simpa only [integral_div, div_mul_cancel₀ _ hK0.ne'] using h5
  have h6 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) G
  have h7 (n : ℕ) : ∫ x, G x ∂(ν n : Measure (Fin k → ℝ)) =
      ∫ ω, G (fun j => M n ω (τ j)) ∂(μ n) :=
    integral_map (hm n).aemeasurable G.continuous.measurable.aestronglyMeasurable
  have h8 : ∫ x, G x ∂(ν' : Measure (Fin k → ℝ)) = ∫ ω, G (fun j => Z ω (τ j)) ∂μ' :=
    integral_map hmZ.aemeasurable G.continuous.measurable.aestronglyMeasurable
  simpa only [h7, h8] using h6



theorem tendsto_integral_oscillation (hZ : ∀ ω, Continuous (Z ω))
    (hZt : ∀ t, Measurable fun ω => Z ω t) :
    Tendsto (fun k => ∫ ω, truncatedSup (blockIncrement k) (Z ω) ∂μ') atTop (𝓝 0) := by
  have hm (k : ℕ) : Measurable fun ω => truncatedSup (blockIncrement k) (Z ω) := by
    have h1 := (isPathFunctional_oscillation k).measurable.comp
      (Measurable.of_eval hZt : Measurable fun ω => (Z ω : I → ℝ))
    simpa [Function.comp_def, mul_div_cancel₀] using h1.const_mul 2
  have h := tendsto_integral_of_dominated_convergence (μ := μ') (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ)) (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simpa using h
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncatedSup_nonneg _ _)]
    exact truncatedSup_le_one _ _
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 := SkorokhodSpace.tendstoUniformly_of_tendsto (tendsto_gridPath (hZ ω)) (hZ ω)
    filter_upwards [Metric.tendstoUniformly_iff.1 h1 (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (truncatedSup_nonneg _ _)]
    refine (truncatedSup_le fun i => ?_).trans_lt (half_lt_self hε)
    have h2 := hk i
    rw [Real.dist_eq, gridPath_apply] at h2
    exact h2.le



theorem tendstoInDistribution_of_pathFunctional (hMt : ∀ n t, Measurable fun ω => M n ω t)
    (hZ : ∀ ω, Continuous (Z ω)) (hZt : ∀ t, Measurable fun ω => Z ω t)
    (h : ∀ H : (I → ℝ) → ℝ, IsPathFunctional H →
      Tendsto (fun n => ∫ ω, H (M n ω) ∂(μ n)) atTop (𝓝 (∫ ω, H (Z ω) ∂μ'))) :
    TendstoInDistribution M atTop Z μ μ' := by
  refine tendstoInDistribution_of_grid (fun n => (measurable_of_coordinates (hMt n)).aemeasurable)
    (fun n t => (hMt n t).aemeasurable) hZ hZt
    (fun k _ G => tendsto_integral_levels hMt hZt h _ G) fun ε hε η hη => ?_
  set ε' : ℝ := min 1 ε with hε'
  have hε'0 : 0 < ε' := lt_min one_pos hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_integral_oscillation (μ' := μ') hZ
    hZt).eventually_lt_const (by positivity : 0 < ε' * η))
  refine ⟨K, fun k hk => ?_⟩
  have h1 := (h _ (isPathFunctional_oscillation k)).const_mul 2
  simp only [integral_div, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
  filter_upwards [h1.eventually_lt_const (hK k hk)] with n hn
  have hm : Measurable fun ω => truncatedSup (blockIncrement k) (M n ω) := by
    have h2 := (isPathFunctional_oscillation k).measurable.comp
      (Measurable.of_eval (hMt n) : Measurable fun ω => (M n ω : I → ℝ))
    simpa [Function.comp_def, mul_div_cancel₀] using h2.const_mul 2
  have hi : Integrable (fun ω => truncatedSup (blockIncrement k) (M n ω)) (μ n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncatedSup_nonneg _ _)]
      exact truncatedSup_le_one _ _)
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := μ n)
    (ae_of_all _ fun ω => truncatedSup_nonneg (blockIncrement k) (M n ω)) hi ε'
  have h4 : (μ n).real {ω | ε' ≤ truncatedSup (blockIncrement k) (M n ω)} ≤ η := by
    have h5 := h3.trans hn.le
    exact le_of_mul_le_mul_left h5 hε'0
  have h5 : {ω | ∃ t, ε < |M n ω t - M n ω (gridPoint k (blockIndex k t))|} ⊆
      {ω | ε' ≤ truncatedSup (blockIncrement k) (M n ω)} := by
    rintro ω ⟨t, ht⟩
    obtain ⟨i, hi⟩ := exists_blockIncrement_gt (M n ω) k ht
    exact (min_le_min_left 1 hi.le).trans (truncated_le (blockIncrement k) (M n ω) i)
  refine (measure_mono h5).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h4

end Criterion

end CovarianceLoss.DistributionLimit
