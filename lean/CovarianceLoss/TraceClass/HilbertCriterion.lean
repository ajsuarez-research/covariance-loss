import CovarianceLoss.HilbertProjections
import Mathlib.MeasureTheory.Measure.LevyConvergence




















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Set Filter Metric InnerProductSpace
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]



noncomputable def projectionTail (μ : Measure H) (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    ℝ≥0∞ := ∫⁻ x, ‖x - U.starProjection x‖ₑ ^ 2 ∂μ

variable [BorelSpace H] [SecondCountableTopology H]

 
theorem charFun_projection (μ : Measure H) (U : Submodule ℝ H) [U.HasOrthogonalProjection] (t : U) :
    charFun (μ.map U.orthogonalProjectionOnto) t = charFun μ (t : H) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

 
theorem tight_of_projection_tail [CompleteSpace H] {μ : ℕ → ProbabilityMeasure H} {g : H → ℂ}
    (hg : ContinuousAt g 0)
    (h : ∀ u : H, Tendsto (fun n => charFun (μ n : Measure H) u) atTop (𝓝 (g u)))
    {U : ℕ → Submodule ℝ H} [∀ m, FiniteDimensional ℝ (U m)]
    (ht : Tendsto (fun m => limsup (fun n => projectionTail (μ n : Measure H) (U m)) atTop) atTop
      (𝓝 0)) : IsTightMeasureSet (range fun n => (μ n : Measure H)) := by
  refine tight_of_compact_approximation fun r hr δ hδ => ?_
  have hr1 : ENNReal.ofReal r ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.2 hr).ne'
  have hr2 : ENNReal.ofReal r ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hc : 0 < ENNReal.ofReal r ^ 2 * (δ / 2) := ENNReal.mul_pos hr1 hδ2.ne'
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  have h1 : IsTightMeasureSet
      (range fun n => ((μ n : Measure H).map (U m).orthogonalProjectionOnto)) := by
    have hp (n : ℕ) : IsProbabilityMeasure
        ((μ n : Measure H).map (U m).orthogonalProjectionOnto) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    refine isTightMeasureSet_of_tendsto_charFun (f := fun t : U m => g t) ?_ fun t => ?_
    · exact ContinuousAt.comp (f := fun t : U m => (t : H)) (by simpa using hg)
        continuous_subtypeVal.continuousAt
    · simpa only [charFun_projection] using h t
  obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h1 _ hδ2
  refine ⟨Subtype.val '' K, hK.image continuous_subtypeVal, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hm] with n hn
  have h2 : (thickening r (Subtype.val '' K))ᶜ ⊆ (U m).orthogonalProjectionOnto ⁻¹' Kᶜ ∪
      {x | ENNReal.ofReal r ^ 2 ≤ ‖x - (U m).starProjection x‖ₑ ^ 2} := by
    intro x hx
    by_cases hx1 : (U m).orthogonalProjectionOnto x ∈ K
    · refine Or.inr (show ENNReal.ofReal r ^ 2 ≤ ‖x - (U m).starProjection x‖ₑ ^ 2 from
        le_of_not_gt fun hlt => hx ?_)
      refine mem_thickening_iff.2 ⟨(U m).starProjection x, ⟨_, hx1, rfl⟩, ?_⟩
      have h3 : ‖x - (U m).starProjection x‖ₑ < ENNReal.ofReal r :=
        lt_of_pow_lt_pow_left 2 hlt
      rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hr, ← dist_eq_norm] at h3
    · exact Or.inl hx1
  refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
  have h4 : (μ n : Measure H) ((U m).orthogonalProjectionOnto ⁻¹' Kᶜ) ≤ δ / 2 := by
    rw [← Measure.map_apply (by fun_prop) hK.measurableSet.compl]
    exact hKμ _ (mem_range_self n)
  have h5 : (μ n : Measure H) {x | ENNReal.ofReal r ^ 2 ≤ ‖x - (U m).starProjection x‖ₑ ^ 2} ≤
      δ / 2 := by
    refine (meas_ge_le_lintegral_div (by fun_prop) hr1 hr2).trans (ENNReal.div_le_of_le_mul ?_)
    rw [mul_comm]
    exact hn.le
  exact (add_le_add h4 h5).trans (ENNReal.add_halves δ).le

omit [SecondCountableTopology H] in
 
theorem tendsto_charFun_of_inner {μ : ℕ → ProbabilityMeasure H} {G : ProbabilityMeasure H}
    (h : ∀ u : H, Tendsto (fun n => (μ n).map fun x => ⟪u, x⟫) atTop
      (𝓝 (G.map fun x => ⟪u, x⟫))) (u : H) :
    Tendsto (fun n => charFun (μ n : Measure H) u) atTop (𝓝 (charFun (G : Measure H) u)) := by
  have he (R : ProbabilityMeasure H) :
      charFun (R : Measure H) u = charFun (R.map fun x => ⟪u, x⟫ : Measure ℝ) 1 := by
    have hx := charFun_map_eq_charFun_map_inner_one
      (μ := (R : Measure H)) measurable_id.aemeasurable u
    rw [Measure.map_id] at hx
    simpa only [ProbabilityMeasure.toMeasure_map, id_eq, real_inner_comm u] using hx
  simp only [he]
  exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h u) 1



theorem tendsto_projections_iff_inner {μ : ℕ → ProbabilityMeasure H} {G : ProbabilityMeasure H} :
    (∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V],
      Tendsto (fun n => (μ n).map V.starProjection) atTop (𝓝 (G.map V.starProjection))) ↔
    ∀ u : H, Tendsto (fun n => (μ n).map fun x => ⟪u, x⟫) atTop (𝓝 (G.map fun x => ⟪u, x⟫)) := by
  constructor
  · intro h u
    have h1 (R : ProbabilityMeasure H) : (R.map fun x => ⟪u, x⟫) =
        (R.map (Submodule.span ℝ {u}).starProjection).map fun x => ⟪u, x⟫ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (⟨u, Submodule.mem_span_singleton_self u⟩ : Submodule.span ℝ {u}) x).symm
    rw [h1 G, show (fun n => (μ n).map fun x => ⟪u, x⟫) = fun n =>
      ((μ n).map (Submodule.span ℝ {u}).starProjection).map fun x => ⟪u, x⟫ from
        funext fun n => h1 (μ n)]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (h (Submodule.span ℝ {u})) (by fun_prop)
  · intro h V _
    have h1 : Tendsto (fun n => (μ n).map V.orthogonalProjectionOnto) atTop
        (𝓝 (G.map V.orthogonalProjectionOnto)) := by
      refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
      simp only [ProbabilityMeasure.toMeasure_map, charFun_projection]
      exact tendsto_charFun_of_inner h t
    have h2 (R : ProbabilityMeasure H) :
        R.map V.starProjection = (R.map V.orthogonalProjectionOnto).map Subtype.val := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    simp only [h2]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 continuous_subtypeVal

 
theorem tendsto_of_inner_of_projectionTail [CompleteSpace H] {μ : ℕ → ProbabilityMeasure H}
    {G : ProbabilityMeasure H}
    (h : ∀ u : H, Tendsto (fun n => (μ n).map fun x => ⟪u, x⟫) atTop
      (𝓝 (G.map fun x => ⟪u, x⟫))) {U : ℕ → Submodule ℝ H} [∀ m, FiniteDimensional ℝ (U m)]
    (ht : Tendsto (fun m => limsup (fun n => projectionTail (μ n : Measure H) (U m)) atTop) atTop
      (𝓝 0)) : IsTightMeasureSet (range fun n => (μ n : Measure H)) ∧ Tendsto μ atTop (𝓝 G) := by
  have h1 := tight_of_projection_tail (g := charFun (G : Measure H)) (by fun_prop)
    (tendsto_charFun_of_inner h) ht
  obtain ⟨P, hP, hlim⟩ := limit_of_tight_inner_laws h1 h
  exact ⟨h1, eq_of_inner_laws hP ▸ hlim⟩





theorem tendsto_of_finite_projections [CompleteSpace H] {μ : ℕ → ProbabilityMeasure H}
    {G : ProbabilityMeasure H}
    (h : ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V],
      Tendsto (fun n => (μ n).map V.starProjection) atTop (𝓝 (G.map V.starProjection)))
    {U : ℕ → Submodule ℝ H} [∀ m, FiniteDimensional ℝ (U m)]
    (ht : Tendsto (fun m => limsup (fun n => projectionTail (μ n : Measure H) (U m)) atTop) atTop
      (𝓝 0)) : IsTightMeasureSet (range fun n => (μ n : Measure H)) ∧ Tendsto μ atTop (𝓝 G) :=
  tendsto_of_inner_of_projectionTail (tendsto_projections_iff_inner.1 h) ht

end CovarianceLoss.TraceClass
