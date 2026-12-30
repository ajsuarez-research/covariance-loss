import CovarianceLoss.ProjectionMoments

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : ℕ → Measure H} [∀ i, IsFiniteMeasure (μ i)] {ι : Type*} {b : ι → H}

theorem tight_of_projection_tails (hb : Orthonormal ℝ b) (hi : ∀ i, MemLp id 2 (μ i))
    (hM : ∃ C, ∀ᶠ i in atTop, (∫ x, ‖x‖ ^ 2 ∂μ i) ≤ C)
    (ht : ∀ c : ℝ, 0 < c → ∃ s : Finset ι, ∀ᶠ i in atTop,
      (∫ x, ‖x - ∑ j ∈ s, ⟪b j, x⟫ • b j‖ ^ 2 ∂μ i) ≤ c) :
    IsTightMeasureSet (range μ) := by
  obtain ⟨C, hC⟩ := hM
  refine tight_of_compact_approximation fun r hr δ hδ ↦ ?_
  obtain ⟨d, hd, hdδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  let e := (d : ℝ) / 2
  have he : 0 < e := by
    have h : 0 < (d : ℝ) := by exact_mod_cast hd
    exact half_pos h
  let M := Real.sqrt ((|C| + 1) / e)
  have hM : 0 < M := by unfold M; positivity
  have hM' : C ≤ M ^ 2 * e := by
    rw [show M ^ 2 = (|C| + 1) / e from Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ he.ne']
    linarith [le_abs_self C]
  obtain ⟨s, hs⟩ := ht (r ^ 2 * e) (by positivity)
  obtain ⟨K, hK, hk⟩ := compact_projection_range hb s M
  refine ⟨K, hK, ?_⟩
  filter_upwards [hC, hs] with i hCi hsi
  let f := fun x : H ↦ x - ∑ j ∈ s, ⟪b j, x⟫ • b j
  have h₁ := measure_norm_ge_of_second (f := id) hM (hi i).norm.integrable_sq
    (hCi.trans hM')
  have h₂ := measure_norm_ge_of_second (f := f) hr (projection_integral hb s (hi i)).1 hsi
  have hu : (thickening r K)ᶜ ⊆ {x | M ≤ ‖id x‖} ∪ {x | r ≤ ‖f x‖} := by
    intro x hx
    by_cases h : M ≤ ‖x‖
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hlt ↦ hx (mem_thickening_iff.2
        ⟨_, hk x (le_of_not_ge h), by rw [dist_eq_norm]; exact hlt⟩))
  refine (measure_mono hu).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  rw [← ENNReal.ofReal_add he.le he.le, show e + e = (d : ℝ) from add_halves _,
    ENNReal.ofReal_coe_nnreal]
  exact hdδ.le

theorem tight_of_directional_seconds (hb : Orthonormal ℝ b) (hi : ∀ i, MemLp id 2 (μ i))
    {v : ι → ℝ} {V : ℝ} (hs : HasSum v V)
    (hV : Tendsto (fun i ↦ ∫ x, ‖x‖ ^ 2 ∂μ i) atTop (𝓝 V))
    (hv : ∀ j, Tendsto (fun i ↦ ∫ x, ‖⟪b j, x⟫‖ ^ 2 ∂μ i) atTop (𝓝 (v j))) :
    IsTightMeasureSet (range μ) := by
  refine tight_of_projection_tails hb hi ⟨V + 1, hV.eventually
    (ge_mem_nhds (by linarith : V < V + 1))⟩ ?_
  intro c hc
  obtain ⟨s, hs'⟩ := (hs.eventually (lt_mem_nhds (sub_lt_self V hc))).exists
  have h := hV.sub (tendsto_finsetSum s (fun j _ ↦ hv j))
  refine ⟨s, ?_⟩
  filter_upwards [h.eventually (ge_mem_nhds (sub_lt_comm.mp hs'))] with i hi'
  rw [(projection_integral hb s (hi i)).2]
  exact hi'

end CovarianceLoss.HilbertCoupling
