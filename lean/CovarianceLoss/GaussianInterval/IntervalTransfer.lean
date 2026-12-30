import CovarianceLoss.GaussianInterval.UniformCoverage












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
theorem continuous_measure_Icc (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ] :
    Continuous fun p : ℝ × ℝ => γ (Icc p.1 p.2) := by
  have hG : Continuous fun x : ℝ => γ.real (Iic x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h := IntegrableOn.continuousOn_Iic_primitive_Iic (μ := γ) (f := fun _ : ℝ => (1 : ℝ))
      (a₀ := x + 1) (integrable_const 1).integrableOn
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at h
    exact h.continuousAt (Iic_mem_nhds (by linarith))
  have h1 (l u : ℝ) : γ.real (Icc l u) = max (γ.real (Iic u) - γ.real (Iic l)) 0 := by
    rcases le_or_gt l u with h | h
    · rw [max_eq_left (sub_nonneg.2 (measureReal_mono (Iic_subset_Iic.2 h))),
        ← measureReal_congr (Ioc_ae_eq_Icc (μ := γ) (a := l) (b := u)),
        ← measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic]
      congr 1
      ext x
      simp [and_comm]
    · rw [Icc_eq_empty (not_le.2 h), measureReal_empty,
        max_eq_right (sub_nonpos.2 (measureReal_mono (Iic_subset_Iic.2 h.le)))]
  have h2 : (fun p : ℝ × ℝ => γ (Icc p.1 p.2)) = fun p =>
      ENNReal.ofReal (max (γ.real (Iic p.2) - γ.real (Iic p.1)) 0) := by
    funext p
    rw [← h1, ofReal_measureReal]
  rw [h2]
  exact ENNReal.continuous_ofReal.comp (((hG.comp continuous_snd).sub
    (hG.comp continuous_fst)).max continuous_const)

section Transfer

variable {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {μ : ∀ n, Measure (𝒳 n)}




theorem tendsto_measure_between {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
    {X L U : ∀ n, 𝒳 n → ℝ} {l u : ℝ}
    (hX : ∀ s t : ℝ, Tendsto (fun n => μ n {x | X n x ∈ Icc s t}) atTop (𝓝 (γ (Icc s t))))
    (hL : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x | η ≤ |L n x - l|}) atTop (𝓝 0))
    (hU : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x | η ≤ |U n x - u|}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {x | X n x ∈ Icc (L n x) (U n x)}) atTop (𝓝 (γ (Icc l u))) := by
  have hA (η : ℝ) (hη : 0 < η) : Tendsto (fun n => μ n {x | η ≤ |L n x - l|} +
      μ n {x | η ≤ |U n x - u|}) atTop (𝓝 0) := by
    simpa using (hL η hη).add (hU η hη)
  have hgap (n : ℕ) (x : 𝒳 n) {η : ℝ} (h1 : ¬η ≤ |L n x - l|) (h2 : ¬η ≤ |U n x - u|) :
      (l - η < L n x ∧ L n x < l + η) ∧ u - η < U n x ∧ U n x < u + η := by
    rw [not_le, abs_lt] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hlow (n : ℕ) (η : ℝ) : μ n {x | X n x ∈ Icc (l + η) (u - η)} ≤
      μ n {x | X n x ∈ Icc (L n x) (U n x)} +
        (μ n {x | η ≤ |L n x - l|} + μ n {x | η ≤ |U n x - u|}) := by
    refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
    by_cases h1 : η ≤ |L n x - l|
    · exact Or.inr (Or.inl h1)
    by_cases h2 : η ≤ |U n x - u|
    · exact Or.inr (Or.inr h2)
    obtain ⟨h3, h4⟩ := hgap n x h1 h2
    exact Or.inl ⟨h3.2.le.trans hx.1, hx.2.trans h4.1.le⟩
  have hup (n : ℕ) (η : ℝ) : μ n {x | X n x ∈ Icc (L n x) (U n x)} ≤
      μ n {x | X n x ∈ Icc (l - η) (u + η)} +
        (μ n {x | η ≤ |L n x - l|} + μ n {x | η ≤ |U n x - u|}) := by
    refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
    by_cases h1 : η ≤ |L n x - l|
    · exact Or.inr (Or.inl h1)
    by_cases h2 : η ≤ |U n x - u|
    · exact Or.inr (Or.inr h2)
    obtain ⟨h3, h4⟩ := hgap n x h1 h2
    exact Or.inl ⟨h3.1.le.trans hx.1, hx.2.trans h4.2.le⟩
  have hdown : Tendsto (fun η : ℝ => γ (Icc (l + η) (u - η))) (𝓝[>] 0) (𝓝 (γ (Icc l u))) := by
    have h := ((continuous_measure_Icc γ).comp ((continuous_const.add continuous_id).prodMk
      (continuous_const.sub continuous_id))).tendsto (0 : ℝ)
      (f := fun η : ℝ => γ (Icc (l + η) (u - η)))
    rw [add_zero, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hout : Tendsto (fun η : ℝ => γ (Icc (l - η) (u + η))) (𝓝[>] 0) (𝓝 (γ (Icc l u))) := by
    have h := ((continuous_measure_Icc γ).comp ((continuous_const.sub continuous_id).prodMk
      (continuous_const.add continuous_id))).tendsto (0 : ℝ)
      (f := fun η : ℝ => γ (Icc (l - η) (u + η)))
    rw [add_zero, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨η, hηb, hη⟩ := ((hdown.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have h := ENNReal.Tendsto.sub (hX (l + η) (u - η)) (hA η hη) (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at h
    filter_upwards [h.eventually (lt_mem_nhds hηb)] with n hn
    exact hn.trans_le (tsub_le_iff_right.2 (hlow n η))
  · obtain ⟨η, hηb, hη⟩ := ((hout.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have h := (hX (l - η) (u + η)).add (hA η hη)
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hηb)] with n hn
    exact (hup n η).trans_lt hn



theorem tendsto_coverage_of_limits {ν : ∀ n, 𝒳 n → Measure ℝ}
    [∀ n x, IsProbabilityMeasure (ν n x)] {c θ : ∀ n, 𝒳 n → ℝ} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hW : ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => μ n {x |
      δ ≤ wassersteinTwo ((ν n x).map fun y => r n * (y - c n x)) (gaussianReal 0 1)}) atTop (𝓝 0))
    {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hγ : ∀ s t : ℝ, Tendsto (fun n => μ n {x | r n * (θ n x - c n x) ∈ Icc s t}) atTop
      (𝓝 (γ (Icc s t)))) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {x | θ n x ∈ equalTailed (ν n x) α}) atTop
      (𝓝 (γ (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hquant {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (η : ℝ) (hη : 0 < η) : Tendsto (fun n => μ n {x |
      η ≤ |lawQuantile ((ν n x).map fun y => r n * (y - c n x)) p - normalQuantile p|})
      atTop (𝓝 0) := by
    obtain ⟨δ, hδ, h3⟩ := exists_abs_lawQuantile_sub_lt hp hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    by_contra h4
    exact absurd hx (not_le.2 (h3 _ (not_le.1 h4)))
  have h3 := tendsto_measure_between hγ (hquant h1) (hquant h2)
  rw [show normalQuantile (α / 2) = -normalQuantile (1 - α / 2) by
    rw [normalQuantile_one_sub h1.1 h1.2, neg_neg]] at h3
  refine h3.congr' ?_
  filter_upwards [hr] with n hn
  congr 1
  ext x
  simp only [equalTailed, mem_ofPred_eq, mem_Icc]
  rw [lawQuantile_rescale _ hn _ h1, lawQuantile_rescale _ hn _ h2, mul_le_mul_iff_right₀ hn,
    mul_le_mul_iff_right₀ hn, sub_le_sub_iff_right, sub_le_sub_iff_right]

end Transfer

end CovarianceLoss.GaussianInterval
