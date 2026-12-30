import CovarianceLoss.GaussianInterval.PosteriorLaw
import CovarianceLoss.Intervention.KolmogorovBound













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped Topology

section Interval

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {G : ℝ → ℝ} {δ α c : ℝ}

 
theorem KolmogorovBound.mem_equalTailed (h : KolmogorovBound ν G δ) (hG : Monotone G)
    (hα : α ∈ Ioo (0 : ℝ) 1) (h1 : α / 2 + δ ≤ G c) (h2 : G c < 1 - α / 2 - δ) :
    c ∈ equalTailed ν α := by
  obtain ⟨hα0, hα1⟩ := hα
  constructor
  · rw [lawQuantile_le_iff ν (by linarith) (by linarith)]
    linarith [(abs_le.1 (h c)).1]
  · by_contra hc
    have h3 := (lawQuantile_le_iff ν (p := 1 - α / 2) (by linarith) (by linarith)).1 le_rfl
    have h4 := (abs_le.1 (h (lawQuantile ν (1 - α / 2)))).2
    linarith [hG (not_le.1 hc).le]



theorem KolmogorovBound.bracket_of_mem_equalTailed (h : KolmogorovBound ν G δ) (hG : Continuous G)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hc : c ∈ equalTailed ν α) :
    α / 2 - δ ≤ G c ∧ G c ≤ 1 - α / 2 + δ := by
  obtain ⟨hα0, hα1⟩ := hα
  constructor
  · have h1 := (lawQuantile_le_iff ν (by linarith) (by linarith)).1 hc.1
    linarith [(abs_le.1 (h c)).2]
  · have h0 : Tendsto G (𝓝[<] c) (𝓝 (G c)) := (hG.tendsto c).mono_left inf_le_left
    refine le_of_tendsto h0 ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h1 : ¬ lawQuantile ν (1 - α / 2) ≤ b := not_le.2 (lt_of_lt_of_le hb hc.2)
    rw [lawQuantile_le_iff ν (by linarith) (by linarith), not_le] at h1
    linarith [(abs_le.1 (h b)).1]

end Interval

section Uniform

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ}
  {σ δ : ℝ}

theorem setOf_stdCDF_div_le (hσ : 0 < σ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    {ω | stdCDF (V ω / σ) ≤ u} = V ⁻¹' Iic (normalQuantile u * σ) := by
  ext ω
  rw [mem_ofPred_eq, mem_preimage, mem_Iic, ← div_le_iff₀ hσ]
  conv_lhs => rw [← stdCDF_normalQuantile hu0 hu1]
  exact strictMono_stdCDF.le_iff_le

theorem setOf_stdCDF_div_lt (hσ : 0 < σ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    {ω | stdCDF (V ω / σ) < u} = V ⁻¹' Iio (normalQuantile u * σ) := by
  ext ω
  rw [mem_ofPred_eq, mem_preimage, mem_Iio, ← div_lt_iff₀ hσ]
  conv_lhs => rw [← stdCDF_normalQuantile hu0 hu1]
  exact strictMono_stdCDF.lt_iff_lt

 
theorem KolmogorovBound.real_stdCDF_div_le (hV : Measurable V) (hσ : 0 < σ)
    (h : KolmogorovBound (μ.map V) (fun x => stdCDF (x / σ)) δ) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | stdCDF (V ω / σ) ≤ u} ≤ u + δ := by
  rcases le_or_gt 1 u with h1 | h1
  · exact measureReal_le_one.trans (by linarith [h.nonneg])
  · have h2 := (abs_le.1 (h (normalQuantile u * σ))).2
    beta_reduce at h2
    rw [map_measureReal_apply hV measurableSet_Iic, mul_div_cancel_right₀ _ hσ.ne',
      stdCDF_normalQuantile hu h1] at h2
    rw [setOf_stdCDF_div_le hσ hu h1]
    linarith

 
theorem KolmogorovBound.le_real_stdCDF_div_lt (hV : Measurable V) (hσ : 0 < σ)
    (h : KolmogorovBound (μ.map V) (fun x => stdCDF (x / σ)) δ) {u : ℝ} (hu : u < 1) :
    u - δ ≤ μ.real {ω | stdCDF (V ω / σ) < u} := by
  rcases le_or_gt u 0 with h1 | h1
  · exact le_trans (by linarith [h.nonneg]) measureReal_nonneg
  · have h2 := (abs_le.1 (h.abs_real_Iio_sub_le
      (continuous_stdCDF.comp (continuous_id.div_const σ)) (normalQuantile u * σ))).1
    rw [map_measureReal_apply hV measurableSet_Iio] at h2
    rw [mul_div_cancel_right₀ _ hσ.ne', stdCDF_normalQuantile h1 hu] at h2
    rw [setOf_stdCDF_div_lt hσ h1 hu]
    linarith




theorem abs_real_sub_le_of_bracket (hV : Measurable V) (hσ : 0 < σ)
    (h : KolmogorovBound (μ.map V) (fun x => stdCDF (x / σ)) δ) {δ' α : ℝ} (hδ' : 0 ≤ δ')
    (hα : α ∈ Ioo (0 : ℝ) 1) {A D : Set Ω}
    (hin : ∀ ω ∉ D, α / 2 + δ' ≤ stdCDF (V ω / σ) → stdCDF (V ω / σ) < 1 - α / 2 - δ' → ω ∈ A)
    (hout : ∀ ω ∉ D, ω ∈ A →
      α / 2 - δ' ≤ stdCDF (V ω / σ) ∧ stdCDF (V ω / σ) ≤ 1 - α / 2 + δ') :
    |μ.real A - (1 - α)| ≤ 2 * δ + 2 * δ' + μ.real D := by
  obtain ⟨hα0, hα1⟩ := hα
  have hUm : Measurable fun ω => stdCDF (V ω / σ) :=
    continuous_stdCDF.measurable.comp (hV.div_const σ)
  rw [abs_le]
  constructor
  · have h1 := h.le_real_stdCDF_div_lt hV hσ (u := 1 - α / 2 - δ') (by linarith)
    have h2 := h.real_stdCDF_div_le hV hσ (u := α / 2 + δ') (by linarith)
    have h3 : {ω | stdCDF (V ω / σ) < 1 - α / 2 - δ'} ⊆
        A ∪ {ω | stdCDF (V ω / σ) ≤ α / 2 + δ'} ∪ D := by
      intro ω hω
      by_cases hD : ω ∈ D
      · exact Or.inr hD
      · refine Or.inl ?_
        rcases le_total (stdCDF (V ω / σ)) (α / 2 + δ') with h4 | h4
        · exact Or.inr h4
        · exact Or.inl (hin ω hD h4 hω)
    have h4 := measureReal_mono (μ := μ) h3
    have h5 := measureReal_union_le (μ := μ) (A ∪ {ω | stdCDF (V ω / σ) ≤ α / 2 + δ'}) D
    have h6 := measureReal_union_le (μ := μ) A {ω | stdCDF (V ω / σ) ≤ α / 2 + δ'}
    linarith
  · have h1 := h.le_real_stdCDF_div_lt hV hσ (u := α / 2 - δ') (by linarith)
    have h2 := h.real_stdCDF_div_le hV hσ (u := 1 - α / 2 + δ') (by linarith)
    have hdisj : Disjoint (A \ D) {ω | stdCDF (V ω / σ) < α / 2 - δ'} := by
      refine Set.disjoint_left.2 fun ω hω h3 => ?_
      exact absurd (hout ω hω.2 hω.1).1 (not_le.2 h3)
    have h3 : (A \ D) ∪ {ω | stdCDF (V ω / σ) < α / 2 - δ'} ⊆
        {ω | stdCDF (V ω / σ) ≤ 1 - α / 2 + δ'} := by
      rintro ω (hω | hω)
      · exact (hout ω hω.2 hω.1).2
      · have h4 : stdCDF (V ω / σ) < α / 2 - δ' := hω
        exact (by linarith : stdCDF (V ω / σ) ≤ 1 - α / 2 + δ')
    have h4 := measureReal_mono (μ := μ) h3
    rw [measureReal_union hdisj (measurableSet_lt hUm measurable_const)] at h4
    have h5 : μ.real A ≤ μ.real (A \ D) + μ.real D :=
      (measureReal_mono (by rw [sdiff_union_self]; exact subset_union_left)).trans
        (measureReal_union_le _ _)
    linarith

end Uniform

end CovarianceLoss.Intervention
