import CovarianceLoss.NormalCompletion.Completion
import CovarianceLoss.NormalCompletion.SignExtension












namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology unitInterval

 
noncomputable def signMean (N : ℕ) (y : ℕ → Bool) : ℝ :=
  √(1 / N) * ∑ i ∈ range N, coinSign (y i)

theorem measurable_signMean (N : ℕ) : Measurable (signMean N) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    measurable_coinSign.comp (measurable_pi_apply i)).const_mul _

section Capped

variable {Ω : Type*}



noncomputable def cappedVariance (v : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : I :=
  Set.projIcc 0 1 zero_le_one (∑ k ∈ range K, v k ω)

theorem one_sub_cappedVariance {v : ℕ → Ω → ℝ} {K : ℕ} {ω : Ω}
    (h : 0 ≤ ∑ k ∈ range K, v k ω) :
    1 - (cappedVariance v K ω : ℝ) = max (1 - ∑ k ∈ range K, v k ω) 0 := by
  rw [cappedVariance, Set.coe_projIcc]
  rcases le_total (∑ k ∈ range K, v k ω) 1 with h1 | h1
  · rw [min_eq_right h1, max_eq_right h, max_eq_left (by linarith)]
  · rw [min_eq_left h1, max_eq_right zero_le_one, max_eq_right (by linarith), sub_self]

 
theorem add_one_sub_cappedVariance {v : ℕ → Ω → ℝ} {K : ℕ} {ω : Ω}
    (h : 0 ≤ ∑ k ∈ range K, v k ω) :
    ∑ k ∈ range K, v k ω + (1 - (cappedVariance v K ω : ℝ)) = max (∑ k ∈ range K, v k ω) 1 := by
  rw [one_sub_cappedVariance h]
  rcases le_total (∑ k ∈ range K, v k ω) 1 with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_right h1]
    ring
  · rw [max_eq_right (by linarith), max_eq_left h1, add_zero]

 
theorem extendSum_end_eq (S v : ℕ → Ω → ℝ) (K N : ℕ) (p : Ω × (ℕ → Bool)) :
    extendSum S (fun ω => 1 - (cappedVariance v K ω : ℝ)) K N (K + N) p =
      complete ((S K p.1, cappedVariance v K p.1), signMean N p.2) := by
  rw [extendSum_end, complete, signMean, div_eq_mul_one_div,
    Real.sqrt_mul (by linarith [(cappedVariance v K p.1).2.2]), mul_assoc]

end Capped

section Rows

variable {Ω : ℕ → Type*} {m₀ : ∀ j, MeasurableSpace (Ω j)} {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsProbabilityMeasure (μ j)] {ℱ : ∀ j, Filtration ℕ (m₀ j)} {S v : ∀ j, ℕ → Ω j → ℝ}
  {b : ℕ → ℝ} {K N : ℕ → ℕ} {M : ℝ}

 
theorem tendsto_completed_row
    (h : ∀ j, MartingaleRow (μ j) (ℱ j) (S j) (v j) (b j) (K j))
    (hb0 : ∀ j, 0 ≤ b j) (hb : Tendsto b atTop (𝓝 0))
    (hM : ∀ j, ∀ᵐ ω ∂μ j, ∑ k ∈ range (K j), v j k ω ≤ M)
    (hA : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => μ j {ω | 1 + ε ≤ ∑ k ∈ range (K j), v j k ω}) atTop (𝓝 0))
    (hN : ∀ j, N j ≠ 0) (hN' : Tendsto N atTop atTop) :
    Tendsto (fun j => (((μ j).prod coins).map fun p => complete
      ((S j (K j) p.1, cappedVariance (v j) (K j) p.1), signMean (N j) p.2)).toProbabilityMeasure)
        atTop (𝓝 stdNormal) := by
  have hAm (j : ℕ) : StronglyMeasurable[ℱ j (K j)] fun ω => ∑ k ∈ range (K j), v j k ω :=
    (h j).stronglyMeasurable_sum_variance (Nat.le_succ _) le_rfl
  have hA0 (j : ℕ) : ∀ᵐ ω ∂μ j, 0 ≤ ∑ k ∈ range (K j), v j k ω := by
    filter_upwards [(h j).predictable_mono] with ω hω
    simpa using hω 0 (Nat.zero_le _)
  have hB (j : ℕ) : StronglyMeasurable[ℱ j (K j)]
      fun ω => 1 - (cappedVariance (v j) (K j) ω : ℝ) := by
    have h1 : Continuous fun x : ℝ => 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by fun_prop
    exact h1.comp_stronglyMeasurable (hAm j)
  have hrow (j : ℕ) := martingaleRow_extend (h j) (hB j)
    (fun ω => by linarith [(cappedVariance (v j) (K j) ω).2.2])
    (fun ω => by linarith [(cappedVariance (v j) (K j) ω).2.1]) (N j)
  have hsum (j : ℕ) : ∀ᵐ p ∂((μ j).prod coins), ∑ k ∈ range (K j + N j),
      extendVariance (v j) (fun ω => 1 - (cappedVariance (v j) (K j) ω : ℝ)) (K j) (N j) k p =
        max (∑ k ∈ range (K j), v j k p.1) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hA0 j)] with p hp
    rw [sum_extendVariance _ _ _ (hN j), add_one_sub_cappedVariance hp]
  have hmain := tendsto_martingaleRow_gaussianReal (w := 1) (M := max M 1) hrow
    (fun j => (hb0 j).trans (le_max_left _ _)) ?_ (fun j => ?_) (fun ε hε => ?_)
  · refine hmain.congr fun j => ?_
    refine Subtype.ext ?_
    exact congrArg (fun F => ((μ j).prod coins).map F) (funext fun p => extendSum_end_eq _ _ _ _ p)
  · have h1 : Tendsto (fun j => 1 / √(N j : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN'))
    simpa using hb.max h1
  · filter_upwards [hsum j, Measure.quasiMeasurePreserving_fst.ae (hM j)] with p h1 h2
    rw [h1]
    exact max_le_max_right 1 h2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA ε hε)
      (fun _ => zero_le) fun j => ?_
    have hms : MeasurableSet {ω | 1 + ε ≤ ∑ k ∈ range (K j), v j k ω} :=
      measurableSet_le measurable_const ((hAm j).mono ((ℱ j).le _)).measurable
    rw [← (measurePreserving_fst (μ := μ j) (ν := coins)).measure_preimage hms.nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hsum j] with p h1 h2
    have h3 : ε ≤ |∑ k ∈ range (K j + N j),
      extendVariance (v j) (fun ω => 1 - (cappedVariance (v j) (K j) ω : ℝ)) (K j) (N j) k p -
        ((1 : ℝ≥0) : ℝ)| := h2
    have h5 := le_max_right (∑ k ∈ range (K j), v j k p.1) 1
    rw [h1, NNReal.coe_one, abs_of_nonneg (by linarith)] at h3
    change 1 + ε ≤ ∑ k ∈ range (K j), v j k p.1
    rcases le_total (∑ k ∈ range (K j), v j k p.1) 1 with h4 | h4
    · rw [max_eq_right h4] at h3
      linarith
    · rw [max_eq_left h4] at h3
      linarith

 
theorem tendsto_signMean (hN : ∀ j, N j ≠ 0) (hN' : Tendsto N atTop atTop) :
    Tendsto (fun j => (coins.map (signMean (N j))).toProbabilityMeasure) atTop (𝓝 stdNormal) := by
  have h0 : ∀ _ : ℕ, MartingaleRow (Measure.dirac ()) (⊥ : Filtration ℕ inferInstance)
      (fun _ _ => 0) (fun _ _ => 0) 0 0 := fun _ =>
    { start := ae_of_all _ fun _ => rfl
      adapted := fun _ _ => stronglyMeasurable_const
      adapted_variance := fun _ hk => absurd hk (Nat.not_lt_zero _)
      bound := fun _ hk => absurd hk (Nat.not_lt_zero _)
      centred := fun _ hk => absurd hk (Nat.not_lt_zero _)
      variance := fun _ hk => absurd hk (Nat.not_lt_zero _) }
  have h1 := tendsto_completed_row (M := 0) h0 (fun _ => le_rfl) tendsto_const_nhds
    (fun _ => ae_of_all _ fun _ => by simp) (fun ε hε => by
      have h2 : {ω : Unit | 1 + ε ≤ ∑ k ∈ range 0, (0 : ℝ)} = ∅ := by
        ext ω
        simp only [range_zero, sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        linarith
      simp only [h2, measure_empty]
      exact tendsto_const_nhds) hN hN'
  refine h1.congr fun j => Subtype.ext ?_
  have h3 : (fun p : Unit × (ℕ → Bool) => complete (((0 : ℝ),
      cappedVariance (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) 0 p.1), signMean (N j) p.2)) =
        signMean (N j) ∘ Prod.snd := funext fun p => by
    simp [complete, cappedVariance]
  change ((Measure.dirac ()).prod coins).map (fun p : Unit × (ℕ → Bool) => complete (((0 : ℝ),
      cappedVariance (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) 0 p.1), signMean (N j) p.2)) =
    coins.map (signMean (N j))
  rw [h3, ← Measure.map_map (measurable_signMean _) measurable_snd]
  simp




theorem mem_completable_of_tendsto_row
    (h : ∀ j, MartingaleRow (μ j) (ℱ j) (S j) (v j) (b j) (K j))
    (hb0 : ∀ j, 0 ≤ b j) (hb : Tendsto b atTop (𝓝 0))
    (hM : ∀ j, ∀ᵐ ω ∂μ j, ∑ k ∈ range (K j), v j k ω ≤ M)
    (hA : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => μ j {ω | 1 + ε ≤ ∑ k ∈ range (K j), v j k ω}) atTop (𝓝 0))
    {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun j => ((μ j).map (S j (K j))).toProbabilityMeasure) atTop (𝓝 ν)) :
    ν ∈ completable := by
  have hSm (j : ℕ) : Measurable (S j (K j)) :=
    (((h j).adapted (K j) le_rfl).mono ((ℱ j).le _)).measurable
  have hcm (j : ℕ) : Measurable (cappedVariance (v j) (K j)) := by
    have h1 : StronglyMeasurable[ℱ j (K j)] fun ω => ∑ k ∈ range (K j), v j k ω :=
      (h j).stronglyMeasurable_sum_variance (Nat.le_succ _) le_rfl
    exact continuous_projIcc.measurable.comp (h1.mono ((ℱ j).le _)).measurable
  have hpm (j : ℕ) : Measurable fun ω => (S j (K j) ω, cappedVariance (v j) (K j) ω) :=
    (hSm j).prodMk (hcm j)
  obtain ⟨ρs, hρs⟩ : ∃ ρs : ℕ → ProbabilityMeasure (ℝ × I), ∀ j, (ρs j : Measure (ℝ × I)) =
      (μ j).map fun ω => (S j (K j) ω, cappedVariance (v j) (K j) ω) :=
    ⟨fun j => ((μ j).map fun ω =>
      (S j (K j) ω, cappedVariance (v j) (K j) ω)).toProbabilityMeasure, fun _ => rfl⟩
  have hfst (j : ℕ) : (ρs j).map Prod.fst = ((μ j).map (S j (K j))).toProbabilityMeasure := by
    refine Subtype.ext ?_
    change (ρs j : Measure (ℝ × I)).map Prod.fst = (μ j).map (S j (K j))
    rw [hρs, Measure.map_map measurable_fst (hpm j)]
    rfl
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (ℝ × I)) : Measure (ℝ × I)) | m ∈ Set.range ρs} := by
    refine IsTightMeasureSet.prodMk ?_ IsTightMeasureSet.of_compactSpace
    have hc : IsCompact (closure (Set.range fun j =>
        ((μ j).map (S j (K j))).toProbabilityMeasure)) :=
      hν.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
    refine (isTightMeasureSet_of_isCompact_closure hc).subset ?_
    rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨((μ j).map (S j (K j))).toProbabilityMeasure, ⟨j, rfl⟩,
      (congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) (hfst j)).symm⟩
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := ρs) fun j => subset_closure ⟨j, rfl⟩
  have hs1 : ∀ j : ℕ, j + 1 ≠ 0 := fun j => j.succ_ne_zero
  have hs2 : Tendsto (fun j : ℕ => j + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h1 : Tendsto (fun j => ((ρs (φ j)).prod
      (coins.map (signMean (φ j + 1))).toProbabilityMeasure).map complete) atTop
        (𝓝 (completedLaw ρ)) :=
    ((ProbabilityMeasure.continuous_map continuous_complete).tendsto _).comp
      ((ProbabilityMeasure.continuous_prod.tendsto (ρ, stdNormal)).comp
        (hρ.prodMk_nhds ((tendsto_signMean hs1 hs2).comp hφ.tendsto_atTop)))
  have h2 : Tendsto (fun j => ((ρs (φ j)).prod
      (coins.map (signMean (φ j + 1))).toProbabilityMeasure).map complete) atTop
        (𝓝 stdNormal) := by
    refine ((tendsto_completed_row h hb0 hb hM hA hs1 hs2).comp hφ.tendsto_atTop).congr
      fun j => Subtype.ext ?_
    change ((μ (φ j)).prod coins).map (fun p => complete ((S (φ j) (K (φ j)) p.1,
        cappedVariance (v (φ j)) (K (φ j)) p.1), signMean (φ j + 1) p.2)) =
      ((ρs (φ j) : Measure (ℝ × I)).prod (coins.map (signMean (φ j + 1)))).map complete
    rw [hρs, Measure.map_prod_map _ _ (hpm _) (measurable_signMean _),
      Measure.map_map continuous_complete.measurable
        ((hpm _).prodMap (measurable_signMean _))]
    rfl
  refine ⟨ρ, tendsto_nhds_unique h1 h2, tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map continuous_fst).tendsto ρ).comp hρ) ?_⟩
  exact (hν.comp hφ.tendsto_atTop).congr fun j => (hfst _).symm

end Rows

end CovarianceLoss.NormalCompletion
