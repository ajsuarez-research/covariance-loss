import CovarianceLoss.TransportRegion.SquareIntegrableNecessity





























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Kernel

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {q : Measure E} [IsProbabilityMeasure q] {κ : Kernel E E} [IsMarkovKernel κ]





theorem ae_ae_sub_integral_mem_orthogonal (hκ : κ ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (h : ∀ g ∈ K, ⟪kernelDeficit q κ Φ g, g⟫ = 0) :
    ∀ᵐ e ∂q, ∀ᵐ y ∂κ e, Φ y - ∫ z, Φ z ∂κ e ∈ Kᗮ := by
  have hrow : ∀ᵐ e ∂q, MemLp Φ 2 (κ e) := TraceClass.ae_memLp hΦ (by rwa [hκ])
  have hone (g : H) (hg : g ∈ K) : ∀ᵐ e ∂q, ∀ᵐ y ∂κ e, ⟪g, Φ y - ∫ z, Φ z ∂κ e⟫ = 0 := by
    have hig : MemLp (fun y ↦ ⟪g, Φ y⟫) 2 q := hi.const_inner (𝕜 := ℝ) g
    have hint : Integrable (fun e ↦ featureVariance (κ e) (fun y ↦ ⟪g, Φ y⟫)) q :=
      (invariant_variance hκ hig).2.1
    have hz : ∫ e, featureVariance (κ e) (fun y ↦ ⟪g, Φ y⟫) ∂q = 0 := by
      have hd := kernelDeficit_diagonal hκ hi g
      rw [h g hg] at hd
      exact hd.symm
    have hnn : 0 ≤ᵐ[q] fun e ↦ featureVariance (κ e) (fun y ↦ ⟪g, Φ y⟫) := by
      filter_upwards [hrow] with e he
      rw [featureVariance_eq (he.const_inner (𝕜 := ℝ) g)]
      exact integral_nonneg fun y ↦ sq_nonneg _
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hz, hrow] with e he hmem
    have hge : MemLp (fun y ↦ ⟪g, Φ y⟫) 2 (κ e) := hmem.const_inner (𝕜 := ℝ) g
    have he' : ∫ y, ‖⟪g, Φ y⟫ - ∫ z, ⟪g, Φ z⟫ ∂κ e‖ ^ 2 ∂κ e = 0 := by
      rw [← featureVariance_eq hge]
      exact he
    have hsq : Integrable (fun y ↦ ‖⟪g, Φ y⟫ - ∫ z, ⟪g, Φ z⟫ ∂κ e‖ ^ 2) (κ e) :=
      (hge.sub (memLp_const _)).norm.integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hsq).1 he'] with y hy
    have h2 : ‖⟪g, Φ y⟫ - ∫ z, ⟪g, Φ z⟫ ∂κ e‖ ^ 2 = 0 := hy
    rw [inner_sub_right, ← integral_inner (hmem.integrable (by norm_num)) g]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have hm : Measurable fun p : E × E ↦ Φ p.2 - ∫ z, Φ z ∂κ p.1 :=
    (hΦ.measurable.comp measurable_snd).sub
      ((hΦ.integral_kernel (κ := κ)).measurable.comp measurable_fst)
  have hprod : ∀ᵐ p ∂q ⊗ₘ κ, Φ p.2 - ∫ z, Φ z ∂κ p.1 ∈ Kᗮ := by
    refine ae_mem_orthogonal K fun g hg ↦ ?_
    exact Measure.ae_compProd_of_ae_ae
      (p := fun p : E × E ↦ ⟪g, Φ p.2 - ∫ z, Φ z ∂κ p.1⟫ = 0)
      (measurableSet_eq_fun (measurable_const.inner hm) measurable_const) (hone g hg)
  exact Measure.ae_ae_of_ae_compProd hprod

end Kernel

section Rule

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem futureSmoothing_start (n : ℕ) (x : Fin n → E) (e : E) :
    R.futureSmoothing n 0 (start x, e) = R.smoothing n (x, e) := by
  change R.smoothing n (Fin.append x Fin.elim0, e) = _
  rw [Fin.append_elim0]
  rfl




theorem inner_residual_of_projection (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) (g h : H) :
    ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) g, h⟫ =
      (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x) Φ (Kᗮ.starProjection g),
        Kᗮ.starProjection h⟫ := by
  have hV := memLp_centeredInitial R ha n x hi
  have hW : MemLp (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) 2
      (R.jointLaw ha n x) := hV.sub (memLp_centeredTerminal R ha n x hi)
  have h1 : (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x) Φ (Kᗮ.starProjection g),
      Kᗮ.starProjection h⟫ =
      ⟪covarianceOperator ((R.jointLaw ha n x).map (centeredInitial R Φ n x))
        (Kᗮ.starProjection g), Kᗮ.starProjection h⟫ := by
    rw [initial_covariance R ha n x hΦ hi]
    exact (real_inner_smul_left (featureCovariance (R.opinion n x) Φ (Kᗮ.starProjection g))
      (Kᗮ.starProjection h) (a + n + 1)⁻¹).symm
  rw [h1, ← residual_covariance R ha n x hΦ hi, covarianceOperator_map_inner hW,
    covarianceOperator_map_inner hV]
  refine integral_congr_ae ?_
  filter_upwards [hU] with ω hω
  have hT (w : H) : ⟪w, centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω⟫ =
      ⟪Kᗮ.starProjection w, centeredInitial R Φ n x ω⟫ := by
    rw [hω, ← Submodule.starProjection_orthogonal_val,
      Submodule.inner_starProjection_left_eq_right]
  rw [hT g, hT h]





theorem inner_kernelDeficit_eq_zero_of_projection (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω))
    {g : H} (hg : g ∈ K) :
    ⟪kernelDeficit (R.opinion n x) ((R.smoothing n).sectR x) Φ g, g⟫ = 0 := by
  have hΘ := TraceClass.memLp_terminalFeature R ha n x hΦ hi
  have hnn (k : ℕ) : 0 ≤ TraceClass.coeff g g (((a + n + k + 1) * (a + n + k + 2))⁻¹ •
      ∫ y, TraceClass.pathDeficit R n x Φ k y ∂continuation (R.future n) x) := by
    rw [map_smul, ← (TraceClass.coeff g g).integral_comp_comm
      (integrable_pathDeficit R ha n x hΦ hi k), smul_eq_mul]
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_deficit_isPositive R ha n x hΦ hi k] with y hy
    change 0 ≤ TraceClass.coeff g g (TraceClass.pathDeficit R n x Φ k y)
    rw [coeff_apply]
    exact hy.2 g
  have hlim : TraceClass.coeff g g ((a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
      covariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
    rw [coeff_apply, map_sub, map_smul, coe_covariance hi, coe_covariance hΘ,
      inner_residual_of_projection R ha n x hΦ hi K hU,
      Submodule.starProjection_orthogonal_apply_eq_zero hg, map_zero, inner_zero_left, mul_zero]
  have hsum := (TraceClass.coeff g g).hasSum (hasSum_expected_deficit R ha n x hΦ hi)
  rw [hlim] at hsum
  have h0 : TraceClass.coeff g g (((a + n + (0 : ℕ) + 1) * (a + n + (0 : ℕ) + 2))⁻¹ •
      ∫ y, TraceClass.pathDeficit R n x Φ 0 y ∂continuation (R.future n) x) = 0 :=
    le_antisymm (le_hasSum hsum 0 fun j _ ↦ hnn j) (hnn 0)
  have hκ : (R.futureSmoothing n 0).sectR (start x) = (R.smoothing n).sectR x :=
    Kernel.ext fun e ↦ futureSmoothing_start R n x e
  have hp (y : ℕ → E) : TraceClass.pathDeficit R n x Φ 0 y =
      TraceClass.deficit (R.opinion n x) ((R.smoothing n).sectR x) Φ := by
    have hs : withStart x 0 y = start x := Prod.ext rfl (Subsingleton.elim _ _)
    rw [TraceClass.pathDeficit, hs, R.future_zero, hκ]
  have hc : ((a + n + (0 : ℕ) + 1) * (a + n + (0 : ℕ) + 2))⁻¹ ≠ (0 : ℝ) := by positivity
  simp only [hp, integral_const, probReal_univ, one_smul] at h0
  rw [map_smul, smul_eq_zero] at h0
  have h1 := h0.resolve_left hc
  rw [coeff_apply, coe_deficit (R.invariant n x) hi] at h1
  exact h1




theorem ae_ae_sub_rowMean_mem_orthogonal (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) :
    ∀ᵐ e ∂R.opinion n x, ∀ᵐ y ∂R.smoothing n (x, e),
      Φ y - ∫ z, Φ z ∂R.smoothing n (x, e) ∈ Kᗮ :=
  ae_ae_sub_integral_mem_orthogonal (R.invariant n x) hΦ hi K fun _ hg ↦
    inner_kernelDeficit_eq_zero_of_projection R ha n x hΦ hi K hU hg






theorem ae_rowMean_sub_mem (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) :
    ∀ᵐ e ∂R.opinion n x,
      (∫ z, Φ z ∂R.smoothing n (x, e)) - ∫ z, Φ z ∂R.opinion n x ∈ K := by
  have hint : Integrable Φ (R.opinion n x) := hi.integrable (by norm_num)
  obtain ⟨ℱ, hℱ⟩ : ∃ ℱ, ℱ = observed (Fin n → E) E (ProbabilityMeasure E) := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : CoupledPath (Fin n → E) E → H,
      V₀ = fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω := ⟨_, rfl⟩
  have hx1 : (fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + 1) ω) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[V₀ | ℱ 1] := by
    rw [hV₀, hℱ]
    exact (R.jointLaw_integrable ha n x hΦ hint).2.1 1
  have hle : (⨆ k, ℱ k) ≤ (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le fun k ↦ ℱ.le k
  have hWU : ∀ᵐ ω ∂R.jointLaw ha n x,
      Kᗮ.starProjection ((R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] ω) =
        Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x) := by
    filter_upwards [hU] with ω hω
    have h1 : centeredTerminal R ha Φ n x ω =
        (R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] ω - ∫ y, Φ y ∂R.opinion n x := by
      rw [hV₀, hℱ]
      rfl
    have h2 : Kᗮ.starProjection (centeredTerminal R ha Φ n x ω) = 0 := by
      rw [hω]
      exact Submodule.starProjection_orthogonal_apply_eq_zero (K.starProjection_apply_mem _)
    rw [h1, map_sub, sub_eq_zero] at h2
    exact h2
  have hc1 : (R.jointLaw ha n x)[(R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] | ℱ 1]
      =ᵐ[R.jointLaw ha n x] (R.jointLaw ha n x)[V₀ | ℱ 1] :=
    condExp_condExp_of_le (le_iSup (fun k ↦ ℱ k) 1) hle
  have hc2 := ContinuousLinearMap.comp_condExp_comm (μ := R.jointLaw ha n x) (m := ℱ 1)
    (f := (R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k]) integrable_condExp Kᗮ.starProjection
  have hc3 : (R.jointLaw ha n x)[Kᗮ.starProjection ∘ (R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] | ℱ 1]
      =ᵐ[R.jointLaw ha n x] fun _ ↦ Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x) := by
    have h : Kᗮ.starProjection ∘ (R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] =ᵐ[R.jointLaw ha n x]
        fun _ ↦ Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x) := hWU
    exact (condExp_congr_ae h).trans (Filter.EventuallyEq.of_eq (condExp_const (ℱ.le 1) _))
  have hX1 : ∀ᵐ ω ∂R.jointLaw ha n x,
      Kᗮ.starProjection (∫ y, Φ y ∂R.future n 1 (append (history 0 ω, draw 0 ω))) =
        Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x) := by
    filter_upwards [hx1, hc1, hc2, hc3] with ω h1 h2 h3 h4
    have hs : history 1 ω = append (history 0 ω, draw 0 ω) := history_succ 0 ω
    rw [← hs, ← forecasts_apply n (R.future n) 1 ω]
    calc Kᗮ.starProjection (∫ y, Φ y ∂forecasts n (R.future n) (n + 1) ω)
        = Kᗮ.starProjection ((R.jointLaw ha n x)[V₀ | ℱ 1] ω) := congrArg _ h1
      _ = Kᗮ.starProjection
          ((R.jointLaw ha n x)[(R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] | ℱ 1] ω) := by rw [h2]
      _ = (R.jointLaw ha n x)[Kᗮ.starProjection ∘
          (R.jointLaw ha n x)[V₀ | ⨆ k, ℱ k] | ℱ 1] ω := h3
      _ = Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x) := h4
  have hobs : HasCondDistrib (draw 0) (history 0) (R.future n 0) (R.jointLaw ha n x) :=
    path_observation (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x 0
  have hst : ∀ᵐ ω ∂R.jointLaw ha n x, history 0 ω = start x :=
    fixed_start (R.coupledStep ha n) (R.latentKernel ha n 0) x
  have hmap : (R.jointLaw ha n x).map (history 0) = Measure.dirac (start x) := by
    rw [Measure.map_congr hst, Measure.map_const, measure_univ, one_smul]
  have hmeas : MeasurableSet {p : History (Fin n → E) E 0 × E |
      Kᗮ.starProjection (∫ y, Φ y ∂R.future n 1 (append p)) =
        Kᗮ.starProjection (∫ y, Φ y ∂R.opinion n x)} :=
    measurableSet_eq_fun (Kᗮ.starProjection.measurable.comp
      ((hΦ.integral_kernel (κ := R.future n 1)).measurable.comp measurable_append))
      measurable_const
  have h3 := ae_ae_of_hasCondDistrib hobs hmeas hX1
  rw [hmap, ae_dirac_eq] at h3
  have h4 := Filter.eventually_pure.1 h3
  rw [R.future_zero] at h4
  have hrow : ∀ᵐ e ∂R.opinion n x, MemLp Φ 2 (R.smoothing n (x, e)) :=
    TraceClass.ae_memLp (κ := (R.smoothing n).sectR x) hΦ (by rwa [R.invariant n x])
  filter_upwards [h4, hrow] with e he hmem
  have hg0 : (0 : ℝ) < (a + n + (0 : ℕ) + 1)⁻¹ := by positivity
  have hg1 : (a + n + (0 : ℕ) + 1)⁻¹ ≤ (1 : ℝ) :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  have hup : R.future n 1 (append (start x, e)) =
      ENNReal.ofReal (1 - (a + n + (0 : ℕ) + 1)⁻¹) • R.future n 0 (start x) +
        ENNReal.ofReal (a + n + (0 : ℕ) + 1)⁻¹ • R.futureSmoothing n 0 (start x, e) :=
    (R.harmonicSteps n).update 0 (start x) e
  rw [R.future_zero, futureSmoothing_start] at hup
  have hir : Integrable Φ (R.smoothing n (x, e)) := hmem.integrable (by norm_num)
  have hiq : Integrable Φ (R.future n 1 (append (start x, e))) := by
    rw [hup]
    exact (hint.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hir.smul_measure ENNReal.ofReal_ne_top)
  have hstep := harmonic_feature_step hg0 hg1 hup hint hiq
  have h5 : Kᗮ.starProjection ((∫ y, Φ y ∂R.future n 1 (append (start x, e))) -
      ∫ y, Φ y ∂R.opinion n x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he
  rw [hstep, map_smul, smul_eq_zero] at h5
  have h6 := (Submodule.starProjection_apply_eq_zero_iff (K := Kᗮ)).1 (h5.resolve_left hg0.ne')
  rwa [Submodule.orthogonal_orthogonal] at h6

end Rule

end CovarianceLoss.TransportRegion
