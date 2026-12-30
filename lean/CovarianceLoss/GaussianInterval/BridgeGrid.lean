import CovarianceLoss.GaussianInterval.SkorokhodPath
import CovarianceLoss.Intervention.BridgeIntegral
import CovarianceLoss.Intervention.UniformPath
import CovarianceLoss.TraceClass.DirichletGaussian














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter unitInterval
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
  CovarianceLoss.TraceClass

open scoped ENNReal Topology RealInnerProductSpace

section Indicators

variable {d : ℕ} (τ : Fin d → I)

 
noncomputable def initialIndicators (x : I) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => (Set.Icc 0 (τ j)).indicator (fun _ => 1) x

theorem measurable_initialIndicators : Measurable (initialIndicators τ) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ =>
    measurable_const.indicator measurableSet_Icc)

theorem norm_initialIndicators_le (x : I) : ‖initialIndicators τ x‖ ≤ √d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖initialIndicators τ x j‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        change ‖(Set.Icc 0 (τ j)).indicator (fun _ => (1 : ℝ)) x‖ ^ 2 ≤ 1
        by_cases h : x ∈ Set.Icc 0 (τ j)
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
    _ = d := by simp

theorem integrable_initialIndicators (D : Measure I) [IsProbabilityMeasure D] :
    Integrable (initialIndicators τ) D :=
  Integrable.of_bound (measurable_initialIndicators τ).aestronglyMeasurable (√d)
    (ae_of_all _ (norm_initialIndicators_le τ))

theorem integral_initialIndicators (D : Measure I) [IsProbabilityMeasure D] (j : Fin d) :
    (∫ x, initialIndicators τ x ∂D) j = D.real (Set.Icc 0 (τ j)) := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (integrable_initialIndicators τ D)
  have h2 : ∫ x, (Set.Icc 0 (τ j)).indicator (fun _ => (1 : ℝ)) x ∂D =
      D.real (Set.Icc 0 (τ j)) := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
  rw [← h2]
  exact h1.symm

theorem volume_real_Icc_zero (t : I) : (volume : Measure I).real (Set.Icc 0 t) = t := by
  rw [measureReal_def, unitInterval.volume_Icc, Set.Icc.coe_zero, sub_zero,
    ENNReal.toReal_ofReal t.2.1]

 
theorem scaledMean_initialIndicators (s : ℝ) (D : ProbabilityMeasure I) :
    √s • (∫ x, initialIndicators τ x ∂(D : Measure I) -
      ∫ x, initialIndicators τ x ∂(volume : Measure I)) =
        WithLp.toLp 2 fun j => scaledPath s D (τ j) := by
  ext j
  change √s * ((∫ x, initialIndicators τ x ∂(D : Measure I)) j -
    (∫ x, initialIndicators τ x ∂(volume : Measure I)) j) = √s * _
  rw [integral_initialIndicators, integral_initialIndicators, volume_real_Icc_zero]

theorem dirichletLaw_initialIndicators {s : ℝ} (hs : 0 < s) :
    dirichletLaw s hs (volume : Measure I) (initialIndicators τ) =
      (stickLaw s hs (volume : Measure I)).map fun D : ProbabilityMeasure I =>
        WithLp.toLp 2 fun j => scaledPath s D (τ j) := by
  rw [dirichletLaw]
  exact congrArg (fun f => Measure.map f _) (funext (scaledMean_initialIndicators τ s))

theorem inner_initialIndicators (u : EuclideanSpace ℝ (Fin d)) (x : I) :
    ⟪initialIndicators τ x, u⟫ = ∑ j, u j * (Set.Icc 0 (τ j)).indicator (fun _ => 1) x := by
  rw [PiLp.inner_apply]
  rfl

theorem memLp_indicator_Icc (t : I) :
    MemLp ((Set.Icc 0 t).indicator fun _ => (1 : ℝ)) 2 (volume : Measure I) :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

 
theorem covariance_indicator_Icc (s t : I) :
    cov[(Set.Icc 0 s).indicator fun _ => (1 : ℝ), (Set.Icc 0 t).indicator fun _ => (1 : ℝ);
      (volume : Measure I)] = min (s : ℝ) t - s * t := by
  have h1 (t : I) :
      ∫ x, (Set.Icc 0 t).indicator (fun _ => (1 : ℝ)) x ∂(volume : Measure I) = t := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, volume_real_Icc_zero]
  have h2 : (Set.Icc 0 s).indicator (fun _ => (1 : ℝ)) *
      (Set.Icc 0 t).indicator (fun _ => (1 : ℝ)) =
        (Set.Icc 0 (min s t)).indicator fun _ => 1 := by
    have h3 : Set.Icc 0 (min s t) = Set.Icc 0 s ∩ Set.Icc 0 t := by
      rw [Set.Icc_inter_Icc, max_self]
    rw [h3]
    exact Set.inter_indicator_one.symm
  rw [covariance_eq_sub (memLp_indicator_Icc s) (memLp_indicator_Icc t), h2, h1, h1, h1]
  exact congrArg (· - (s : ℝ) * t) (Monotone.map_min (f := fun x : I => (x : ℝ)) fun _ _ h => h)

 
theorem inner_covariance_initialIndicators (u : EuclideanSpace ℝ (Fin d)) :
    ⟪(covariance (volume : Measure I) (initialIndicators τ) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) u, u⟫ =
        ∑ i, ∑ j, u i * u j * (min (τ i : ℝ) (τ j) - τ i * τ j) := by
  have hi : MemLp (initialIndicators τ) 2 (volume : Measure I) :=
    MemLp.of_bound (measurable_initialIndicators τ).aestronglyMeasurable (√d)
      (ae_of_all _ (norm_initialIndicators_le τ))
  have h1 : MemLp (fun x => ⟪initialIndicators τ x, u⟫) 2 (volume : Measure I) := hi.inner_const u
  have h2 : ∫ x, ⟪initialIndicators τ x, u⟫ ∂(volume : Measure I) =
      ⟪∫ x, initialIndicators τ x ∂(volume : Measure I), u⟫ := by
    simpa only [real_inner_comm u] using integral_inner (𝕜 := ℝ) (hi.integrable one_le_two) u
  rw [coe_covariance hi, inner_featureCovariance hi, ← h2, ← sq]
  have h3 := variance_eq_sub h1
  simp only [Pi.pow_apply, sq] at h3 ⊢
  rw [← h3]
  simp only [inner_initialIndicators]
  rw [variance_fun_sum' fun j _ => (memLp_indicator_Icc (τ j)).const_mul (u j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  exact congrArg _ (congrArg _ (covariance_indicator_Icc (τ i) (τ j)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}

 
noncomputable def bridgeVector (β : I → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => β (τ j) ω

theorem measurable_bridgeVector (hβ : IsBridge β P) : Measurable (bridgeVector τ β) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => hβ.measurable (τ j))



theorem isCenteredGaussian_bridgeVector (hβ : IsBridge β P) :
    IsCenteredGaussian (P.map (bridgeVector τ β))
      (covariance (volume : Measure I) (initialIndicators τ)) := by
  have := hβ.isProbabilityMeasure
  intro u
  have h1 := (hβ.isGaussianProcess.comp_right τ).smul fun j => u j
  have h2 : HasGaussianLaw (fun ω => ∑ j, u j * β (τ j) ω) P := h1.hasGaussianLaw_fun_sum
  have h3 : (fun x => ⟪u, x⟫) ∘ bridgeVector τ β = fun ω => ∑ j, u j * β (τ j) ω := by
    funext ω
    change ⟪u, bridgeVector τ β ω⟫ = _
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h4 : ∫ ω, ∑ j, u j * β (τ j) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ => ((hβ.memLp_two _).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hβ.integral_eq_zero, mul_zero]
  have h5 : Var[fun ω => ∑ j, u j * β (τ j) ω; P] =
      ∑ i, ∑ j, u i * u j * (min (τ i : ℝ) (τ j) - τ i * τ j) := by
    rw [variance_fun_sum' fun j _ => (hβ.memLp_two (τ j)).const_mul (u j)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
    exact congrArg _ (congrArg _ (hβ.covariance_eq (τ i) (τ j)))
  rw [Measure.map_map (by fun_prop) (measurable_bridgeVector τ hβ), h3, h2.map_eq_gaussianReal, h4,
    h5, inner_covariance_initialIndicators]



theorem tendsto_wassersteinTwo_bridgeVector (hβ : IsBridge β P) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs1 : Tendsto s atTop atTop) :
    Tendsto (fun n => wassersteinTwo ((stickLaw (s n) (hs n) (volume : Measure I)).map
      fun D : ProbabilityMeasure I => WithLp.toLp 2 fun j => scaledPath (s n) D (τ j))
        (P.map (bridgeVector τ β))) atTop (𝓝 0) := by
  have := hβ.isProbabilityMeasure
  have h1 : IsProbabilityMeasure (P.map (bridgeVector τ β)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgeVector τ hβ).aemeasurable).2
      inferInstance
  have h2 := tendsto_wassersteinTwo_dirichletLaw hs hs1 (q := fun _ => (volume : Measure I))
    (C := covariance (volume : Measure I) (initialIndicators τ))
    (measurable_initialIndicators τ).stronglyMeasurable (norm_initialIndicators_le τ)
    (by simp only [sub_self, norm_zero, tendsto_const_nhds_iff])
    (G := ⟨P.map (bridgeVector τ β), h1⟩) (isCenteredGaussian_bridgeVector τ hβ)
  refine h2.congr fun n => ?_
  rw [dirichletLaw_initialIndicators]
  rfl

end Indicators

section Oscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}

theorem dist_gridPoint_blockIndex_le (K : ℕ) (t : I) :
    dist t (gridPoint (K + 1) (blockIndex (K + 1) t)) ≤ 1 / (K + 1) := by
  have h := gridPoint_blockIndex_mem K.succ_pos t
  rw [Nat.cast_succ] at h
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h.1)]
  linarith [h.2]



theorem tendsto_measure_bridge_oscillation (hβ : IsBridge β P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun K : ℕ => P {ω | ∃ t, δ <
      |β t ω - β (gridPoint (K + 1) (blockIndex (K + 1) t)) ω|}) atTop (𝓝 0) := by
  have := hβ.isProbabilityMeasure
  let u : ℕ → I := TopologicalSpace.denseSeq I
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq I
  let B : ℕ → Set Ω := fun K => ⋃ (i : ℕ) (j : ℕ) (_ : dist (u i) (u j) < 2 / (K + 1)),
    {ω | δ < |β (u i) ω - β (u j) ω|}
  have hB (K : ℕ) : MeasurableSet (B K) :=
    .iUnion fun i => .iUnion fun j => .iUnion fun _ =>
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hβ.measurable (u i)).sub (hβ.measurable (u j))))
  have hpos (K : ℕ) : (0 : ℝ) < K + 1 := by positivity
  have hBa : Antitone B := by
    intro K L hKL ω hω
    simp only [B, Set.mem_iUnion] at hω ⊢
    obtain ⟨i, j, hij, h⟩ := hω
    refine ⟨i, j, hij.trans_le ?_, h⟩
    exact div_le_div_of_nonneg_left zero_le_two (hpos K) (by exact_mod_cast Nat.succ_le_succ hKL)
  have hBi : ⋂ K, B K = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (hβ.continuous ω)) δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
    have h2 := Set.mem_iInter.1 hω K
    simp only [B, Set.mem_iUnion] at h2
    obtain ⟨i, j, hij, h⟩ := h2
    have h3 : 2 / ((K : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (hpos K)]
      rw [div_lt_iff₀ hη] at hK
      nlinarith
    have h4 := h1 (hij.trans h3)
    rw [Real.dist_eq] at h4
    exact lt_asymm h h4
  have hBt := tendsto_measure_iInter_atTop (μ := P) (fun K => (hB K).nullMeasurableSet) hBa
    ⟨0, measure_ne_top P _⟩
  rw [hBi, measure_empty] at hBt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBt (fun _ => zero_le)
    fun K => measure_mono ?_
  rintro ω ⟨t, ht⟩
  let U : Set (I × I) := {p | dist p.1 p.2 < 2 / ((K : ℝ) + 1) ∧ δ < |β p.1 ω - β p.2 ω|}
  have hU : IsOpen U := by
    have h1 : Continuous fun p : I × I => |β p.1 ω - β p.2 ω| :=
      (((hβ.continuous ω).comp continuous_fst).sub ((hβ.continuous ω).comp continuous_snd)).abs
    exact (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const h1)
  have hUn : U.Nonempty := by
    refine ⟨(t, gridPoint (K + 1) (blockIndex (K + 1) t)), ?_, ht⟩
    refine (dist_gridPoint_blockIndex_le K t).trans_lt ?_
    exact div_lt_div_of_pos_right one_lt_two (hpos K)
  obtain ⟨⟨i, j⟩, hij⟩ := (hu.prodMap hu).exists_mem_open hU hUn
  simp only [B, Set.mem_iUnion]
  exact ⟨i, j, hij.1, hij.2⟩

end Oscillation

end CovarianceLoss.GaussianInterval
