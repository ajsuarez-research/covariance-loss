import CovarianceLoss.GaussianInterval.SingleLevelExample
import CovarianceLoss.Intervention.BridgeIntegral
import CovarianceLoss.Intervention.UniformPath
import CovarianceLoss.QuantilePosterior.CopulaPath
import CovarianceLoss.QuantilePosterior.QuantileTheorem






















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling.QuantileProcess CovarianceLoss.GaussianInterval
open scoped Topology unitInterval BoundedContinuousFunction

section Rearrangement



noncomputable def rearrangement (q : I → ℝ) (u : I) : ℝ :=
  lawQuantile ((volume : Measure I).map q) u

variable {q : I → ℝ}

 
theorem identDistrib_rearrangement (hq : AEMeasurable q volume) :
    IdentDistrib (rearrangement q) q volume volume := by
  have : IsProbabilityMeasure ((volume : Measure I).map q) :=
    (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
  exact ⟨(Intervention.measurable_intervalQuantile _).aemeasurable, hq,
    Intervention.map_intervalQuantile _⟩

 
theorem monotoneOn_rearrangement (hq : AEMeasurable q volume) :
    MonotoneOn (rearrangement q) (Set.Ioo 0 1) := by
  have : IsProbabilityMeasure ((volume : Measure I).map q) :=
    (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
  exact fun u hu v hv huv => lawQuantile_mono _ (Subtype.coe_lt_coe.2 hu.1) huv
    (Subtype.coe_lt_coe.2 hv.2)

 
theorem integral_rearrangement (hq : AEMeasurable q volume) :
    ∫ u, rearrangement q u = ∫ u, q u :=
  (identDistrib_rearrangement hq).integral_eq

end Rearrangement

section Existence

 
theorem exists_isUniformSeq : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (V : ℕ → Ω → Interior),
      IsUniformSeq (fun j ω => (V j ω : ℝ)) P := by
  let μ : Measure Interior := (volume : Measure ℝ).comap Subtype.val
  have hμ : μ.map (Subtype.val : Interior → ℝ) = unifLaw :=
    (measurePreserving_subtypeVal measurableSet_Ioo).map_eq
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).1
      (hμ ▸ isProbabilityMeasure_unifLaw)
  refine ⟨ℕ → Interior, inferInstance, Measure.infinitePi fun _ => μ, inferInstance,
    fun j ω => ω j, fun j => measurable_subtypeVal.comp (measurable_pi_apply j), ?_, fun j => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ => Subtype.val) fun _ => measurable_subtypeVal
  · change (Measure.infinitePi fun _ => μ).map (Subtype.val ∘ fun ω => ω j) = _
    rw [← Measure.map_map measurable_subtypeVal (measurable_pi_apply j),
      Measure.infinitePi_map_eval, hμ]



theorem exists_isGaussianPath_bridge (a : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
    (_ : IsProbabilityMeasure Q) (U : Ω → Path), Measurable U ∧
      IsGaussianPath U (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q := by
  obtain ⟨Ω, _, Q, B, hB⟩ := SingleLevel.exists_isBrownianReal
  obtain ⟨C, hC, -⟩ := exists_isNormalizedBrownian hB
  have hβ := Intervention.isBridge_of_isNormalizedBrownian hC
  set β : I → Ω → ℝ := fun t ω => C (unitInterval.toNNReal t) ω - t * C 1 ω
  refine ⟨Ω, _, Q, hβ.isProbabilityMeasure, fun ω => ⟨fun u => a * β u ω,
    continuous_const.mul (hβ.continuous ω)⟩, ?_, ?_, fun u => ?_, fun u v => ?_⟩
  · exact ContinuousMap.measurable_iff_eval.2 fun u => (hβ.measurable u).const_mul a
  · exact hβ.isGaussianProcess.smul fun _ => a
  · exact (integral_const_mul _ _).trans (by rw [hβ.integral_eq_zero, mul_zero])
  · have := hβ.isProbabilityMeasure
    have h1 := hβ.covariance_eq u v
    rw [covariance_eq_sub (hβ.memLp_two u) (hβ.memLp_two v), hβ.integral_eq_zero, zero_mul,
      sub_zero] at h1
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change a * β u ω * (a * β v ω) = a ^ 2 * (β u ω * β v ω)
    ring

end Existence

 
noncomputable def copulaRecursion (c k : ℝ) : ℕ → Interior → Path :=
  rankKernel fun i => copulaPath (bandwidth c k i)

 
theorem copulaRecursion_apply {c k : ℝ} (hc : 0 < c) {i : ℕ} (hi : 0 < i) (v : Interior) {u : I}
    (hu : (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1) : copulaRecursion c k i v u =
      stdCDF ((normalQuantile u - bandwidth c k i * normalQuantile v) /
        √(1 - bandwidth c k i ^ 2)) :=
  copulaPath_eq (bandwidth_lt_one hc hi) v.2 hu

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a c k : ℝ}
  {V : ℕ → Ω → Interior} {S : ℕ → Ω → Path}



structure PrintedRecursion (a c k : ℝ) (V : ℕ → Ω → Interior) (S : ℕ → Ω → Path)
    (P : Measure Ω) : Prop where
  a_pos : 0 < a
  c_mem : c ∈ Set.Ioo (0 : ℝ) 1
  k_mem : k ∈ Set.Ioo (0 : ℝ) 1
  ranks : IsUniformSeq (fun j ω => (V j ω : ℝ)) P
  tails : OrderedTails (fun j => update a (copulaRecursion c k) j ∘ V j) S P

theorem indicatorFamily_bandwidth {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    IndicatorFamily fun i => copulaPath (bandwidth c k i) :=
  indicatorFamily_copulaPath ((eventually_gt_atTop 0).mono fun _ hi => bandwidth_lt_one hc hi)
    (tendsto_bandwidth c hk)

 
theorem exists_printedRecursion (ha : 0 < a) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (V : ℕ → Ω → Interior) (S : ℕ → Ω → Path),
        PrintedRecursion a c k V S P := by
  obtain ⟨Ω, _, P, hP, V, hV⟩ := exists_isUniformSeq
  obtain ⟨S, -, hS⟩ := exists_orderedTails (indicatorFamily_bandwidth hc.1 hk.1) hV a
  exact ⟨Ω, _, P, hP, V, S, ha, hc, hk, hV, hS⟩

namespace PrintedRecursion

theorem indicatorFamily (h : PrintedRecursion a c k V S P) :
    IndicatorFamily fun i => copulaPath (bandwidth c k i) :=
  indicatorFamily_bandwidth h.c_mem.1 h.k_mem.1

theorem measurable_kernel (h : PrintedRecursion a c k V S P) :
    ∀ j : ℕ, 0 < j → ∀ t : I, Measurable fun v => copulaRecursion c k j v t :=
  h.indicatorFamily.measurable_rankKernel



theorem indepFun_tails (h : PrintedRecursion a c k V S P) {n N : ℕ} (hN : n ≤ N) :
    IndepFun (S (n + 1) - S (N + 1)) (S (N + 1)) P := by
  have hu := update_measurable a (kernel_measurable h.measurable_kernel)
  exact h.tails.indep (fun j => (hu j).comp (h.ranks.measurable_rank j))
    (h.ranks.iIndepFun_rank.comp _ hu) hN

variable [IsProbabilityMeasure P]

section Tails

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {G : Ω' → Path} {n m : ℕ → ℕ} {r : ℝ}



theorem theorem2 (h : PrintedRecursion a c k V S P)
    (hG : IsGaussianPath G (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q) :
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun j : ℕ => ∫ ω, f (restrictPath (√(j : ℝ) • S j ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (G ω)) ∂Q)) :=
  tendsto_raw h.indicatorFamily h.ranks h.tails hG



theorem tendsto_tails (h : PrintedRecursion a c k V S P)
    (hG : IsGaussianPath G (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) (hr : 0 < r)
    (hR : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 r)) :
    (∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i => ∫ ω, f (restrictPath (√(n i : ℝ) • S (n i + 1) ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (G ω)) ∂Q))) ∧
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i => ∫ ω, f (restrictPath (√(n i : ℝ) • S (m i + 1) ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (√(r⁻¹) • G ω)) ∂Q)) := by
  have h1 := tendstoInDistribution_raw h.indicatorFamily h.ranks h.tails hG
  have h2 := first_tail (E := Path) h1 hn
  have h3 := shifted_tail (E := Path) h1 hn hm hr hR
  exact ⟨(weak_iff_supremum_tests h2.forall_aemeasurable h2.aemeasurable_limit).1 h2,
    (weak_iff_supremum_tests h3.forall_aemeasurable h3.aemeasurable_limit).1 h3⟩



theorem tendsto_difference (h : PrintedRecursion a c k V S P)
    (hG : IsGaussianPath G (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q)
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i => ((n i : ℝ) + m i) / n i) atTop (𝓝 r)) :
    (∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i => ∫ ω, f (restrictPath (√(n i : ℝ) • ∑ j ∈ range (m i),
        update a (copulaRecursion c k) (n i + j) (V (n i + j) ω))) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (√(1 - r⁻¹) • G ω)) ∂Q))) ∧
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i => ∫ ω, f (restrictPath (√(n i : ℝ) •
        (S (n i + 1) ω - S (n i + m i + 1) ω))) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (√(1 - r⁻¹) • G ω)) ∂Q)) := by
  have h1 := raw_update_limit h.measurable_kernel h.ranks.measurable_rank h.ranks.iIndepFun_rank
    h.tails hG.isGaussianProcess hG.integral_eq_zero (h.theorem2 hG) hn hr hR
  refine ⟨h1, fun f => (h1 f).congr fun i => ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [h.tails.block (n i) (m i)] with ω hω
  exact congrArg (fun x : Path => f (restrictPath (√(n i : ℝ) • x))) hω

end Tails

section Mean

variable {𝒴 : ℕ → MeasurableSpace Ω} {q : ℕ → Ω → I → ℝ}





theorem proposition5_mean (h : PrintedRecursion a c k V S P) (h𝒴 : ∀ n, 𝒴 n ≤ mΩ)
    (hind : ∀ n, Indep (𝒴 n)
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    (hq : ∀ n, ∀ᵐ ω ∂P, Integrable (q n ω) volume)
    (hqm : ∀ n, StronglyMeasurable[𝒴 n] fun ω => ∫ t, q n ω t)
    (hqi : ∀ n, Integrable (fun ω => ∫ t, q n ω t) P) (n : ℕ) :
    P[fun ω => ∫ t, rearrangement (fun u => q n ω u + S (n + 1) ω u) t | 𝒴 n] =ᵐ[P]
      fun ω => ∫ t, q n ω t :=
  condExp_rearranged_mean h.indicatorFamily h.ranks h.tails h𝒴 hind hq hqm hqi
    (fun n => (hq n).mono fun ω hω => identDistrib_rearrangement
      (hω.aemeasurable.add (S (n + 1) ω).continuous.aemeasurable)) n



theorem proposition5_variance (h : PrintedRecursion a c k V S P) (h𝒴 : ∀ n, 𝒴 n ≤ mΩ)
    (hind : ∀ n, Indep (𝒴 n)
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    (hq : ∀ n, ∀ᵐ ω ∂P, Integrable (q n ω) volume) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) * (P[fun ω =>
      ((∫ t, rearrangement (fun u => q n ω u + S (n + 1) ω u) t) - ∫ t, q n ω t) ^ 2 | 𝒴 n]) ω)
      atTop (𝓝 (a ^ 2 / 12)) :=
  tendsto_mul_condExp_rearranged_mean h.indicatorFamily h.ranks h.tails h𝒴 hind hq
    fun n => (hq n).mono fun ω hω => identDistrib_rearrangement
      (hω.aemeasurable.add (S (n + 1) ω).continuous.aemeasurable)




theorem tendsto_variance_rearranged (h : PrintedRecursion a c k V S P) {n m : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i => ((n i : ℝ) + m i) / n i) atTop (𝓝 r)) {q : ℕ → I → ℝ}
    (hq : ∀ i, Integrable (q i) volume) :
    Tendsto (fun i => Var[fun ω => √(n i : ℝ) * ((∫ t, rearrangement
      (rawQuantile a V (copulaRecursion c k) (q i) (n i) (m i) ω) t) - ∫ t, q i t); P])
      atTop (𝓝 ((1 - r⁻¹) * a ^ 2 / 12)) :=
  rearranged_update_variance h.measurable_kernel h.ranks.measurable_rank h.ranks.iIndepFun_rank
    h.tails (fun j _ => memLp_pathMean h.indicatorFamily h.ranks h.tails j)
    (fun j _ => integral_pathMean h.indicatorFamily h.ranks h.tails j)
    (tendsto_mul_integral_pathMean_sq h.indicatorFamily h.ranks h.tails) hn hr hR hq
    fun i => ae_of_all _ fun _ => identDistrib_rearrangement
      ((hq i).aemeasurable.add (ContinuousMap.continuous _).aemeasurable)

end Mean

end PrintedRecursion

end CovarianceLoss.QuantilePosterior
