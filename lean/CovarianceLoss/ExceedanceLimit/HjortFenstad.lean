import CovarianceLoss.ExceedanceLimit.SmallTail






















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Transport

variable {ι Ω Ω₀ Ω' F : Type*} {l : Filter ι} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m₁ : MeasurableSpace Ω₀} {π : Measure Ω₀} [IsProbabilityMeasure π]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F]



theorem tendstoInDistribution_comp {Y : ι → Ω₀ → F} {Z : Ω' → F} {X : Ω → Ω₀}
    (h : TendstoInDistribution Y l Z (fun _ => π) ν) (hX : MeasurePreserving X μ π) :
    TendstoInDistribution (fun i ω => Y i (X ω)) l Z (fun _ => μ) ν := by
  have h1 (i : ι) : AEMeasurable (Y i) (μ.map X) := by
    rw [hX.map_eq]
    exact h.forall_aemeasurable i
  refine ⟨fun i => (h1 i).comp_measurable hX.measurable, h.aemeasurable_limit,
    h.tendsto.congr fun i => ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable (h1 i) hX.measurable.aemeasurable]
  rfl

end Transport

variable {Ω Ω' E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] [MeasurableSpace E]
  {P : Measure E} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ≥0 → Ω' → H} {X : Ω → ℕ → E} {R : ℕ → Ω → H} {p : Seminorm ℝ H} {r : ℝ → ℝ → Prop} {a : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [CompleteSpace H]
  [SecondCountableTopology H] in
theorem measurable_sampleError_comp (hΦ : StronglyMeasurable Φ) (hX : Measurable X) (n : ℕ) :
    Measurable fun ω => sampleError P Φ n (X ω) :=
  (stronglyMeasurable_sampleError hΦ n).measurable.comp hX

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem exceedanceSum_map (hΦ : Measurable Φ) (ε : ℝ) :
    exceedanceSum (P.map Φ) id ε = exceedanceSum P Φ ε := by
  have h1 := Measure.infinitePi_map_pi (fun _ : ℕ => P) (f := fun _ => Φ) fun _ => hΦ
  have hm : Measurable fun (ω : ℕ → E) i => Φ (ω i) :=
    Measurable.of_eval fun i => hΦ.comp (measurable_pi_apply i)
  refine tsum_congr fun n => ?_
  have h2 : Measurable fun ω : ℕ → H => featureSum id (n + 1) ω :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  rw [← h1, Measure.map_apply hm (measurableSet_lt measurable_const h2.norm)]
  rfl

 
theorem tendsto_sq_mul_exceedanceSum_of_memLp (hΦ : Measurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * exceedanceSum P Φ ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ y, ‖Φ y‖ ^ 2 ∂P))) := by
  have h1 := tendsto_sq_mul_exceedanceSum (P := P.map Φ) (Φ := id) stronglyMeasurable_id
    ((memLp_map_measure_iff aestronglyMeasurable_id hΦ.aemeasurable).2 hi)
    ((integral_map hΦ.aemeasurable aestronglyMeasurable_id).trans h0)
  simp only [exceedanceSum_map hΦ] at h1
  rwa [integral_map hΦ.aemeasurable (by fun_prop)] at h1

 
theorem hasPathLimit_sampleError (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hX : MeasurePreserving X μ (Measure.infinitePi fun _ : ℕ => P)) :
    HasPathLimit μ (fun n ω => sampleError P Φ n (X ω)) ν B := by
  intro k x hx h0
  have h1 := tendstoInDistribution_partialSums hB hΦ hi hx fun j => (h0 j).le
  simp only [featureSum_sub_mean, smul_smul] at h1
  exact tendstoInDistribution_comp h1 hX

 
theorem lintegral_sq_norm_eval_one (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hi : MemLp Φ 2 P) :
    ∫⁻ ω, ENNReal.ofReal (‖B 1 ω‖ ^ 2) ∂ν = ENNReal.ofReal (featureVariance P Φ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hB.memLp_eval_one.integrable_norm_pow two_ne_zero) (ae_of_all _ fun ω => sq_nonneg _)]
  exact congrArg _ (hB.integral_norm_sq_map rfl hi (ContinuousLinearMap.id ℝ H))

 
theorem hasSmallTail_sampleError (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hX : MeasurePreserving X μ (Measure.infinitePi fun _ : ℕ => P)) :
    HasSmallTail μ fun n ω => sampleError P Φ n (X ω) := by
  refine hasSmallTail_of_tendsto_mean hB (measurable_sampleError_comp hΦ hX.measurable)
    (hasPathLimit_sampleError hB hΦ hi hX) ?_
  have h1 (ε : ℝ) : ∑' n : ℕ, μ {ω | ε < ‖sampleError P Φ (n + 1) (X ω)‖} =
      exceedanceSum P (fun y => Φ y - ∫ y, Φ y ∂P) ε := by
    rw [← tsum_measure_lt_norm_sampleError]
    refine tsum_congr fun n => ?_
    exact hX.measure_preimage (measurableSet_lt measurable_const
      (stronglyMeasurable_sampleError hΦ _).norm.measurable).nullMeasurableSet
  simp only [h1]
  rw [lintegral_sq_norm_eval_one hB hi, featureVariance_eq hi]
  exact tendsto_sq_mul_exceedanceSum_of_memLp (hΦ.measurable.sub_const _) (hi.sub (memLp_const _))
    (integral_sub_mean_eq_zero hi)










theorem tendstoInDistribution_count_sampleError
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hp : Continuous p)
    (hr : IsLevelRelation r) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hX : MeasurePreserving X μ (Measure.infinitePi fun _ : ℕ => P))
    (hRm : ∀ n, Measurable (R n)) (hR : IsUniformRemainder μ R) (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (ε : ℝ) ω => ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧
        r ε (p (sampleError P Φ n (X ω) + R n ω))}.ncard : ℝ)) (𝓝[>] 0)
      (timeOutside p B a) (fun _ => μ) ν := by
  have hm := measurable_sampleError_comp (P := P) hΦ hX.measurable
  exact tendstoInDistribution_count (err := fun n ω => sampleError P Φ n (X ω) + R n ω) hB hp hr
    (fun n => (hm n).add (hRm n))
    ((hasPathLimit_sampleError hB hΦ hi hX).add hm hRm hR.tendstoInMeasure)
    ((hasSmallTail_sampleError hB hΦ hi hX).add hR) ha



theorem ae_finite_count_sampleError
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hp : Continuous p)
    (hr : IsLevelRelation r) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hX : MeasurePreserving X μ (Measure.infinitePi fun _ : ℕ => P))
    (hR : IsUniformRemainder μ R) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      {n : ℕ | r ε (p (sampleError P Φ n (X ω) + R n ω))}.Finite :=
  ae_finite_count hp hr ((hasSmallTail_sampleError hB hΦ hi hX).add hR)

omit [IsProbabilityMeasure P] in
 
theorem lintegral_timeOutside {S : H →L[ℝ] H} (hB : IsBrownianPath ν S B) (hp : Continuous p)
    (ha : 0 ≤ a) : ∫⁻ ω, ENNReal.ofReal (timeOutside p B a ω) ∂ν =
      ∫⁻ ω, ENNReal.ofReal (p (B 1 ω) ^ 2 - a) ∂ν := by
  rw [← hB.lintegral_volume_limit hp ha]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_volume_lt_top hB hp ha] with ω hω
  exact ENNReal.ofReal_toReal hω.ne




theorem lintegral_timeOutside_zero {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [MeasurableSpace H'] [BorelSpace H'] [SecondCountableTopology H']
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hi : MemLp Φ 2 P) (L : H →L[ℝ] H') :
    ∫⁻ ω, ENNReal.ofReal (timeOutside ((normSeminorm ℝ H').comp L.toLinearMap) B 0 ω) ∂ν =
      ENNReal.ofReal (featureVariance P fun y => L (Φ y)) := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun ω => ‖L (B 1 ω)‖ ^ 2)
    ((L.comp_memLp' hB.memLp_eval_one).integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun ω => sq_nonneg _)
  rw [lintegral_timeOutside hB (continuous_norm.comp L.continuous) le_rfl,
    ← hB.integral_norm_sq_map rfl hi L, h1]
  simp only [sub_zero]
  rfl

end CovarianceLoss.ExceedanceLimit
