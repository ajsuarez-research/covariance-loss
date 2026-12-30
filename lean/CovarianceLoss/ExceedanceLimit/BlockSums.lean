import CovarianceLoss.ExceedanceCounts.HsuRobbins
import CovarianceLoss.HilbertProjections
import CovarianceLoss.Intervention.HilbertCLT
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Blocks

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ψ : E → H} {k : ℕ} {n : Fin (k + 1) → ℕ}

 
def blockSum (Ψ : E → H) (m : ℕ) (y : Fin m → E) : H := ∑ i, Ψ (y i)

theorem measurable_blockSum (hΨ : Measurable Ψ) (m : ℕ) : Measurable (blockSum Ψ m) :=
  Finset.measurable_fun_sum _ fun i _ => hΨ.comp (measurable_pi_apply i)

omit [MeasurableSpace E] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem featureSum_eq_blockSum (Ψ : E → H) (m : ℕ) (ω : ℕ → E) :
    featureSum Ψ m ω = blockSum Ψ m (samplePrefix m ω) :=
  Finset.sum_range fun i => Ψ (ω i)

omit [MeasurableSpace E] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem featureSum_sub_eq_blockSum (Ψ : E → H) {m m' : ℕ} (h : m ≤ m') (ω : ℕ → E) :
    featureSum Ψ m' ω - featureSum Ψ m ω = blockSum Ψ (m' - m) fun i => ω (m + i) := by
  rw [featureSum, featureSum, ← Finset.sum_Ico_eq_sub _ h, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range]
  rfl



theorem map_blockSums (hn : Monotone n) (hΨ : Measurable Ψ) :
    (Measure.infinitePi fun _ : ℕ => P).map
      (fun ω (j : Fin k) => featureSum Ψ (n j.succ) ω - featureSum Ψ (n j.castSucc) ω) =
        Measure.pi fun j : Fin k => (Measure.infinitePi fun _ : ℕ => P).map
          (featureSum Ψ (n j.succ - n j.castSucc)) := by
  set f : (Σ j : Fin k, Fin (n j.succ - n j.castSucc)) → ℕ := fun p => n p.1.castSucc + p.2 with hf
  have hinj : Function.Injective f := by
    have h1 (p q : Σ j : Fin k, Fin (n j.succ - n j.castSucc)) (hpq : p.1 < q.1) : f p < f q := by
      have h2 : n p.1.succ ≤ n q.1.castSucc := hn (by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hpq)
      have h3 := p.2.2
      simp only [hf]
      omega
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    rcases lt_trichotomy j j' with h2 | rfl | h2
    · exact absurd h (h1 _ _ h2).ne
    · have h3 : n j.castSucc + (i : ℕ) = n j.castSucc + (i' : ℕ) := h
      rw [Fin.ext (Nat.add_left_cancel h3)]
    · exact absurd h (h1 _ _ h2).ne'
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) hinj
  have h2 := Measure.infinitePi_map_piCurry
    (μ := fun (j : Fin k) (_ : Fin (n j.succ - n j.castSucc)) => P)
  have hb (j : Fin k) := measurable_blockSum hΨ (n j.succ - n j.castSucc)
  have h3 : (fun ω (j : Fin k) => featureSum Ψ (n j.succ) ω - featureSum Ψ (n j.castSucc) ω) =
      (fun (y : ∀ j : Fin k, Fin (n j.succ - n j.castSucc) → E) j => blockSum Ψ _ (y j)) ∘
        MeasurableEquiv.piCurry (fun (j : Fin k) (_ : Fin (n j.succ - n j.castSucc)) => E) ∘
          fun ω p => ω (f p) := by
    funext ω j
    exact featureSum_sub_eq_blockSum Ψ (hn (Fin.castSucc_le_succ j)) ω
  have hm : Measurable fun (ω : ℕ → E) p => ω (f p) :=
    Measurable.of_eval fun p => measurable_pi_apply _
  have hb' : Measurable fun (y : ∀ j : Fin k, Fin (n j.succ - n j.castSucc) → E) (j : Fin k) =>
      blockSum Ψ (n j.succ - n j.castSucc) (y j) :=
    Measurable.of_eval fun j => (hb j).comp (measurable_pi_apply j)
  have hc : Measurable
      (MeasurableEquiv.piCurry fun (j : Fin k) (_ : Fin (n j.succ - n j.castSucc)) => E) :=
    MeasurableEquiv.measurable _
  rw [h3, ← Measure.map_map hb' (hc.comp hm), ← Measure.map_map hc hm, h1, h2,
    Measure.infinitePi_map_pi _ hb, Measure.infinitePi_eq_pi]
  congr 1
  funext j
  have h4 : featureSum Ψ (n j.succ - n j.castSucc) =
      blockSum Ψ (n j.succ - n j.castSucc) ∘ samplePrefix (n j.succ - n j.castSucc) :=
    funext fun ω => featureSum_eq_blockSum Ψ _ ω
  rw [h4, ← Measure.map_map (hb j) (measurable_samplePrefix _), map_samplePrefix,
    Measure.infinitePi_eq_pi]

end Blocks

section Laws

variable {ι Ω Ω' Ω'' F : Type*} {l : Filter ι} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {m'' : MeasurableSpace Ω''} {ν' : Measure Ω''} [IsProbabilityMeasure ν'] [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F]

 
theorem tendstoInDistribution_of_map_eq {X : ι → Ω → F} {Z : Ω' → F} {Z' : Ω'' → F}
    (h : TendstoInDistribution X l Z (fun _ => μ) ν) (hZ' : AEMeasurable Z' ν')
    (he : ν.map Z = ν'.map Z') : TendstoInDistribution X l Z' (fun _ => μ) ν' := by
  refine ⟨h.forall_aemeasurable, hZ', ?_⟩
  have h1 : (ν.map Z).toProbabilityMeasure = (ν'.map Z').toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective he
  exact h1 ▸ h.tendsto

omit [IsProbabilityMeasure μ] [MeasurableSpace F] [BorelSpace F] in
 
theorem tendstoInMeasure_of_integral_sq {X : ι → Ω → F} (hX : ∀ i, MemLp (X i) 2 μ)
    (h : Tendsto (fun i => ∫ ω, ‖X i ω‖ ^ 2 ∂μ) l (𝓝 0)) : TendstoInMeasure μ X l 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
  have h1 (i : ι) : eLpNorm (X i - 0) 2 μ = ENNReal.ofReal √(∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
    rw [sub_zero, (hX i).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp
  simp only [h1]
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
  simpa using h2

omit [IsProbabilityMeasure μ] [MeasurableSpace F] [BorelSpace F] in
 
theorem tendstoInMeasure_const {c : ι → F} {d : F} (h : Tendsto c l (𝓝 d)) :
    TendstoInMeasure μ (fun i _ => c i) l fun _ => d := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi
  have h1 : {ω : Ω | ε ≤ ‖c i - d‖} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    rw [Set.mem_ofPred_eq, ← dist_eq_norm] at hω
    exact not_lt.2 hω hi
  rw [h1, measure_empty]

end Laws

section SingleBlock

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → H}




theorem tendstoInDistribution_sqrt_smul_featureSum (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 P) (hZ : AEMeasurable Z ν) (hG : ∀ u : H, ν.map (fun ω => ⟪u, Z ω⟫) =
      gaussianReal 0 (featureVariance P fun y => ⟪u, Φ y⟫).toNNReal)
    {m : ℝ → ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hm : Tendsto (fun t => (m t : ℝ) * t) (𝓝[>] 0) (𝓝 δ)) :
    TendstoInDistribution
      (fun t ω => √t • featureSum (fun y => Φ y - ∫ y, Φ y ∂P) (m t) ω) (𝓝[>] 0)
      (fun ω => √δ • Z ω) (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have e (t : ℝ) (ω : ℕ → E) : √t • featureSum (fun y => Φ y - ∫ y, Φ y ∂P) (m t) ω =
      √((m t : ℝ) * t) • √(m t : ℝ) • sampleError P Φ (m t) ω := by
    rw [featureSum_sub_mean, smul_smul, smul_smul, Real.sqrt_mul (Nat.cast_nonneg _),
      mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
  simp only [e]
  have hm2 (n : ℕ) : MemLp (fun ω => √(n : ℝ) • sampleError P Φ n ω) 2
      (Measure.infinitePi fun _ : ℕ => P) := memLp_empiricalMean_sub hi n
  rcases hδ.eq_or_lt with rfl | hδ'
  · have h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun t ω => √((m t : ℝ) * t) • √(m t : ℝ) • sampleError P Φ (m t) ω) (𝓝[>] 0) 0 := by
      refine tendstoInMeasure_of_integral_sq (fun t => (hm2 _).const_smul _) ?_
      have h2 := hm.mul_const (featureVariance P Φ)
      rw [zero_mul] at h2
      refine squeeze_zero' (.of_forall fun t => integral_nonneg fun ω => sq_nonneg _) ?_ h2
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [norm_smul (√((m t : ℝ) * t)), mul_pow]
      rw [integral_const_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos (m t) with h3 | h3
      · rw [h3, Nat.cast_zero, Real.sqrt_zero]
        simp only [zero_smul, norm_zero, zero_pow two_ne_zero, integral_zero]
        rw [featureVariance_eq hi]
        exact integral_nonneg fun y => sq_nonneg _
      · exact (integral_sq_norm_empiricalMean_sub hΦ hi h3).le
    have h3 := h1.tendstoInDistribution_of_aemeasurable
      (fun t => ((hm2 (m t)).const_smul _).aestronglyMeasurable.aemeasurable) aemeasurable_const
    refine tendstoInDistribution_of_map_eq h3 (hZ.const_smul _) ?_
    simp only [Real.sqrt_zero, zero_smul]
    change Measure.map (fun _ => (0 : H)) _ = _
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · have h1 : Tendsto (fun t => m t) (𝓝[>] 0) atTop := by
      have h2 : Tendsto (fun t : ℝ => (m t : ℝ) * t * t⁻¹) (𝓝[>] 0) atTop :=
        hm.pos_mul_atTop hδ' tendsto_inv_nhdsGT_zero
      refine tendsto_natCast_atTop_iff.1 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_inv_cancel_right₀ (ne_of_gt ht) _
    have hG' : ∀ u : H, ((ν.map Z).toProbabilityMeasure : Measure H).map (fun z => ⟪u, z⟫) =
        gaussianReal 0 (featureVariance P fun y => ⟪u, Φ y⟫).toNNReal := fun u => by
      rw [Measure.coe_toProbabilityMeasure, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ]
      exact hG u
    have h2 := tendstoInDistribution_empiricalMean_hilbert hΦ hi hG'
    have h3 : TendstoInDistribution (fun t ω => √(m t : ℝ) • sampleError P Φ (m t) ω) (𝓝[>] 0) Z
        (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
      refine tendstoInDistribution_of_map_eq (Z := id)
        (ν := ((ν.map Z).toProbabilityMeasure : Measure H)) ⟨fun t => h2.forall_aemeasurable _,
          aemeasurable_id, h2.tendsto.comp h1⟩ hZ ?_
      rw [Measure.map_id, Measure.coe_toProbabilityMeasure]
    have h4 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun t (_ : ℕ → E) => √((m t : ℝ) * t)) (𝓝[>] 0) fun _ => √δ :=
      tendstoInMeasure_const ((Real.continuous_sqrt.tendsto δ).comp hm)
    exact h3.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : H × ℝ => p.2 • p.1) (by fun_prop) h4 fun t => aemeasurable_const

end SingleBlock

end CovarianceLoss.ExceedanceLimit
