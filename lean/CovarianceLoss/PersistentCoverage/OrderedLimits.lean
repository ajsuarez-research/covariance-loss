import CovarianceLoss.ContinuationLimit.HilbertLimit
import CovarianceLoss.Interior.BallCoverage
import CovarianceLoss.PersistentCoverage.ContrastCoverage
import CovarianceLoss.PersistentCoverage.HilbertComparison
import CovarianceLoss.PersistentCoverage.RandomShape













namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

section Path

variable {γ : Measure H} [IsGaussian γ] {L : ℕ → Measure H} [∀ n, IsProbabilityMeasure (L n)]



theorem tendsto_normCDF_of_wasserstein (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hW : Tendsto (fun n => wassersteinTwo (L n) γ) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => normCDF (L n) t) atTop (𝓝 (normCDF γ t)) := by
  have h1 := tendstoInMeasure_normCDF_of_wasserstein (S := Measure.dirac ()) (L := fun n _ => L n)
    hγ hγ0 (fun ε hε => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hW.eventually (gt_mem_nhds hε)] with n hn
      have h2 : {_ω : Unit | ε ≤ wassersteinTwo (L n) γ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ (h : ε ≤ _) => absurd h (not_le.2 hn)
      rw [h2, measure_empty]) t
  rw [tendstoInMeasure_iff_norm] at h1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(h1 ε hε).eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [dist_eq_norm]
  by_contra h2
  have h3 : {_ω : Unit | ε ≤ ‖normCDF (L n) t - normCDF γ t‖} = Set.univ :=
    Set.eq_univ_of_forall fun _ => not_lt.1 h2
  rw [h3, measure_univ] at hn
  exact lt_irrefl _ hn

omit [CompleteSpace H] [IsGaussian γ] [∀ n, IsProbabilityMeasure (L n)] in
 
theorem tendsto_wassersteinTwo_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (T : H →L[ℝ] F)
    (hW : Tendsto (fun n => wassersteinTwo (L n) γ) atTop (𝓝 0)) :
    Tendsto (fun n => wassersteinTwo ((L n).map T) (γ.map T)) atTop (𝓝 0) := by
  rw [← tendsto_transport_iff_wassersteinTwo] at hW ⊢
  have h1 : Tendsto (fun c : ℝ≥0∞ => 2 * (‖T‖ₑ ^ 2 * c)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun c : ℝ≥0∞ => 2 * (‖T‖ₑ ^ 2 * c) :=
      (ENNReal.continuous_const_mul ENNReal.ofNat_ne_top).comp
        (ENNReal.continuous_const_mul (ENNReal.pow_ne_top eNorm_ne_top))
    simpa using h2.tendsto 0
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis.eventually_iff.1
    (h1.eventually (ge_mem_nhds hε))
  obtain ⟨c, hc0, hcδ⟩ := exists_between hδ
  filter_upwards [hW.eventually (gt_mem_nhds hc0)] with n hn
  refine (quadraticTransportSq_map_le T T hn).trans ?_
  have h2 : ‖T - T‖ₑ = 0 := by
    rw [sub_self, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  rw [h2, zero_pow two_ne_zero, zero_mul, add_zero]
  exact hδε hcδ

end Path

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {Φ : E → H} {B : ℝ}

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [StandardBorelSpace E]
  [Nonempty E] in
 
theorem stronglyMeasurable_terminalFeature_prod (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable fun p : (Fin n → E) × (ℕ → E) => R.terminalFeature Φ n p.1 p.2 := by
  apply StronglyMeasurable.limUnder
  intro k
  have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) => withStart p.1 k p.2 :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (i : ℕ)).comp measurable_snd)
  exact (hΦ.integral_kernel (κ := R.future n k)).comp_measurable h1



theorem measurable_normCDF_scaledFeatureLaw (hΦ : StronglyMeasurable Φ) (n : ℕ) (t : ℝ) :
    Measurable fun x : Fin n → E => normCDF (R.scaledFeatureLaw Φ n x : Measure H) t := by
  have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) =>
      ‖√n • (R.terminalFeature Φ n p.1 p.2 - ∫ z, Φ z ∂R.opinion n p.1)‖ := by
    have h2 := (stronglyMeasurable_terminalFeature_prod R hΦ n).measurable
    have h3 : Measurable fun p : (Fin n → E) × (ℕ → E) => ∫ z, Φ z ∂R.opinion n p.1 :=
      (hΦ.integral_kernel (κ := R.opinion n)).measurable.comp measurable_fst
    exact ((h2.sub h3).const_smul _).norm
  have h2 := Kernel.measurable_kernel_prodMk_left (κ := continuationKernel (R.future n))
    (measurableSet_le h1 (measurable_const (a := t)))
  refine (congrArg Measurable (funext fun x => ?_)).mpr h2.ennreal_toReal
  have h3 : Measurable fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [normCDF, scaledFeatureLaw_eq_map hΦ, Measure.map_map h3
    (R.stronglyMeasurable_terminalFeature hΦ n x).measurable, measureReal_def,
    Measure.map_apply (h3.comp (R.stronglyMeasurable_terminalFeature hΦ n x).measurable)
      (measurableSet_le (by fun_prop) measurable_const), continuationKernel_apply]
  rfl

variable {P : Measure E} [IsProbabilityMeasure P] {γ γ' : Measure H} [IsGaussian γ] [IsGaussian γ']
  {α : ℝ}






theorem credibleBall_coverage_limit_of_ae (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hγ' : ∫ x, x ∂γ' = 0) (hγ0' : γ' ≠ Measure.dirac 0) (hΦ : StronglyMeasurable Φ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) γ) atTop (𝓝 0))
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ') :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF γ' (normQuantile γ α))) := by
  have hM (n : ℕ) (ω : ℕ → E) : IsProbabilityMeasure
      ((continuation (R.future n) (samplePrefix n ω)).map
        (R.terminalFeature Φ n (samplePrefix n ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      (R.stronglyMeasurable_terminalFeature hΦ n _).measurable.aemeasurable).2 inferInstance
  have hs : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL (t : ℝ) : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => normCDF (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) t) atTop
      fun _ => normCDF γ t := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact ((measurable_normCDF_scaledFeatureLaw R hΦ n t).comp
        (measurable_samplePrefix n)).aestronglyMeasurable
    · filter_upwards [hW] with ω hω
      exact tendsto_normCDF_of_wasserstein hγ hγ0 hω t
  simp only [scaledFeatureLaw_eq_map hΦ] at hL
  obtain ⟨h1, h2⟩ := gaussian_coverage_limit hγ hγ0 hγ' hγ0' hα hs hL hZ
  simp only [← credibleRadius_eq_ballRadius hΦ] at h1 h2
  refine ⟨h1, h2.congr fun n => ?_⟩
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, HarmonicRule.credibleBall, Set.mem_ofPred_eq,
    norm_sub_rev]





theorem credibleBall_undercoverage (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h : ∀ u : H, covarianceBilin γ u u ≤ covarianceBilin γ' u u)
    (hΦ : StronglyMeasurable Φ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) γ) atTop (𝓝 0))
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ') :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF γ' (normQuantile γ α))) ∧
      0 < normCDF γ' (normQuantile γ α) ∧ normCDF γ' (normQuantile γ α) ≤ 1 - α ∧
      (normCDF γ' (normQuantile γ α) = 1 - α ↔ γ = γ') := by
  have hγ0' : γ' ≠ Measure.dirac 0 := by
    intro h0
    refine hγ0 (eq_of_covariance_diag hγ (integral_dirac _ _) fun u => ?_)
    rw [← h0]
    refine le_antisymm (h u) ?_
    rw [covarianceBilin_self (μ := γ') IsGaussian.memLp_two_id, h0, variance_dirac]
    exact covarianceBilin_self_nonneg u
  have hq := normQuantile_pos hγ hγ0 hα
  obtain ⟨h1, h2⟩ := credibleBall_coverage_limit_of_ae R hγ hγ0 hγ' hγ0' hΦ hα hW hZ
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · have h3 := strictMonoOn_normCDF hγ' hγ0' Set.self_mem_Ici hq.le hq
    rwa [normCDF_zero hγ' hγ0'] at h3
  · rw [← normCDF_normQuantile hγ hγ0 hα]
    exact normCDF_le_of_covariance_le hγ hγ' h _
  · rw [← normCDF_normQuantile hγ hγ0 hα]
    exact normCDF_eq_iff_of_covariance_le hγ hγ' h hq





theorem equalTailed_undercoverage (ha : 0 < a) (hγ : ∫ x, x ∂γ = 0) (hγ' : ∫ x, x ∂γ' = 0)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) γ) atTop (𝓝 0))
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ')
    {l : H} (hg : 0 < covarianceBilin γ l l)
    (hgv : covarianceBilin γ l l ≤ covarianceBilin γ' l l) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ⟪l, ∫ y, Φ y ∂P⟫ ∈
          equalTailed (R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) α}) atTop
        (𝓝 (limitCoverage α (covarianceBilin γ l l / covarianceBilin γ' l l))) ∧
      0 < limitCoverage α (covarianceBilin γ l l / covarianceBilin γ' l l) ∧
      limitCoverage α (covarianceBilin γ l l / covarianceBilin γ' l l) ≤ 1 - α ∧
      (limitCoverage α (covarianceBilin γ l l / covarianceBilin γ' l l) = 1 - α ↔
        covarianceBilin γ l l = covarianceBilin γ' l l) := by
  set g := covarianceBilin γ l l with hgd
  set v := covarianceBilin γ' l l with hvd
  have hv : 0 < v := hg.trans_le hgv
  have hf : StronglyMeasurable fun y => ⟪l, Φ y⟫ := stronglyMeasurable_inner_left hΦ l
  have hfB : ∀ y, |⟪l, Φ y⟫| ≤ ‖l‖ * B := abs_inner_le_of_norm_le hB l
  have hprob (n : ℕ) : IsMarkovKernel (R.terminalLaw (fun y => ⟪l, Φ y⟫) n) :=
    R.isMarkovKernel_terminalLaw hf.measurable n
  have hint (q : Measure E) [IsProbabilityMeasure q] : ∫ y, ⟪l, Φ y⟫ ∂q = ⟪l, ∫ y, Φ y ∂q⟫ :=
    integral_inner (integrable_of_norm_le hΦ hB q) l
  have hmean (n : ℕ) (x : Fin n → E) : ∫ z, z ∂(R.terminalLaw (fun y => ⟪l, Φ y⟫) n x) =
      ⟪l, ∫ y, Φ y ∂(R.opinion n x)⟫ := by
    rw [R.integral_terminalLaw ha hf.measurable hfB, hint]
  have hproj (μ : Measure H) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) :
      μ.map (innerSL ℝ l) = gaussianReal 0 (covarianceBilin μ l l).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ l), covarianceBilin_self IsGaussian.memLp_two_id,
      ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id, hμ, map_zero]
    rfl
  have hpost : VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw fun y => ⟪l, Φ y⟫) n x)
        (gaussianReal 0 g.toNNReal) := by
    refine vanishesInProbability_of_ae_prefix (fun n => ?_) ?_
    · exact Measurable.comp
        (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
          wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ))
        (f := fun x => (((R.terminalLaw (fun y => ⟪l, Φ y⟫) n x).map fun y =>
          √n * (y - ∫ z, z ∂(R.terminalLaw (fun y => ⟪l, Φ y⟫) n x))).toProbabilityMeasure,
            (gaussianReal 0 g.toNNReal).toProbabilityMeasure))
        measurable_wassersteinTwo
        ((measurable_rescale _ (√n) (measurable_kernel_mean _)).prodMk measurable_const)
    · filter_upwards [hW] with ω hω
      have h1 := tendsto_wassersteinTwo_clm (innerSL ℝ l) hω
      rw [hproj γ hγ] at h1
      refine h1.congr fun n => ?_
      rw [centredErrorLaw_terminalLaw R ha hf.measurable hfB, scaledFeatureLaw_inner R ha hΦ hB]
      rfl
  have hsamp : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n * (∫ z, z ∂(R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) - ⟪l, ∫ y, Φ y ∂P⟫))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) (gaussianReal 0 v.toNNReal) := by
    have h1 := hZ.continuous_comp (innerSL ℝ l).continuous
    have h2 : γ'.map ((innerSL ℝ l) ∘ id) = (gaussianReal 0 v.toNNReal).map id := by
      rw [Function.comp_id, hproj γ' hγ', Measure.map_id]
    have h3 : (fun (n : ℕ) (ω : ℕ → E) => √n *
        (∫ z, z ∂(R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) - ⟪l, ∫ y, Φ y ∂P⟫)) =
        fun (n : ℕ) => (innerSL ℝ l) ∘ fun ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
          ∫ y, Φ y ∂P) := by
      funext n ω
      rw [hmean, Function.comp_apply, innerSL_apply_apply, inner_smul_right, inner_sub_right]
    rw [h3]
    refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
    have h4 := h1.tendsto
    simp only [h2] at h4
    exact h4
  have hmain := tendsto_equalTailed_of_gaussian_limits
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun n ω => R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω))
    (c := fun n ω => ∫ z, z ∂(R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)))
    (θ := fun _ _ => ⟪l, ∫ y, Φ y ∂P⟫) hg hv hpost
    (fun s t => tendsto_measure_Icc_of_gaussian hv hsamp s t) hα
  have hpos := limitCoverage_pos hα (div_pos hg hv)
  refine ⟨?_, hpos, limitCoverage_le hα (div_pos hg hv).le ((div_le_one hv).2 hgv), ?_⟩
  · have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hmain
    rwa [ENNReal.toReal_ofReal hpos.le] at h1
  · rw [limitCoverage_eq_iff hα (div_pos hg hv).le, div_eq_one_iff_eq hv.ne']

end Rule

end CovarianceLoss.PersistentCoverage
