import CovarianceLoss.DriftConvergence.ConditionalLaw
import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.SmallGain.CriticalLimit






















namespace CovarianceLoss.SmallGain

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics BergerCorollary DriftConvergence
open scoped Topology ENNReal NNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Kernel ℝ ℝ} {M : ℝ → ℝ}
  {K α σ : ℝ} {X Y : ℕ → Ω → ℝ}




structure MajorReveszModel (H : Kernel ℝ ℝ) (M : ℝ → ℝ) (K : ℝ) : Prop where
  measurable : Measurable M
  centred : ∀ x, ∫ t, t ∂(H x) = 0
  growth : ∃ c d : ℝ, ∀ x, |M x| ≤ c + d * |x|
  secondMoment : ∀ x, ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂(H x) ≤ ENNReal.ofReal (K ^ 2)
  neg : ∀ x < 0, M x < 0
  pos : ∀ x > 0, 0 < M x
  separated : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → 0 < δ₂ → ∃ m > 0, ∀ x, δ₁ ≤ |x| → |x| ≤ δ₂ → m ≤ |M x|
  differentiable : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ M x
  twice : DifferentiableAt ℝ (deriv M) 0

namespace MajorReveszModel

 
theorem root (h : MajorReveszModel H M K) : M 0 = 0 := by
  have h1 : ContinuousAt M 0 := h.differentiable.self_of_nhds.continuousAt
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (eventually_nhdsWithin_of_forall fun x hx => (h.neg x hx).le)
  · exact ge_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun x hx => (h.pos x hx).le)

 
theorem restoring (h : MajorReveszModel H M K) : Restoring M 0 where
  separated δ hδ _ := by
    obtain ⟨m, hm, h1⟩ := h.separated δ δ⁻¹ hδ (inv_pos.2 hδ)
    refine ⟨m * δ, mul_pos hm hδ, fun x h2 h3 => ?_⟩
    rw [sub_zero] at h2 h3 ⊢
    have h4 : M x * x = |M x| * |x| := by
      rw [← abs_mul, abs_of_nonneg]
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact (mul_pos_of_neg_of_neg (h.neg x hx) hx).le
      · rw [hx, mul_zero]
      · exact (mul_pos (h.pos x hx) hx).le
    rw [h4]
    exact mul_le_mul (h1 x h2 h3) h2 hδ.le (abs_nonneg _)
  growth := by
    obtain ⟨c, d, h1⟩ := h.growth
    exact ⟨d, c, fun x => (h1 x).trans_eq (add_comm _ _)⟩

theorem regressionFunction (h : MajorReveszModel H M K) (hα : 0 < deriv M 0) :
    RegressionFunction M 0 (deriv M 0) where
  toRestoring := h.restoring
  root := h.root
  slope := h.differentiable.self_of_nhds.hasDerivAt
  slope_pos := hα

 
theorem hasHolderSlope (h : MajorReveszModel H M K) : HasHolderSlope M 0 (deriv M 0) 1 := by
  have h1 : (fun x => deriv M x - deriv M 0) =O[𝓝 0] fun x => x - 0 := h.twice.isBigO_sub
  obtain ⟨C, hC⟩ := h1.bound
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (hC.and h.differentiable)
  refine IsBigO.of_bound |C| ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have h3 (y : ℝ) (hy : y ∈ Metric.closedBall (0 : ℝ) |x|) :
      ‖deriv M y - deriv M 0‖ ≤ C * ‖y - 0‖ ∧ DifferentiableAt ℝ M y := by
    rw [Metric.mem_closedBall] at hy
    exact h2 (hy.trans_lt hx)
  have h4 := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => M y - deriv M 0 * y) (f' := fun y => deriv M y - deriv M 0) (C := |C| * |x|)
    (fun y hy => (((h3 y hy).2.hasDerivAt.sub ((hasDerivAt_id y).const_mul (deriv M 0))).congr_deriv
      (by rw [mul_one])).hasDerivWithinAt) (fun y hy => ?_)
    (Metric.mem_closedBall_self (abs_nonneg x)) (y := x) (by simp)
  · rw [h.root, mul_zero, sub_zero, sub_zero, sub_zero] at h4
    rw [sub_zero, one_add_one_eq_two, Real.rpow_two, norm_pow, Real.norm_eq_abs |x|, abs_abs, sq,
      ← mul_assoc]
    exact h4
  · refine (h3 y hy).1.trans (mul_le_mul (le_abs_self C) ?_ (norm_nonneg _) (abs_nonneg C))
    rwa [← dist_eq_norm, ← Metric.mem_closedBall]

 
theorem memLp (h : MajorReveszModel H M K) (x : ℝ) : MemLp (fun t : ℝ => t) 2 (H x) := by
  refine (memLp_two_iff_integrable_sq (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable).2
    ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg t)]
  exact (h.secondMoment x).trans_lt ENNReal.ofReal_lt_top

theorem lintegral_sq (h : MajorReveszModel H M K) (x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂(H x) = ENNReal.ofReal (∫ t, t ^ 2 ∂(H x)) :=
  (ofReal_integral_eq_lintegral_ofReal (h.memLp x).integrable_sq
    (ae_of_all _ fun t => sq_nonneg t)).symm

 
theorem variance_eq (h : MajorReveszModel H M K) (x : ℝ) :
    Var[fun t : ℝ => t; H x] = ∫ t, t ^ 2 ∂(H x) :=
  variance_of_integral_eq_zero (X := fun t : ℝ => t) measurable_id.aemeasurable (h.centred x)

end MajorReveszModel



structure MajorReveszScheme (μ : Measure Ω) (H : Kernel ℝ ℝ) (M : ℝ → ℝ) (X Y : ℕ → Ω → ℝ) :
    Prop where
  measurable : ∀ n, Measurable (X (n + 1))
  law : HasResponseLaw (fun n => X (n + 1)) (fun n => Y (n + 1)) (fun _ => H) μ
  step : ∀ n : ℕ, ∀ᵐ ω ∂μ, X (n + 2) ω = X (n + 1) ω - (M (X (n + 1) ω) + Y (n + 1) ω) / (n + 1)

 
def schemeError (M : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  n * (X n ω - X (n + 1) ω) - M (X n ω)

 
theorem tendsto_measureReal_lt [IsProbabilityMeasure μ] {V : ℕ → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hV : TendstoInDistribution V atTop (fun x : ℝ => x) (fun _ => μ) ν) (t : ℝ) :
    Tendsto (fun n => μ.real {ω | V n ω < t}) atTop (𝓝 (ν.real (Set.Iio t))) := by
  have h0 : ν (frontier (Set.Iio t)) = 0 := by rw [frontier_Iio, measure_singleton]
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hV.tendsto
    (E := Set.Iio t) (by simpa only [Measure.coe_toProbabilityMeasure, Measure.map_id'] using h0)
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id'] at h1
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1).congr fun n => ?_
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hV.forall_aemeasurable n)
    measurableSet_Iio]
  rfl

namespace MajorReveszScheme

theorem schemeError_ae_eq (h : MajorReveszScheme μ H M X Y) (i : ℕ) :
    schemeError M X (i + 1) =ᵐ[μ] Y (i + 1) := by
  filter_upwards [h.step i] with ω hω
  have h1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [schemeError, hω]
  push_cast
  field_simp
  ring

theorem measurable_schemeError (h : MajorReveszScheme μ H M X Y) (hM : Measurable M) (i : ℕ) :
    Measurable[iterateFiltration (fun n => X (n + 1)) h.measurable (i + 1)]
      (schemeError M X (i + 1)) := by
  set ℱ := iterateFiltration (fun n => X (n + 1)) h.measurable with hℱ
  have h1 : Measurable[ℱ (i + 1)] (X (i + 1)) :=
    (measurable_iterate (hx := h.measurable) i).mono (ℱ.mono i.le_succ) le_rfl
  have h2 : Measurable[ℱ (i + 1)] (X (i + 2)) := measurable_iterate (hx := h.measurable) (i + 1)
  exact ((h1.sub h2).const_mul _).sub (hM.comp h1)

theorem hasCondDistrib_schemeError (h : MajorReveszScheme μ H M X Y) (i : ℕ) :
    HasCondDistrib (schemeError M X (i + 1)) (fun ω (j : Fin (i + 1)) => X (j + 1) ω)
      (H.comap (fun p => p (Fin.last i)) (measurable_lastEntry i)) μ := by
  refine HasLaw.congr (h.law i) ?_
  filter_upwards [h.schemeError_ae_eq i] with ω hω
  rw [hω]

variable [IsProbabilityMeasure μ] [IsMarkovKernel H]

theorem condLExp_schemeError (h : MajorReveszScheme μ H M X Y) {g : ℝ → ℝ} (hg : Measurable g)
    (i : ℕ) :
    μ⁻[fun ω => ENNReal.ofReal (g (schemeError M X (i + 1) ω)) |
      iterateFiltration (fun n => X (n + 1)) h.measurable i] =ᵐ[μ]
      fun ω => ∫⁻ t, ENNReal.ofReal (g t) ∂(H (X (i + 1) ω)) :=
  condLExp_comap_ae_eq (h.hasCondDistrib_schemeError i) (measurable_iterates h.measurable i)
    (F := fun p => ENNReal.ofReal (g p.2)) (hg.comp measurable_snd).ennreal_ofReal

theorem memLp_schemeError (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y) (i : ℕ) :
    MemLp (schemeError M X (i + 1)) 2 μ := by
  have hm : Measurable (schemeError M X (i + 1)) :=
    (h.measurable_schemeError hM.measurable i).mono (Filtration.le _ _) le_rfl
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  have h1 := setLIntegral_condLExp
    (Filtration.le (iterateFiltration (fun n => X (n + 1)) h.measurable) i) μ
    (fun ω => ENNReal.ofReal (schemeError M X (i + 1) ω ^ 2)) MeasurableSet.univ
  rw [setLIntegral_univ, setLIntegral_univ] at h1
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), ← h1,
    lintegral_congr_ae (h.condLExp_schemeError (g := fun t => t ^ 2) (measurable_id.pow_const 2) i)]
  refine (lintegral_mono fun ω => hM.secondMoment (X (i + 1) ω)).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

theorem localDifferences (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y) :
    LocalDifferences μ (iterateFiltration (fun n => X (n + 1)) h.measurable)
      (schemeError M X) where
  adapted i := (h.measurable_schemeError hM.measurable i).stronglyMeasurable
  finite i := by
    refine condLExp_ne_top ?_
    have h1 := (memLp_schemeError hM h i).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  centred i A hA _ := by
    have h0 := (memLp_schemeError hM h i).integrable one_le_two
    have h1 : μ[schemeError M X (i + 1) | iterateFiltration (fun n => X (n + 1)) h.measurable i]
        =ᵐ[μ] fun ω => ∫ t, t ∂(H (X (i + 1) ω)) :=
      GaussianInterval.condExp_of_hasCondDistrib (measurable_iterates h.measurable i)
        ((h.measurable_schemeError hM.measurable i).mono (Filtration.le _ _) le_rfl)
        (h.hasCondDistrib_schemeError i) (g := fun p => p.2) measurable_snd.stronglyMeasurable h0
    rw [← setIntegral_condExp (Filtration.le _ i) h0 hA, integral_congr_ae (ae_restrict_of_ae h1)]
    simp only [hM.centred, integral_zero]

 
theorem ae_condSq_eq (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y) :
    ∀ᵐ ω ∂μ, ∀ i, condSq μ (iterateFiltration (fun n => X (n + 1)) h.measurable)
      (schemeError M X) i ω = Var[fun t : ℝ => t; H (X (i + 1) ω)] := by
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [h.condLExp_schemeError (g := fun t => t ^ 2) (measurable_id.pow_const 2) i]
    with ω hω
  simp only [condSq, condMean, Real.norm_eq_abs, sq_abs]
  rw [hω, hM.lintegral_sq, hM.variance_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg t)]

theorem quasiAdaptive (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y) :
    QuasiAdaptive μ (iterateFiltration (fun n => X (n + 1)) h.measurable) M 1 X (fun _ _ => 1)
      (schemeError M X) where
  state i := measurable_iterate (hx := h.measurable) i
  gain _ := measurable_const
  gain_pos _ := ae_of_all _ fun _ => one_pos
  gain_lim := ae_of_all _ fun _ => tendsto_const_nhds
  noise := localDifferences hM h
  bounded := by
    filter_upwards [ae_condSq_eq hM h] with ω hω
    refine ⟨K ^ 2, fun i => ?_⟩
    rw [hω, hM.variance_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg K)).1
      ((hM.lintegral_sq _).symm.trans_le (hM.secondMoment _))
  step i := ae_of_all _ fun ω => by
    have h1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [schemeError]
    push_cast
    field_simp
    ring

 
theorem ae_tendsto_zero (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) :=
  (quasiAdaptive hM h).ae_tendsto_state one_pos hM.restoring

 
theorem tailSquares (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y)
    (h3 : Tendsto (fun A : ℝ => limsup (fun x => ∫⁻ t in {t | A ≤ |t|}, ENNReal.ofReal (t ^ 2)
      ∂(H x)) (𝓝 0)) atTop (𝓝 0)) :
    TailSquares μ (iterateFiltration (fun n => X (n + 1)) h.measurable) (schemeError M X) := by
  intro δ hδ
  obtain ⟨A, hA⟩ := (h3.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).exists
  have h4 := eventually_lt_of_limsup_lt hA
  have hs : MeasurableSet {t : ℝ | A ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  refine ⟨A, ?_⟩
  have h5 : ∀ᵐ ω ∂μ, ∀ i, condMean μ (iterateFiltration (fun n => X (n + 1)) h.measurable i)
      (largeSq (schemeError M X (i + 1)) A) ω =
      (∫⁻ t in {t | A ≤ |t|}, ENNReal.ofReal (t ^ 2) ∂(H (X (i + 1) ω))).toReal := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [h.condLExp_schemeError (g := {t : ℝ | A ≤ |t|}.indicator fun t => t ^ 2)
      ((measurable_id.pow_const 2).indicator hs) i] with ω hω
    refine congrArg ENNReal.toReal (hω.trans ?_)
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ {t : ℝ | A ≤ |t|} <;> simp [ht]
  filter_upwards [h5, ae_tendsto_zero hM h] with ω h6 h7
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 h7).eventually h4] with i hi
  rw [h6 i]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hi.le



theorem theorem2 (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y)
    (h0 : 0 < deriv M 0) (h1 : deriv M 0 < 1 / 2) :
    ∃ Z : Ω → ℝ, Measurable Z ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ) ^ deriv M 0 * X n ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨z, hz, h2⟩ := (quasiAdaptive hM h).exists_limit one_pos (hM.regressionFunction h0)
    (by rwa [div_one]) one_pos hM.hasHolderSlope one_pos hasGainRate_const
  refine ⟨z, hz, ?_⟩
  simpa only [div_one, sub_zero] using h2

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {Z : Ω' → ℝ}



theorem theorem1 (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y)
    (hα : deriv M 0 = 1 / 2)
    (h2 : Tendsto (fun x => Var[fun t : ℝ => t; H x]) (𝓝 0) (𝓝 (σ ^ 2)))
    (h3 : Tendsto (fun A : ℝ => limsup (fun x => ∫⁻ t in {t | A ≤ |t|}, ENNReal.ofReal (t ^ 2)
      ∂(H x)) (𝓝 0)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * X (n + 1) ω) atTop Z (fun _ => μ) P := by
  have h4 := (quasiAdaptive hM h).tendstoInDistribution_critical (v := σ ^ 2) (Z := Z) (P := P)
    one_pos (hM.regressionFunction (by rw [hα]; norm_num)) (by rw [hα, div_one]) one_pos
    hM.hasHolderSlope one_pos hasGainRate_const (sq_nonneg σ) ?_ (tailSquares hM h h3)
    (by rwa [one_pow, div_one])
  · simpa only [sub_zero] using h4
  · filter_upwards [ae_condSq_eq hM h, ae_tendsto_zero hM h] with ω h5 h6
    simp only [h5]
    exact h2.comp ((tendsto_add_atTop_iff_nat 1).2 h6)

 
theorem theorem1_cdf (hM : MajorReveszModel H M K) (h : MajorReveszScheme μ H M X Y)
    (hα : deriv M 0 = 1 / 2) (hσ : σ ≠ 0)
    (h2 : Tendsto (fun x => Var[fun t : ℝ => t; H x]) (𝓝 0) (𝓝 (σ ^ 2)))
    (h3 : Tendsto (fun A : ℝ => limsup (fun x => ∫⁻ t in {t | A ≤ |t|}, ENNReal.ofReal (t ^ 2)
      ∂(H x)) (𝓝 0)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | √((n : ℝ) / Real.log n) * X n ω < t}) atTop
      (𝓝 ((gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Iio t))) := by
  have h4 : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) h4
  have h5 := tendsto_measureReal_lt (theorem1 hM h hα h2 h3
    (HasLaw.id (μ := gaussianReal 0 (σ ^ 2).toNNReal))) t
  refine (tendsto_add_atTop_iff_nat 1).1 (h5.congr fun n => ?_)
  push_cast
  rfl

end MajorReveszScheme

end CovarianceLoss.SmallGain
