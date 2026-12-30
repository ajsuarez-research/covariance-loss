import CovarianceLoss.Intervention.Families
import CovarianceLoss.Intervention.HilbertCoverage












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology RealInnerProductSpace lp

universe u v w

namespace Mixture

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {m : ℕ → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

 
theorem tendsto_featureLoss_zero (M : Mixture R) (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {Φ : E → H} {B : ℝ}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (ω : ℕ → E) :
    Tendsto (fun n => R.featureLoss Φ n (samplePrefix n ω)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [M.eventually_featureLoss_le ha hm hmn hΦ hB (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (featureLoss_nonneg R ha hΦ hB n _)]
  linarith [hn (samplePrefix n ω)]

variable [StandardBorelSpace E] [Nonempty E] {P : Measure E} [IsProbabilityMeasure P]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

 
theorem calibrated_of_centering (M : Mixture R) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) : Calibrated R P Φ :=
  calibrated_of_ae R ha hΦ hB (M.ae_tendsto_traceNorm ha.le hm hmn hΦ hB)
    (ae_of_all _ (M.tendsto_featureLoss_zero ha.le hm hmn hΦ hB)) hc








theorem sqrt_budget_calibration (M : Mixture R) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (P : Measure E) [IsProbabilityMeasure P] :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E, R.featureLoss Φ n x ≤ ε) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ))
        atTop (𝓝 0)) ∧
    (∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ ∫ z, z ∂(G : Measure H) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
        (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) (G : Measure H)) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E,
        √n * ‖∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x‖ ≤ ε) ∧ Calibrated R P Φ) := by
  have hC := M.ae_tendsto_traceNorm (P := P) ha.le hm hmn hΦ hB
  obtain ⟨G, hg, h0, hG, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  refine ⟨fun ε hε => M.eventually_featureLoss_le ha.le hm hmn hΦ hB hε, hC,
    ⟨G, hg, h0, hG, ?_⟩, fun hmr => ⟨fun ε hε => ?_, ?_⟩⟩
  · filter_upwards [R.ae_gaussian_limit_iff_loss ha hΦ hB hC h0 hG] with ω h
    exact h.2.2.2 (M.tendsto_featureLoss_zero ha.le hm hmn hΦ hB ω)
  · filter_upwards [M.eventually_norm_sqrt_centering_le ha.le hm hmr hΦ hB hε] with n hn x
    have h := hn x
    rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  · refine M.calibrated_of_centering ha hm hmn hΦ hB (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_of_all _ (M.tendsto_sqrt_centering_zero ha.le hm hmr hΦ hB)))
    exact (memLp_centering R hΦ hB n).aestronglyMeasurable

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {Ψ : E → H₀} {L : ℝ} {M : Mixture R}




theorem BoundedOperators.calibrated (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) :
    Calibrated R P fun y => c₀ + T (Ψ y) :=
  M.calibrated_of_centering ha hm hmn (stronglyMeasurable_affine c₀ T hΨ) (norm_affine_le c₀ T hB)
    (S.tendstoInMeasure_centering ha hm hmn hΨ hB c₀ T)

end Mixture








theorem exists_uniform_bound_and_calibrated {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L τ : ℝ)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun n : ℕ => C * ((√(n : ℝ))⁻¹ + √(m n / n))) atTop (𝓝 0) ∧
      ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
        (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
        (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : H) (T : H₀ →L[ℝ] H)
        (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
        StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ →
          (∀ n : ℕ, 0 < n →
            √(∫ ω, ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
              empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ^ 2
                ∂(Measure.infinitePi fun _ : ℕ => P)) ≤ C * ((√n)⁻¹ + √(m n / n))) ∧
          Calibrated R P fun y => c₀ + T (Ψ y) := by
  obtain ⟨hr, C, hC, h⟩ := exists_uniform_centering_bound.{u, v, w} ha B L τ hm
  refine ⟨C, hC, by simpa using hr.const_mul C, ?_⟩
  intro E _ _ _ H₀ _ _ _ H _ _ _ _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT
  exact ⟨h E H₀ H R M Ψ c₀ T P hbud S hΨ hB hT, S.calibrated ha hbud hm hΨ hB c₀ T⟩

section Refresh

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem calibrated_refresh (w : Weights E) (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}
    (ha : 0 < a) {m : ℕ → ℝ} (hm : (Policy.mixture w Policy.refresh Q₀ ha.le).WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {Φ : E → H} {B : ℝ}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    Calibrated ((Policy.mix w Policy.refresh).rule Q₀ ha.le) P Φ := by
  have h := (Policy.refresh_boundedOperators w Q₀ ha.le hΦ hB).calibrated (P := P) ha hm hmn hΦ hB
    0 (ContinuousLinearMap.id ℝ H)
  simpa only [zero_add, ContinuousLinearMap.id_apply] using h

end Refresh

section PointMass

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  {P : Measure E} [IsProbabilityMeasure P] [MeasurableSpace ℓ²(E, ℝ)] [BorelSpace ℓ²(E, ℝ)]

 
theorem featureCovariance_pointFeature_ne_zero (h : ∀ y, P ≠ Measure.dirac y) :
    featureCovariance P (pointFeature (E := E)) ≠ 0 := by
  classical
  intro h0
  obtain ⟨y, hy⟩ : ∃ y, P {y} ≠ 0 := by
    by_contra! h1
    have h2 : P Set.univ = 0 := by
      rw [← Set.iUnion_of_singleton]
      exact measure_iUnion_null h1
    exact one_ne_zero (measure_univ.symm.trans h2)
  have hi : MemLp (pointFeature (E := E)) 2 P :=
    memLp_two_of_norm_le stronglyMeasurable_pointFeature (fun z => (norm_pointFeature z).le) P
  have h1 := inner_featureCovariance hi (pointFeature y) (pointFeature y)
  have h2 (z : E) : (pointFeature y : ℓ²(E, ℝ)) z =
      ({y} : Set E).indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z = y
    · rw [hz, pointFeature, lp.single_apply_self, Set.indicator_of_mem (Set.mem_singleton y)]
    · rw [pointFeature, lp.single_apply_ne _ _ _ hz, Set.indicator_of_notMem (by simpa using hz)]
  have h3 (z : E) : ({y} : Set E).indicator (fun _ => (1 : ℝ)) z *
      ({y} : Set E).indicator (fun _ => (1 : ℝ)) z =
        ({y} : Set E).indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ ({y} : Set E)
    · rw [Set.indicator_of_mem hz, mul_one]
    · rw [Set.indicator_of_notMem hz, mul_zero]
  simp only [h0, inner_integral_pointFeature, inner_pointFeature, h2, h3,
    integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul, mul_one, zero_apply,
    inner_zero_left] at h1
  have h4 : P.real {y} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hy
  have h5 : P.real {y} = 1 := mul_left_cancel₀ h4 (by linarith)
  have h6 : P {y}ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton y)).2 (by
    rw [← ofReal_measureReal, h5, ENNReal.ofReal_one])
  have h7 : (id : E → E) =ᵐ[P] fun _ => y := by
    filter_upwards [compl_mem_ae_iff.2 h6] with z hz
    simpa using hz
  refine h y ?_
  rw [← Measure.map_id (μ := P), Measure.map_congr h7, Measure.map_const, measure_univ, one_smul]

end PointMass

section Discrete

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem Mixture.calibrated_of_finite [Fintype E] [Nonempty E] {a : ℝ} {R : HarmonicRule E a}
    (M : Mixture R) {m : ℕ → ℝ} (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (Φ : E → H) : Calibrated R P Φ := by
  obtain ⟨T, hT⟩ := exists_eq_apply_pointFeature Φ
  have h := M.finiteOperators.calibrated (P := P) ha hm hmn stronglyMeasurable_pointFeature
    (fun y => (norm_pointFeature y).le) 0 T
  simpa only [zero_add, hT] using h

variable [Countable E] [Nonempty E] (K : ∀ n, Kernel ((Fin n → E) × E) E)
  [∀ n, IsMarkovKernel (K n)] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}




theorem calibrated_hastings_of_symm (ha : 0 < a)
    (hsymm : ∀ n x y z, K n (x, y) {z} = K n (x, z) {y}) {m : ℕ → ℝ}
    (hm : (hastingsMixture K Q₀ ha.le).WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (c₀ : H) (T : ℓ²(E, ℝ) →L[ℝ] H) :
    Calibrated ((Policy.hastings K).rule Q₀ ha.le) P fun y => c₀ + T (pointFeature y) :=
  (hastingsOperators K Q₀ ha.le hsymm).calibrated ha hm hmn stronglyMeasurable_pointFeature
    (fun y => (norm_pointFeature y).le) c₀ T





theorem tendsto_ball_coverage_hastings_of_cooling [MeasurableSpace ℓ²(E, ℝ)]
    [BorelSpace ℓ²(E, ℝ)] (ha : 0 < a)
    (hsymm : ∀ n x y z, K n (x, y) {z} = K n (x, z) {y}) {C β : ℝ} (hβ : 0 < β)
    (hK : ∀ (i : ℕ) x y, (K i (x, y)).real {y}ᶜ ≤ min 1 (C * ((i : ℝ) + 1) ^ (-β)))
    (hP : ∀ y, P ≠ Measure.dirac y) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, pointFeature y ∂P ∈
      ((Policy.hastings K).rule Q₀ ha.le).credibleBall pointFeature α n (samplePrefix n ω)}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  have h := calibrated_hastings_of_symm K Q₀ (P := P) ha hsymm
    (withinBudget_hastings_of_le K Q₀ ha.le hK) (tendsto_sum_div (tendsto_cooling C hβ)) 0
    (ContinuousLinearMap.id ℝ ℓ²(E, ℝ))
  simp only [zero_add, ContinuousLinearMap.id_apply] at h
  exact h.ball (featureCovariance_pointFeature_ne_zero hP) α hα

end Discrete

end CovarianceLoss.Intervention
