import CovarianceLoss.CountableVariation
import CovarianceLoss.DirectPosterior.LimitMeasure
import CovarianceLoss.DirectPosterior.PolishLaws
import CovarianceLoss.OccupationPosterior




























namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

section General

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]




theorem IsCid.ae_occupationLimit (h : IsCid q) (x : X) (p₀ : ProbabilityMeasure E) {n : ℕ}
    (c : Fin n → E) :
    ∀ᵐ y ∂continuation q x,
      Tendsto (fun k => empiricalProbability k (joinedPath c y)) atTop
        (𝓝 (occupationLimit p₀ (joinedPath c y))) ∧
      Tendsto (fun k => pathOpinion q x k y) atTop
        (𝓝 (occupationLimit p₀ (joinedPath c y))) := by
  filter_upwards [h.ae_exists_common_limit x c] with y ⟨p, h1, h2⟩
  rw [occupationLimit_eq p₀ h2]
  exact ⟨h2, h1⟩

end General

section Harmonic

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {n : ℕ}

 
theorem harmonic_isCid (hn : 0 ≤ a + n) : IsCid (R.future n) :=
  isCid_of_harmonicSteps hn (R.harmonicSteps n)

variable [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  (hn : 0 ≤ a + n) (x : Fin n → E)

theorem measurable_occupation_joinedPath :
    Measurable fun y => R.occupation (joinedPath x y) :=
  R.measurable_occupation.comp ((measurable_joinedPath n).comp measurable_prodMk_left)

include hn

 
theorem harmonic_weak_limits :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k => empiricalProbability k (joinedPath x y)) atTop
        (𝓝 (R.occupation (joinedPath x y))) ∧
      Tendsto (fun k => R.futureProbability n x k y) atTop
        (𝓝 (R.occupation (joinedPath x y))) :=
  (harmonic_isCid R hn).ae_occupationLimit x R.startProbability x

private theorem harmonic_opinion_limit :
    ∀ᵐ y ∂continuation (R.future n) x, Tendsto (fun k => pathOpinion (R.future n) x k y) atTop
      (𝓝 (R.occupation (joinedPath x y))) :=
  (harmonic_weak_limits R hn x).mono fun _ hy => hy.2

 
theorem harmonic_condExp {A : Set E} (hA : MeasurableSet A) (N : ℕ) :
    (continuation (R.future n) x)[fun y => (R.occupation (joinedPath x y) : Measure E).real A |
        futureFiltration E x N] =ᵐ[continuation (R.future n) x]
      fun y => (R.future n N (withStart x N y)).real A :=
  (harmonic_isCid R hn).condExp_limit_measureReal (measurable_occupation_joinedPath R x)
    (harmonic_opinion_limit R hn x) hA N

 
theorem harmonic_barycenter : evaluation E ∘ₘ R.occupationPosterior n x = R.opinion n x := by
  have h1 := (harmonic_isCid R hn).limit_barycenter (measurable_occupation_joinedPath R x)
    (harmonic_opinion_limit R hn x)
  have hm : Measurable (R.occupation ∘ joinedPath x) := measurable_occupation_joinedPath R x
  rw [R.occupationPosterior_apply, Measure.bind_map hm.aemeasurable (evaluation E).aemeasurable,
    ← R.future_zero]
  exact h1

section Feature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Φ : E → H}



theorem harmonic_feature (hΦ : StronglyMeasurable Φ) (h2 : MemLp Φ 2 (R.opinion n x)) :
    ∫⁻ y, ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂(R.occupation (joinedPath x y) : Measure E)
        ∂continuation (R.future n) x = ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂R.opinion n x ∧
      (∀ N, (continuation (R.future n) x)[
          fun y => ∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E) | futureFiltration E x N]
        =ᵐ[continuation (R.future n) x] fun y => ∫ e, Φ e ∂R.future n N (withStart x N y)) ∧
      ∀ᵐ y ∂continuation (R.future n) x,
        MemLp Φ 2 (R.occupation (joinedPath x y) : Measure E) ∧
        Tendsto (fun N => ∫ e, Φ e ∂R.future n N (withStart x N y)) atTop
          (𝓝 (∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E))) := by
  have hc := harmonic_isCid R hn
  have hT := measurable_occupation_joinedPath R x
  have hl := harmonic_opinion_limit R hn x
  have h3 : MemLp Φ 2 (R.future n 0 (start x)) := by rwa [R.future_zero]
  have h4 := h3.integrable one_le_two
  have h5 := hc.ae_tendsto_featureMean hT hl hΦ h4
  refine ⟨?_, fun N => hc.condExp_limit_feature hT hl hΦ h4 N, ?_⟩
  · rw [hc.lintegral_limit_sq hT hl hΦ, R.future_zero]
  · filter_upwards [(hc.limit_feature hT hl hΦ h3 h5).1, h5] with y h6 h7
    refine ⟨(memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2
      ⟨(hΦ.norm.pow 2).aestronglyMeasurable, ?_⟩, h7⟩
    refine lt_of_eq_of_lt (lintegral_congr fun e => ?_) h6
    rw [eNorm_pow, eNorm_norm]



theorem harmonic_bounded_feature (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ e, ‖Φ e‖ ≤ B) :
    ∀ᵐ y ∂continuation (R.future n) x,
      let t := ∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E)
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Φ (joinedPath x y i)) atTop (𝓝 t) ∧
      Tendsto (fun N => ∫ e, Φ e ∂R.future n N (withStart x N y)) atTop (𝓝 t) ∧
      empiricalFeature Φ (joinedPath x y) = t := by
  have hc := harmonic_isCid R hn
  have hT := measurable_occupation_joinedPath R x
  have hl := harmonic_opinion_limit R hn x
  filter_upwards [hc.ae_tendsto_average hT hl hΦ hB x, hc.ae_tendsto_featureMean hT hl hΦ
    (Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))] with y h1 h2
  exact ⟨h1, h2, empiricalFeature_eq h1⟩

end Feature

section Limits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Φ : E → H}



theorem harmonic_square_limit (hΦ : StronglyMeasurable Φ) (h2 : MemLp Φ 2 (R.opinion n x)) :
    (∀ N, ∫⁻ y, ‖∫ e, Φ e ∂R.future n N (withStart x N y)‖ₑ ^ 2 ∂continuation (R.future n) x ≤
      ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂R.opinion n x) ∧
    (∀ᵐ y ∂continuation (R.future n) x, Tendsto
      (fun N => ∫ e, Φ e ∂R.future n N (withStart x N y)) atTop
        (𝓝 (∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E)))) ∧
    Tendsto (fun N => ∫ y, ‖∫ e, Φ e ∂R.future n N (withStart x N y) -
      ∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E)‖ ^ 2 ∂continuation (R.future n) x)
        atTop (𝓝 0) := by
  have hc := harmonic_isCid R hn
  have h3 : MemLp Φ 2 (R.future n 0 (start x)) := by rwa [R.future_zero]
  have h4 := (harmonic_feature R hn x hΦ h2).2.2.mono fun _ hy => hy.2
  obtain ⟨Θ, -, -, -, h5, h6⟩ := hc.exists_feature_limit x hΦ h3
  refine ⟨fun N => ?_, h4, h6.congr fun N => integral_congr_ae ?_⟩
  · have h7 := hc.lintegral_featureMean_sq_le x hΦ N
    rwa [R.future_zero] at h7
  · filter_upwards [h4, h5] with y h8 h9
    rw [tendsto_nhds_unique h9 h8]
    rfl

 
theorem harmonic_bounded_limit (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ e, ‖Φ e‖ ≤ B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ∞) :
    Tendsto (fun N => eLpNorm (fun y => ∫ e, Φ e ∂R.future n N (withStart x N y) -
      ∫ e, Φ e ∂(R.occupation (joinedPath x y) : Measure E)) p (continuation (R.future n) x))
        atTop (𝓝 0) := by
  obtain ⟨Θ, -, -, h5, h6⟩ := (harmonic_isCid R hn).exists_bounded_feature_limit x hΦ hB
  refine (h6 p hp hfin).congr fun N => eLpNorm_congr_ae ?_
  filter_upwards [harmonic_bounded_feature R hn x hΦ hB, h5] with y h8 h9
  rw [Pi.sub_apply, tendsto_nhds_unique h9 h8.2.1]
  rfl

end Limits



theorem harmonic_total_variation [Countable E] :
    ∀ᵐ y ∂continuation (R.future n) x,
      let t := (R.occupation (joinedPath x y) : Measure E)
      Tendsto (fun k => tvDist (empiricalProbability k (joinedPath x y) : Measure E) t / 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k => tvDist (R.future n k (withStart x k y)) t / 2) atTop (𝓝 0) := by
  have h1 : ∀ᵐ y ∂continuation (R.future n) x, ∀ z : E, _ := ae_all_iff.2 fun z =>
    harmonic_bounded_feature R hn x (Φ := ({z} : Set E).indicator fun _ => (1 : ℝ)) (B := 1)
      (stronglyMeasurable_const.indicator (measurableSet_singleton z))
      (fun e => (norm_indicator_le_norm_self _ _).trans (by simp))
  have h2 (m : Measure E) (z : E) :
      ∫ e, ({z} : Set E).indicator (fun _ => (1 : ℝ)) e ∂m = m.real {z} := by
    rw [integral_indicator_const _ (measurableSet_singleton z), smul_eq_mul, mul_one]
  filter_upwards [h1] with y hy
  constructor
  · refine tendsto_half_tvDist fun z => ?_
    have h3 := (hy z).1.comp (tendsto_add_atTop_nat 1)
    simp_rw [empiricalProbability_mass _ _ (measurableSet_singleton z)]
    rw [h2] at h3
    exact h3
  · refine tendsto_half_tvDist fun z => ?_
    have h3 := (hy z).2.1
    simp only [h2] at h3
    exact h3

end Harmonic

section Independent

variable {E : Type u} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]



theorem occupation_iid_of_strongLaw (P p₀ : ProbabilityMeasure E) :
    ∀ᵐ y ∂Measure.infinitePi fun _ : ℕ => (P : Measure E),
      Tendsto (fun k => empiricalProbability k y) atTop (𝓝 P) ∧ occupationLimit p₀ y = P := by
  have hc (z : TestIndex E) : Continuous fun e => (testFun z e : ℝ) :=
    NNReal.continuous_coe.comp (testFun z).continuous
  have h1 : ∀ᵐ y ∂Measure.infinitePi fun _ : ℕ => (P : Measure E), ∀ z : TestIndex E,
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, (testFun z (y i) : ℝ)) atTop
        (𝓝 (∫ e, (testFun z e : ℝ) ∂(P : Measure E))) := by
    refine ae_all_iff.2 fun z => (empiricalFeature_iid (P : Measure E) (hc z).measurable
      (Integrable.of_bound (hc z).stronglyMeasurable.aestronglyMeasurable 1
        (ae_of_all _ fun e => ?_))).mono fun y hy => hy.1
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast testFun_le_one z e
  filter_upwards [h1] with y hy
  have h2 : Tendsto (fun k => empiricalProbability k y) atTop (𝓝 P) := by
    refine tendsto_iff_lintegral_testFun.2 fun z => ?_
    simp only [lintegral_testFun_eq, empiricalProbability_integral _ _ (hc z).stronglyMeasurable]
    exact ENNReal.tendsto_ofReal ((hy z).comp (tendsto_add_atTop_nat 1))
  exact ⟨h2, occupationLimit_eq p₀ h2⟩

end Independent

end CovarianceLoss.DirectPosterior
