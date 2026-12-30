import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.UniformLoss.Equivalence
















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal Topology

theorem PathsWithin.mono {Ω A T : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
    {Y : Ω → T → ℝ} {μ : Measure A} {X : A → T → ℝ} {ε ε' : ℝ} (h : PathsWithin P Y μ X ε)
    (hε : ε ≤ ε') : PathsWithin P Y μ X ε' := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  refine ⟨π, hπ, h1, h2, le_trans (measure_mono ?_) (h3.trans (ENNReal.ofReal_le_ofReal hε))⟩
  rintro z ⟨t, ht⟩
  exact ⟨t, hε.trans_lt ht⟩



theorem exists_uniform_of_sequences {α : ℕ → Type*} {p : ℝ → ∀ n, α n → Prop}
    {q : ∀ n, α n → Prop} (hp : ∀ n x ε ε', ε ≤ ε' → p ε n x → p ε' n x)
    (h : ∀ (n : ℕ → ℕ) (x : ∀ i, α (n i)), Tendsto n atTop atTop →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, p ε (n i) (x i)) → ∀ᶠ i in atTop, q (n i) (x i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : α n, p δ n x → q n x := by
  by_contra! hcon
  choose n hn x hx hq using fun i : ℕ => hcon (1 / ((i : ℝ) + 1)) (by positivity) i
  obtain ⟨i, hi⟩ := (h n x (tendsto_atTop_mono hn tendsto_id) fun ε hε => by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε]
      with i hi
    exact hp _ _ _ _ hi (hx i)).exists
  exact hq i hi

end CovarianceLoss.UniformLoss

namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss CovarianceLoss.Intervention

open scoped ENNReal Topology unitInterval

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}
  {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {μ : Measure (ℕ → E)} {S : Set ℝ}






theorem ae_limitPath_within_iff (hβ : IsBridge β Pβ) (hf : Measurable f)
    {P : (ℕ → E) → Measure E} [∀ ω, IsProbabilityMeasure (P ω)]
    (hP : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      thresholdDist f (R.opinion n (samplePrefix n ω)) (P ω)) atTop (𝓝 0))
    (hS : Dense S) (hSc : S.Countable) :
    (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        PathsWithin Pβ (fun ω' t => β (featureLevel (P ω) f t) ω')
          (continuation (R.future n) (samplePrefix n ω))
            (R.limitPath ha n (samplePrefix n ω) f) ε) ↔
      ∀ t ∈ S, ∀ᵐ ω ∂μ, Tendsto (fun n =>
        R.featureLoss (thresholdFeature f t) n (samplePrefix n ω)) atTop (𝓝 0) := by
  rw [← ae_ball_iff hSc]
  constructor
  · intro h
    filter_upwards [h, hP] with ω h1 h2
    exact ((R.bridge_limit_tfae ha hβ hf (n := id) tendsto_id
      (x := fun n => samplePrefix n ω) h2 hS).out 1 4).2 h1
  · intro h
    filter_upwards [h, hP] with ω h1 h2
    exact ((R.bridge_limit_tfae ha hβ hf (n := id) tendsto_id
      (x := fun n => samplePrefix n ω) h2 hS).out 1 4).1 h1





theorem tendsto_measure_limitPath_iff (hβ : IsBridge β Pβ) (hf : Measurable f) {P : Measure E}
    [IsProbabilityMeasure P]
    (hP : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      μ {ω | δ < thresholdDist f (R.opinion n (samplePrefix n ω)) P}) atTop (𝓝 0))
    (hS : Dense S) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        μ {ω | ¬ PathsWithin Pβ (fun ω' t => β (featureLevel P f t) ω')
          (continuation (R.future n) (samplePrefix n ω)) (R.limitPath ha n (samplePrefix n ω) f) ε})
            atTop (𝓝 0)) ↔
      ∀ t ∈ S, ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
        μ {ω | δ < R.featureLoss (thresholdFeature f t) n (samplePrefix n ω)}) atTop (𝓝 0) := by
  constructor
  · intro h t _ δ hδ
    obtain ⟨η, hη, N, hN⟩ := exists_uniform_of_sequences (α := fun n => Fin n → E)
      (p := fun ε n x => thresholdDist f (R.opinion n x) P ≤ ε ∧
        PathsWithin Pβ (fun ω' t => β (featureLevel P f t) ω') (continuation (R.future n) x)
          (R.limitPath ha n x f) ε)
      (q := fun n x => R.featureLoss (thresholdFeature f t) n x ≤ δ)
      (fun n x ε ε' hε hx => ⟨hx.1.trans hε, hx.2.mono hε⟩) (fun n x hn hx => by
        have h1 : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) atTop (𝓝 0) := by
          refine Metric.tendsto_nhds.2 fun ε hε => ?_
          filter_upwards [hx (ε / 2) (half_pos hε)] with i hi
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (thresholdDist_nonneg f _ _)]
          linarith [hi.1]
        have h2 := ((R.bridge_limit_tfae ha hβ hf hn h1 dense_univ).out 1 4).2
          fun ε hε => (hx ε hε).mono fun i hi => hi.2
        exact (h2 t (Set.mem_univ t)).eventually_le_const hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hP η hη).add (h η hη)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hcon
    exact absurd (hN n hn _ hcon) (not_le.2 hω)
  · intro h ε hε
    obtain ⟨s₀, δ, w, _, hδ, hw, h1⟩ := exists_limitPath_within.{u, v} hβ hε
    obtain ⟨T, hTS, hT⟩ := exists_finite_thresholds hf P hS (by positivity : 0 < w / 8)
    have h2 : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => √((n : ℝ) / (a + n))) atTop (𝓝 1) := by
      have h4 := (Real.continuous_sqrt.tendsto 1).comp (SpectralCollapse.tendsto_natCast_div_add a)
      rwa [Real.sqrt_one] at h4
    have hη : 0 < w / (8 * (T.card + 1)) := by positivity
    have h4 : Tendsto (fun n => μ {ω | min δ (w / 8) <
        thresholdDist f (R.opinion n (samplePrefix n ω)) P} +
          ∑ u ∈ T, μ {ω | w / (8 * (T.card + 1)) <
            R.featureLoss (thresholdFeature f u) n (samplePrefix n ω)}) atTop (𝓝 0) := by
      have h5 := tendsto_finsetSum T fun u hu => h u (hTS u hu) _ hη
      simpa using (hP _ (lt_min hδ (by positivity : 0 < w / 8))).add h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h2.eventually_ge_atTop s₀, h3.eventually_const_le (by linarith : 1 - δ < 1)]
      with n h5 h6
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le T _)))
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt,
      exists_prop, not_and] at hcon
    obtain ⟨h7, h8⟩ := hcon
    refine hω (h1 R ha n _ f P hf h5 h6 (h7.trans (min_le_left _ _)) fun t => ?_)
    have h9 := R.featureLoss_threshold_le_net ha P hf hT n (samplePrefix n ω) t
    have h10 : ∑ u ∈ T, R.featureLoss (thresholdFeature f u) n (samplePrefix n ω) ≤ w / 8 := by
      refine (Finset.sum_le_card_nsmul T _ _ h8).trans ?_
      rw [nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith [h7.trans (min_le_right δ (w / 8))]

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.Intervention.Mixture

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.DistributionLimit
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.UniformLoss

open scoped ENNReal Topology unitInterval

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}
  {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ}




theorem eventually_limitPath_within (hβ : IsBridge β Pβ) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → E) (f : E → ℝ), Measurable f →
      PathsWithin Pβ (fun ω t => β (featureLevel (R.opinion n x) f t) ω)
        (continuation (R.future n) x) (R.limitPath ha n x f) ε := by
  obtain ⟨s₀, δ, w, _, hδ, hw, h1⟩ := exists_limitPath_within.{u, v} hβ hε
  have h2 : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => √((n : ℝ) / (a + n))) atTop (𝓝 1) := by
    have h4 := (Real.continuous_sqrt.tendsto 1).comp (SpectralCollapse.tendsto_natCast_div_add a)
    rwa [Real.sqrt_one] at h4
  filter_upwards [h2.eventually_ge_atTop s₀, h3.eventually_const_le (by linarith : 1 - δ < 1),
    eventually_budget_le hmn ha.le (by positivity : 0 < w / 8)] with n h4 h5 h6 x f hf
  refine h1 R ha n x f (R.opinion n x) hf h4 h5 ?_ fun t => ?_
  · refine (ciSup_le fun t => ?_).trans hδ.le
    rw [sub_self, abs_zero]
  · refine (M.featureLoss_le ha.le hm (stronglyMeasurable_thresholdFeature hf t)
      (norm_thresholdFeature_le f t) (by positivity : 0 ≤ w / 8) h6 x).trans (le_of_eq ?_)
    ring

omit [StandardBorelSpace E] in


theorem ae_tendsto_thresholdDist (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => thresholdDist f (R.opinion n (samplePrefix n ω)) P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => a / n + m n / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat a).add hmn
  filter_upwards [ae_uniform_frequencies P hf] with ω hω
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hω (ε / 4) (by positivity), h1.eventually_le_const (by positivity : 0 < ε / 4),
    eventually_gt_atTop 0] with n h2 h3 hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thresholdDist_nonneg f _ _)]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (by linarith : ε / 2 < ε)
  have hA : MeasurableSet {x | f x ≤ t} := measurableSet_le hf measurable_const
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := M.abs_measureReal_sub_le ha hm hA hn (samplePrefix n ω)
  have h5 : (a + m n) / (a + n) ≤ a / n + m n / n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_left (add_nonneg ha (hm.nonneg n)) hn0 (by linarith)
  have h6 := h2 t
  rw [real_empiricalLaw _ hA] at h6
  have h7 := abs_sub_le ((R.opinion n (samplePrefix n ω)).real {x | f x ≤ t})
    (empiricalMean ({x | f x ≤ t}.indicator fun _ => (1 : ℝ)) n (samplePrefix n ω))
    (P.real {x | f x ≤ t})
  linarith




theorem ae_limitPath_within (hβ : IsBridge β Pβ) (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      PathsWithin Pβ (fun ω' t => β (featureLevel P f t) ω')
        (continuation (R.future n) (samplePrefix n ω))
          (R.limitPath ha n (samplePrefix n ω) f) ε := by
  filter_upwards [M.ae_tendsto_thresholdDist ha.le hm hmn P hf] with ω hω ε hε
  refine R.eventually_limitPath_within ha hβ hf (n := id) tendsto_id
    (x := fun n => samplePrefix n ω) hω (fun δ hδ => ?_) hε
  filter_upwards [eventually_budget_le hmn ha.le (by positivity : 0 < δ / 8)] with n hn t
  refine (M.featureLoss_le ha.le hm (stronglyMeasurable_thresholdFeature hf t)
    (norm_thresholdFeature_le f t) (by positivity : 0 ≤ δ / 8) hn _).trans (le_of_eq ?_)
  ring

end CovarianceLoss.Intervention.Mixture
