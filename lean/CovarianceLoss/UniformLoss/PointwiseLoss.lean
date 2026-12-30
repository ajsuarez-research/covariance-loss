import CovarianceLoss.UniformLoss.SupremumBound















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss

open scoped ENNReal

universe u

section Thresholds

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ}

 
theorem abs_real_sub_le_of_blockIndex (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ) {K : ℕ}
    (hK : 0 < K) {t u : ℝ}
    (h : blockIndex K (featureLevel q f t) = blockIndex K (featureLevel q f u)) :
    |q.real {y | f y ≤ t} - q.real {y | f y ≤ u}| ≤ 1 / K := by
  have h1 := gridPoint_blockIndex_mem hK (featureLevel q f t)
  have h2 := gridPoint_blockIndex_mem hK (featureLevel q f u)
  rw [h] at h1
  have h3 : (featureLevel q f t : ℝ) = q.real {y | f y ≤ t} := rfl
  have h4 : (featureLevel q f u : ℝ) = q.real {y | f y ≤ u} := rfl
  rw [h3] at h1
  rw [h4] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

 
theorem exists_finite_thresholds (hf : Measurable f) (P : Measure E) [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : Dense S) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset ℝ, (∀ u ∈ T, u ∈ S) ∧
      ∀ t, ∃ u ∈ T, |P.real {y | f y ≤ t} - P.real {y | f y ≤ u}| ≤ η := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hη)
  have hK : 0 < k + 1 := k.succ_pos
  have : Nonempty S := hS.nonempty.to_subtype
  let φ : S → Fin (k + 1) := fun r => ⟨blockIndex (k + 1) (featureLevel P f r),
    lt_of_le_of_lt (blockIndex_le (k + 1) _) (Nat.sub_lt hK Nat.one_pos)⟩
  refine ⟨univ.image fun j => ((Function.invFun φ j : S) : ℝ), fun u hu => ?_, fun t => ?_⟩
  · obtain ⟨j, _, rfl⟩ := mem_image.1 hu
    exact (Function.invFun φ j).2
  · have h1 : ∀ᶠ u in 𝓝[>] t, |P.real {y | f y ≤ t} - P.real {y | f y ≤ u}| ≤ η / 2 := by
      have h2 : Tendsto (fun u : ℝ => |P.real {y | f y ≤ t} - P.real {y | f y ≤ u}|) (𝓝[>] t)
          (𝓝 |P.real {y | f y ≤ t} - P.real {y | f y ≤ t}|) :=
        (tendsto_const_nhds.sub (tendsto_real_le_nhdsGT hf P t)).abs
      rw [sub_self, abs_zero] at h2
      exact h2.eventually_le_const (half_pos hη)
    obtain ⟨v, hv, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1 h1
    obtain ⟨r, hrS, hr1, hr2⟩ := hS.exists_between (Set.mem_Ioi.1 hv)
    refine ⟨_, mem_image_of_mem _ (mem_univ (φ ⟨r, hrS⟩)), ?_⟩
    have h4 : φ (Function.invFun φ (φ ⟨r, hrS⟩)) = φ ⟨r, hrS⟩ := Function.apply_invFun_apply
    have h5 := abs_real_sub_le_of_blockIndex P f hK (congrArg Fin.val h4)
    have h6 : |P.real {y | f y ≤ t} - P.real {y | f y ≤ r}| ≤ η / 2 := h3 ⟨hr1, hr2⟩
    push_cast at h5
    rw [abs_sub_comm] at h5
    have h7 := abs_sub_le (P.real {y | f y ≤ t}) (P.real {y | f y ≤ r})
      (P.real {y | f y ≤ ((Function.invFun φ (φ ⟨r, hrS⟩) : S) : ℝ)})
    linarith

end Thresholds

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}

include ha in
theorem featureLoss_threshold_nonneg (n : ℕ) (x : Fin n → E) (hf : Measurable f) (t : ℝ) :
    0 ≤ R.featureLoss (thresholdFeature f t) n x := by
  rw [R.featureLoss_threshold ha n x hf]
  exact integral_nonneg fun ω => by positivity

include ha in
 
theorem featureLoss_threshold_le_net (P : Measure E) [IsProbabilityMeasure P] (hf : Measurable f)
    {η : ℝ} {T : Finset ℝ}
    (hT : ∀ t, ∃ u ∈ T, |P.real {y | f y ≤ t} - P.real {y | f y ≤ u}| ≤ η) (n : ℕ)
    (x : Fin n → E) (t : ℝ) :
    R.featureLoss (thresholdFeature f t) n x ≤
      2 * ∑ u ∈ T, R.featureLoss (thresholdFeature f u) n x + 2 * η +
        4 * thresholdDist f (R.opinion n x) P := by
  obtain ⟨u, hu, h1⟩ := hT t
  have h2 := R.featureLoss_threshold_le_add ha n x hf t u
  have h3 := single_le_sum (f := fun u => R.featureLoss (thresholdFeature f u) n x)
    (fun v _ => R.featureLoss_threshold_nonneg ha n x hf v) hu
  have h4 := le_thresholdDist f (R.opinion n x) P t
  have h5 := le_thresholdDist f (R.opinion n x) P u
  have h6 : |(R.opinion n x).real {y | f y ≤ t} - (R.opinion n x).real {y | f y ≤ u}| ≤
      η + 2 * thresholdDist f (R.opinion n x) P := by
    rw [abs_le] at h1 h4 h5 ⊢
    constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2]
  linarith

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {x : ∀ i, Fin (n i) → E}

include ha in


theorem uniform_loss_of_dense (hf : Measurable f) {P : Measure E} [IsProbabilityMeasure P]
    (hP : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) l (𝓝 0)) {S : Set ℝ}
    (hS : Dense S)
    (h : ∀ t ∈ S, Tendsto (fun i => R.featureLoss (thresholdFeature f t) (n i) (x i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, R.featureLoss (thresholdFeature f t) (n i) (x i) ≤ ε := by
  obtain ⟨T, hTS, hT⟩ := exists_finite_thresholds hf P hS (by positivity : 0 < ε / 8)
  have h1 : Tendsto (fun i => ∑ u ∈ T, R.featureLoss (thresholdFeature f u) (n i) (x i)) l
      (𝓝 0) := by
    have h2 := tendsto_finsetSum T fun u hu => h u (hTS u hu)
    rwa [sum_const_zero] at h2
  filter_upwards [h1.eventually_le_const (by positivity : 0 < ε / 8),
    hP.eventually_le_const (by positivity : 0 < ε / 8)] with i h2 h3 t
  have h4 := R.featureLoss_threshold_le_net ha P hf hT (n i) (x i) t
  linarith




theorem tendsto_limitDist_iff_uniform (hf : Measurable f) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ∫ ω, n i * thresholdDist f (R.limitLaw ha (n i) (x i) ω)
        (initialMeasure (Fin (n i) → E) E ω) ^ 2 ∂R.jointLaw ha (n i) (x i)) l (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t, R.featureLoss (thresholdFeature f t) (n i) (x i) ≤ ε := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually_le_const hε] with i hi t
    exact (R.featureLoss_threshold_le ha (n i) (x i) hf t).trans hi
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : Tendsto (fun i => 14400 / √(a + n i)) l (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hn)))
    filter_upwards [h ((ε / 28812) ^ 3) (by positivity),
      h1.eventually_lt_const (half_pos hε)] with i h2 h3
    have h4 := R.integral_thresholdDist_le ha (n i) (x i) hf h2
    have h5 : ((ε / 28812) ^ 3) ^ (1 / 3 : ℝ) = ε / 28812 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h6 : 0 ≤ ∫ ω, n i * thresholdDist f (R.limitLaw ha (n i) (x i) ω)
        (initialMeasure (Fin (n i) → E) E ω) ^ 2 ∂R.jointLaw ha (n i) (x i) :=
      integral_nonneg fun ω => by positivity
    rw [h5] at h4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h6]
    linarith




theorem tendsto_limitDist_iff (hf : Measurable f) (hn : Tendsto n l atTop) {P : Measure E}
    [IsProbabilityMeasure P]
    (hP : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) l (𝓝 0)) {S : Set ℝ}
    (hS : Dense S) :
    Tendsto (fun i => ∫ ω, n i * thresholdDist f (R.limitLaw ha (n i) (x i) ω)
        (initialMeasure (Fin (n i) → E) E ω) ^ 2 ∂R.jointLaw ha (n i) (x i)) l (𝓝 0) ↔
      ∀ t ∈ S, Tendsto (fun i => R.featureLoss (thresholdFeature f t) (n i) (x i)) l (𝓝 0) := by
  rw [R.tendsto_limitDist_iff_uniform ha hf hn]
  refine ⟨fun h t _ => ?_, fun h ε hε => R.uniform_loss_of_dense ha hf hP hS h hε⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (R.featureLoss_threshold_nonneg ha _ _ hf t)]
  linarith [hi t]

end CovarianceLoss.GaussianInterval.HarmonicRule
