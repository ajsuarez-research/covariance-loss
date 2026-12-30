import CovarianceLoss.GaussianInterval.ExitCoupling
import CovarianceLoss.GaussianInterval.VariationBounds
import CovarianceLoss.Intervention.RefiningPartition
import CovarianceLoss.LipschitzUpper






















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology

universe u

section Means

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} {K : ℕ → Kernel E E} {a : ℝ}
  {f : E → ℝ}

 
theorem integral_nestedOpinion (ha : 0 < a) (hi : Integrable f Q₀)
    (hK : ∀ i y, Integrable f (K i y)) (n : ℕ) (x : Fin n → E) :
    ∫ y, f y ∂(nestedOpinion Q₀ K a n x) =
      a / (a + n) * ∫ y, f y ∂Q₀ + (a + n)⁻¹ * ∑ i : Fin n, ∫ y, f y ∂(K i (x i)) := by
  have h1 (i : Fin n) : Integrable f (ENNReal.ofReal (a + n)⁻¹ • K i (x i)) :=
    (hK i (x i)).smul_measure ENNReal.ofReal_ne_top
  rw [nestedOpinion_apply, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (integrable_finsetSum_measure.2 fun i _ => h1 i), integral_finsetSum_measure fun i _ => h1 i]
  simp only [integral_smul_measure, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_sum]

variable {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSingletonClass E] [IsProbabilityMeasure Q₀] (𝒜 : RefiningPartition Q₀ J)



theorem integral_rule_sub_polya (ha : 0 < a) (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (n : ℕ) (x : Fin n → E) :
    ∫ y, f y ∂((𝒜.rule ha).opinion n x) - ∫ y, f y ∂((polyaRule Q₀ ha).opinion n x) =
      (a + n)⁻¹ * ∑ i : Fin n, (∫ y, f y ∂(𝒜.kernel i (x i)) - f (x i)) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable f q :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h1 := integral_nestedOpinion (K := 𝒜.kernel) ha (hi Q₀) (fun i y => hi (𝒜.kernel i y)) n x
  have h2 := integral_nestedOpinion (K := fun _ => (Kernel.id : Kernel E E)) ha (hi Q₀)
    (fun _ y => hi (Kernel.id y)) n x
  simp only [Kernel.id_apply, integral_dirac' _ _ hf.stronglyMeasurable] at h2
  have h3 : (polyaRule Q₀ ha).opinion n x =
      nestedOpinion Q₀ (fun _ => (Kernel.id : Kernel E E)) a n x := by
    simp only [polyaRule_opinion, nestedOpinion_apply, Kernel.id_apply]
  change ∫ y, f y ∂(nestedOpinion Q₀ 𝒜.kernel a n x) - _ = _
  rw [h3, h1, h2, sum_sub_distrib]
  ring

omit [MeasurableSingletonClass E] in
 
theorem rule_absolutelyContinuous (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (𝒜.rule ha).opinion n x ≪ Q₀ := by
  rw [𝒜.opinion_eq_withDensity ha]
  exact withDensity_absolutelyContinuous _ _

section Diffuse

variable [NullSingletonClass Q₀]

omit [MeasurableSingletonClass E] in
 
theorem rule_range_eq_zero (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (𝒜.rule ha).opinion n x (Set.range x) = 0 :=
  rule_absolutelyContinuous 𝒜 ha n x ((Set.finite_range x).measure_zero Q₀)



theorem polya_real_range (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    ((polyaRule Q₀ ha).opinion n x).real (Set.range x) = n / (a + n) := by
  have hm := (Set.finite_range x).measurableSet
  have h1 := real_compl_range_polyaRule Q₀ ha x
  have h2 : Q₀.real (Set.range x) = 0 := by
    rw [measureReal_def, (Set.finite_range x).measure_zero, ENNReal.toReal_zero]
  rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm, h2, sub_zero, mul_one] at h1
  have h3 : (0 : ℝ) < a + n := by positivity
  field_simp at h1 ⊢
  linarith



theorem half_tvDist_rule_polya (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    tvDist ((𝒜.rule ha).opinion n x) ((polyaRule Q₀ ha).opinion n x) / 2 = n / (a + n) := by
  have hn : (0 : ℝ) < a + n := by positivity
  refine le_antisymm (half_tvDist_le_of_events _ _ fun A hA => ?_) ?_
  · have h1 := integral_rule_sub_polya 𝒜 ha (measurable_one.indicator hA) (C := 1)
      (fun y => by by_cases hy : y ∈ A <;> simp [hy]) n x
    rw [integral_indicator_one hA, integral_indicator_one hA] at h1
    simp only [integral_indicator_one hA] at h1
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hn), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (inv_pos.2 hn).le
    have h2 (i : Fin n) : |(𝒜.kernel i (x i)).real A - A.indicator (1 : E → ℝ) (x i)| ≤ 1 := by
      have h3 : (0 : ℝ) ≤ (𝒜.kernel i (x i)).real A := measureReal_nonneg
      have h4 : (𝒜.kernel i (x i)).real A ≤ 1 := measureReal_le_one
      by_cases hy : x i ∈ A
      · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]
        exact ⟨by linarith, by linarith⟩
      · rw [Set.indicator_of_notMem hy, sub_zero, abs_of_nonneg h3]
        exact h4
    exact (sum_le_sum fun i _ => h2 i).trans (by simp)
  · have h1 := abs_real_sub_le_half_tvDist ((𝒜.rule ha).opinion n x)
      ((polyaRule Q₀ ha).opinion n x) (Set.finite_range x).measurableSet
    rwa [polya_real_range ha, measureReal_def, rule_range_eq_zero 𝒜 ha, ENNReal.toReal_zero,
      zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1

end Diffuse

end Means

section Metric

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]



theorem abs_integral_sub_le_boundedLipschitz (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : E → ℝ} {k : ℝ≥0} (hb : ∀ x, |f x| ≤ k)
    (hf : LipschitzWith k f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ k * (boundedLipschitz μ ν).toReal := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h1 (x : E) : f x = 0 := abs_nonpos_iff.1 (hb x)
    simp [h1]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast pos_iff_ne_zero.2 hk
  have h1 (x : E) : |(k : ℝ)⁻¹ * f x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hk0), inv_mul_le_iff₀ hk0, mul_one]
    exact hb x
  have h2 : LipschitzWith 1 fun x => (k : ℝ)⁻¹ * f x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk0), inv_mul_le_iff₀ hk0,
      NNReal.coe_one, one_mul, ← Real.dist_eq]
    exact hf.dist_le_mul x y
  have h3 := boundedLipschitz_test μ ν h1 h2
  rw [ENNReal.ofReal_le_iff_le_toReal (boundedLipschitz_ne_top μ ν), integral_const_mul,
    integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk0), inv_mul_le_iff₀ hk0] at h3
  exact h3

variable {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {Q₀ : Measure E} (𝒜 : RefiningPartition Q₀ J)

 
noncomputable def mesh (i : ℕ) : ℝ≥0∞ :=
  ⨆ (y : E) (z : E) (_ : 𝒜.index i y = 𝒜.index i z), edist y z

 
noncomputable def cutMesh (i : ℕ) : ℝ :=
  (min 2 (mesh 𝒜 i)).toReal

omit [BorelSpace E] in
theorem cutMesh_nonneg (i : ℕ) : 0 ≤ cutMesh 𝒜 i :=
  ENNReal.toReal_nonneg

omit [BorelSpace E] in
theorem tendsto_cutMesh (hU : Tendsto (mesh 𝒜) atTop (𝓝 0)) :
    Tendsto (cutMesh 𝒜) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => min 2 (mesh 𝒜 i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
      fun _ => min_le_right _ _
  change Tendsto (fun i => (min 2 (mesh 𝒜 i)).toReal) atTop (𝓝 0)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

omit [BorelSpace E] in
 
theorem abs_sub_le_cutMesh {f : E → ℝ} (hb : ∀ x, |f x| ≤ 1) (hf : LipschitzWith 1 f) {i : ℕ}
    {y z : E} (h : 𝒜.index i y = 𝒜.index i z) : |f y - f z| ≤ cutMesh 𝒜 i := by
  rw [cutMesh, ← ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_left _ _))]
  refine le_min ?_ ?_
  · rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by linarith [hb y, hb z]))
  · have h1 := hf y z
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at h1
    exact h1.trans (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)))

variable [IsProbabilityMeasure Q₀] {a : ℝ}

 
theorem abs_integral_kernel_sub_le {f : E → ℝ} (hb : ∀ x, |f x| ≤ 1) (hf : LipschitzWith 1 f)
    (i : ℕ) (y : E) : |∫ z, f z ∂(𝒜.kernel i y) - f y| ≤ cutMesh 𝒜 i := by
  have hi : Integrable f (𝒜.kernel i y) :=
    .of_bound hf.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ hb)
  have h1 : ∀ᵐ z ∂(𝒜.kernel i y), ‖f z - f y‖ ≤ cutMesh 𝒜 i :=
    (𝒜.ae_kernel i y).mono fun z hz => abs_sub_le_cutMesh 𝒜 hb hf hz
  have h2 := norm_integral_le_of_norm_le_const h1
  rwa [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, mul_one,
    Real.norm_eq_abs] at h2

 
theorem boundedLipschitz_rule_polya_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    boundedLipschitz ((𝒜.rule ha).opinion n x) ((polyaRule Q₀ ha).opinion n x) ≤
      ENNReal.ofReal ((a + n)⁻¹ * ∑ i ∈ range n, cutMesh 𝒜 i) := by
  have hn : (0 : ℝ) < a + n := by positivity
  refine iSup_le fun f => iSup_le fun hb => iSup_le fun hf => ENNReal.ofReal_le_ofReal ?_
  rw [integral_rule_sub_polya 𝒜 ha hf.continuous.measurable hb, abs_mul,
    abs_of_pos (inv_pos.2 hn), ← Fin.sum_univ_eq_sum_range]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => abs_integral_kernel_sub_le 𝒜 hb hf i (x i))) (inv_pos.2 hn).le



theorem tendsto_boundedLipschitz_rule_polya (ha : 0 < a) (hU : Tendsto (mesh 𝒜) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ x : Fin n → E,
      boundedLipschitz ((𝒜.rule ha).opinion n x) ((polyaRule Q₀ ha).opinion n x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, cutMesh 𝒜 i) atTop (𝓝 0) :=
    (tendsto_cutMesh 𝒜 hU).cesaro
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ range n, cutMesh 𝒜 i)) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine iSup_le fun x => (boundedLipschitz_rule_polya_le 𝒜 ha n x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun i _ => cutMesh_nonneg 𝒜 i)))
  exact inv_anti₀ (by exact_mod_cast hn) (by linarith)

 
theorem tendsto_boundedLipschitz_samplePrefix (ha : 0 < a) (hU : Tendsto (mesh 𝒜) atTop (𝓝 0))
    (ω : ℕ → E) : Tendsto (fun n => boundedLipschitz ((𝒜.rule ha).opinion n (samplePrefix n ω))
      ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_boundedLipschitz_rule_polya 𝒜 ha hU) (fun _ => zero_le) fun n =>
      le_iSup (fun x : Fin n → E => boundedLipschitz ((𝒜.rule ha).opinion n x)
        ((polyaRule Q₀ ha).opinion n x)) (samplePrefix n ω)

end Metric

end CovarianceLoss.RefiningStrategies
