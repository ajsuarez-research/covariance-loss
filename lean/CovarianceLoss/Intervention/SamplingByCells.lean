import CovarianceLoss.Intervention.CellVariance






















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

theorem half_tvDist_le_one {E : Type*} [MeasurableSpace E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] : tvDist p q / 2 ≤ 1 := by
  have h := tvDist_le_add (μ := p) (ν := q)
  rw [probReal_univ, probReal_univ] at h
  linarith

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

theorem integrable_cellDensity_right (i : ℕ) (z : E) :
    Integrable (fun y => cellDensity Q₀ (𝒜.index i) z y) Q₀ := by
  have hm : Measurable fun y => cellDensity Q₀ (𝒜.index i) z y :=
    (measurable_cellDensity (𝒜.charges i).measurable).comp measurable_prodMk_left
  refine Integrable.of_bound hm.aestronglyMeasurable (Q₀.real (𝒜.cell i z))⁻¹
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (cellDensity_nonneg _ _), cellDensity_comm]
  exact 𝒜.cellDensity_le i y z



theorem half_tvDist_update_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (i : Fin n) (e : E) :
    tvDist ((𝒜.rule ha).opinion n (Function.update x i e)) ((𝒜.rule ha).opinion n x) / 2 ≤
      (a + n)⁻¹ := by
  have h0 (z : Fin n → E) :
      IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n z y)) := by
    rw [← 𝒜.opinion_eq_withDensity ha]
    infer_instance
  have h1 := 𝒜.integrable_cellDensity_right i (x i)
  have h2 := 𝒜.integrable_cellDensity_right i e
  have h3 (y : E) : |𝒜.density a n (Function.update x i e) y - 𝒜.density a n x y| ≤
      (a + n)⁻¹ * (cellDensity Q₀ (𝒜.index i) (x i) y + cellDensity Q₀ (𝒜.index i) e y) := by
    have h4 := 𝒜.density_sub_update_le ha n x i e y
    have h5 := 𝒜.density_sub_update_le ha n (Function.update x i e) i (x i) y
    rw [Function.update_idem, Function.update_eq_self, Function.update_self] at h5
    have h6 : 0 ≤ (a + n)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y :=
      mul_nonneg (by positivity) (cellDensity_nonneg _ _)
    have h7 : 0 ≤ (a + n)⁻¹ * cellDensity Q₀ (𝒜.index i) e y :=
      mul_nonneg (by positivity) (cellDensity_nonneg _ _)
    rw [mul_add, abs_le]
    constructor <;> linarith
  rw [𝒜.opinion_eq_withDensity ha, 𝒜.opinion_eq_withDensity ha, tvDist_withDensity_eq
    (𝒜.measurable_density_right n _) (𝒜.measurable_density_right n x)
      (fun y => (𝒜.density_pos ha n _ y).le) fun y => (𝒜.density_pos ha n x y).le]
  have h8 := integral_mono ((𝒜.integrable_density ha n (Function.update x i e)).sub
    (𝒜.integrable_density ha n x)).abs ((h1.add h2).const_mul (a + n : ℝ)⁻¹) h3
  rw [integral_const_mul, integral_add' h1 h2, 𝒜.integral_cellDensity_right,
    𝒜.integral_cellDensity_right] at h8
  refine (div_le_div_of_nonneg_right h8 zero_le_two).trans_eq (by ring)

 
theorem hasBoundedDifferences_half_tvDist (ha : 0 < a) (n : ℕ) (q : Measure E)
    [IsProbabilityMeasure q] :
    HasBoundedDifferences (fun x => tvDist ((𝒜.rule ha).opinion n x) q / 2) fun _ =>
      (a + n)⁻¹ := fun x i e => by
  have h1 := 𝒜.half_tvDist_update_le ha n x i e
  have h2 := tvDist_triangle ((𝒜.rule ha).opinion n (Function.update x i e))
    ((𝒜.rule ha).opinion n x) q
  have h3 := tvDist_triangle ((𝒜.rule ha).opinion n x)
    ((𝒜.rule ha).opinion n (Function.update x i e)) q
  rw [tvDist_comm ((𝒜.rule ha).opinion n x)
    ((𝒜.rule ha).opinion n (Function.update x i e))] at h3
  beta_reduce
  rw [abs_le]
  constructor <;> linarith

variable {q : Measure E} [IsProbabilityMeasure q]

theorem half_tvDist_opinion_eq (ha : 0 < a) (hq : q ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    tvDist ((𝒜.rule ha).opinion n x) q / 2 =
      (∫ y, |𝒜.density a n x y - (q.rnDeriv Q₀ y).toReal| ∂Q₀) / 2 := by
  have h1 : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n x y)) := by
    rw [← 𝒜.opinion_eq_withDensity ha]
    infer_instance
  have h2 := withDensity_rnDeriv_toReal hq
  have h3 : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (q.rnDeriv Q₀ y).toReal) := by rwa [h2]
  have h4 := tvDist_withDensity_eq (ν := Q₀) (𝒜.measurable_density_right (a := a) n x)
    (Measure.measurable_rnDeriv q Q₀).ennreal_toReal (fun y => (𝒜.density_pos ha n x y).le)
      fun y => ENNReal.toReal_nonneg
  rw [h2, ← 𝒜.opinion_eq_withDensity ha] at h4
  rw [h4]

theorem measurable_half_tvDist (ha : 0 < a) (hq : q ≪ Q₀) (n : ℕ) :
    Measurable fun x => tvDist ((𝒜.rule ha).opinion n x) q / 2 := by
  have h1 : Measurable fun p : (Fin n → E) × E =>
      𝒜.density a n p.1 p.2 - (q.rnDeriv Q₀ p.2).toReal :=
    (𝒜.measurable_density n).sub
      ((Measure.measurable_rnDeriv q Q₀).ennreal_toReal.comp measurable_snd)
  have h2 : Measurable fun p : (Fin n → E) × E =>
      |𝒜.density a n p.1 p.2 - (q.rnDeriv Q₀ p.2).toReal| := h1.norm
  simp_rw [𝒜.half_tvDist_opinion_eq ha hq]
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := Q₀)).measurable.div_const 2

variable (P : Measure E) [IsProbabilityMeasure P]



theorem measure_half_tvDist_sub_ge_le (ha : 0 < a) (hq : q ≪ Q₀) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ε ≤ tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) q / 2 -
          ∫ ω', tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω')) q / 2
            ∂(Measure.infinitePi fun _ : ℕ => P)} ≤
      Real.exp (-(2 * ε ^ 2 * (a + n) ^ 2 / n)) := by
  have h1 := measure_ge_le_of_boundedDifferences P (𝒜.measurable_half_tvDist ha hq n) (C := 1)
    (fun x => by
      rw [abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
      exact half_tvDist_le_one _ _) (𝒜.hasBoundedDifferences_half_tvDist ha n q) hε
  refine h1.trans_eq (congrArg Real.exp ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, neg_div,
    ← div_eq_mul_inv, div_div_eq_mul_div]



theorem ae_tendsto_half_tvDist (ha : 0 < a) {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ n, q n ≪ Q₀)
    (hm : Tendsto (fun n => ∫ ω, tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) (q n) / 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) (q n) / 2) atTop (𝓝 0) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have h1 (ε : ℝ) (hε : 0 < ε) (n : ℕ) : μ {ω | ε ≤
      tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) (q n) / 2 -
        ∫ ω', tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω')) (q n) / 2 ∂μ} ≤
          ENNReal.ofReal (Real.exp (n * (-(2 * ε ^ 2)))) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((𝒜.measure_half_tvDist_sub_ge_le P ha (hq n) n hε.le).trans
      (Real.exp_le_exp.2 ?_))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_neg, neg_le_neg_iff, le_div_iff₀ hn0]
    have h2 : (n : ℝ) * n ≤ (a + n) ^ 2 := by nlinarith
    calc (n : ℝ) * (2 * ε ^ 2) * n = 2 * ε ^ 2 * (n * n) := by ring
      _ ≤ 2 * ε ^ 2 * (a + n) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h2 (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) (q n) / 2 -
        ∫ ω', tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω')) (q n) / 2 ∂μ < ε := by
    have h3 : Summable fun n : ℕ => Real.exp (n * (-(2 * ε ^ 2))) :=
      Real.summable_exp_nat_mul_iff.2 (by nlinarith [sq_pos_of_pos hε])
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top h3.tsum_ofReal_ne_top
      (tsum_le_tsum (h1 ε hε)))] with ω hω
    exact hω.mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 fun m : ℕ => h2 (1 / ((m : ℝ) + 1)) (by positivity)] with ω hω
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg tvDist_nonneg zero_le_two), fun b hb => ?_⟩
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (half_pos hb)
  filter_upwards [hω m, hm.eventually_lt_const (half_pos hb)] with n h3 h4
  linarith

theorem integrable_half_tvDist (ha : 0 < a) (hq : q ≪ Q₀) (n : ℕ) :
    Integrable (fun ω : ℕ → E => tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) q / 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
  Integrable.of_bound ((𝒜.measurable_half_tvDist ha hq n).comp
    (measurable_samplePrefix n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
      exact half_tvDist_le_one _ _)

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] in
theorem meanOpinion_absolutelyContinuous (n : ℕ) : 𝒜.meanOpinion P a n ≪ Q₀ :=
  withDensity_absolutelyContinuous _ _

 
theorem meanOpinion_real_eq (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    (𝒜.meanOpinion P a n).real S = a / (a + n) * Q₀.real S +
      (a + n)⁻¹ * ∑ i ∈ range n, ∫ e, (𝒜.kernel i e).real S ∂P := by
  have h1 (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i) (Measure.infinitePi fun _ : ℕ => P)
      P := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have h2 (i : ℕ) : Integrable (fun ω : ℕ → E => (𝒜.kernel i (ω i)).real S)
      (Measure.infinitePi fun _ : ℕ => P) :=
    (h1 i).integrable_comp_of_integrable ((memLp_kernel_real (𝒜.kernel i) hS 1).integrable le_rfl)
  rw [← 𝒜.integral_opinion_samplePrefix ha n hS]
  simp_rw [𝒜.rule_opinion_eq ha, nestedOpinion_real_samplePrefix ha]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i _ => h2 i).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun i _ => h2 i]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_))
  have h3 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) (φ := fun ω : ℕ → E => ω i)
    (h1 i).measurable.aemeasurable (f := fun e => (𝒜.kernel i e).real S)
      (measurable_kernel_real (𝒜.kernel i) hS).aestronglyMeasurable
  rw [← h3, (h1 i).map_eq]

end RefiningPartition

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a K : ℝ}

omit [IsProbabilityMeasure Q₀] in
 
theorem compl_meetingCells_subset (hQ : volume ≪ Q₀) (hJ : Monotone J) (n : ℕ) (K : ℝ) :
    ((dyadicGrid hQ hJ).index n ⁻¹' (meetingCells (J n) K : Set ℤ))ᶜ ⊆ (Set.Icc (-K) K)ᶜ :=
  Set.compl_subset_compl.2 fun _ hy => mem_meetingCells_of_mem (J n) hy

omit [IsProbabilityMeasure Q₀] in
 
theorem kernel_compl_meetingCells (hQ : volume ≪ Q₀) (hJ : Monotone J) (i n : ℕ) {x : ℝ}
    (hx : |x| ≤ K - cellWidth J 0) :
    (dyadicGrid hQ hJ).kernel i x
      ((dyadicGrid hQ hJ).index n ⁻¹' (meetingCells (J n) K : Set ℤ))ᶜ = 0 := by
  refine measure_mono_null (compl_meetingCells_subset hQ hJ n K) ?_
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [(dyadicGrid hQ hJ).ae_kernel i x] with z hz
  have h1 := (abs_sub_le_cellWidth hQ hJ i x z hz.symm).trans
    (antitone_cellWidth hJ (Nat.zero_le i))
  have h2 := abs_le.1 hx
  have h3 := abs_le.1 h1
  exact fun h => h ⟨by linarith, by linarith⟩

variable (P : Measure ℝ) [IsProbabilityMeasure P]

 
theorem meanOpinion_compl_meetingCells_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (n : ℕ) (K : ℝ) :
    ((dyadicGrid hQ hJ).meanOpinion P a n).real
        ((dyadicGrid hQ hJ).index n ⁻¹' (meetingCells (J n) K : Set ℤ))ᶜ ≤
      a / (a + n) * Q₀.real (Set.Icc (-K) K)ᶜ + P.real {x | K - cellWidth J 0 < |x|} := by
  have hS := ((dyadicGrid hQ hJ).measurableSet_index n (meetingCells (J n) K : Set ℤ)).compl
  have hT : MeasurableSet {x : ℝ | K - cellWidth J 0 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [(dyadicGrid hQ hJ).meanOpinion_real_eq P ha n hS]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (measureReal_mono (compl_meetingCells_subset hQ hJ n K)) (by positivity)) ?_
  have h1 (i : ℕ) : ∫ e, ((dyadicGrid hQ hJ).kernel i e).real
      ((dyadicGrid hQ hJ).index n ⁻¹' (meetingCells (J n) K : Set ℤ))ᶜ ∂P ≤
        P.real {x | K - cellWidth J 0 < |x|} := by
    rw [← integral_indicator_one hT]
    refine integral_mono ((memLp_kernel_real _ hS 1).integrable le_rfl)
      ((integrable_const (1 : ℝ)).indicator hT) fun e => ?_
    by_cases he : K - cellWidth J 0 < |e|
    · rw [Set.indicator_of_mem (show e ∈ {x : ℝ | K - cellWidth J 0 < |x|} from he)]
      exact measureReal_le_one
    · rw [Set.indicator_of_notMem (show e ∉ {x : ℝ | K - cellWidth J 0 < |x|} from he),
        Measure.real, kernel_compl_meetingCells hQ hJ i n (not_lt.1 he), ENNReal.toReal_zero]
  have h2 : ∑ i ∈ range n, ∫ e, ((dyadicGrid hQ hJ).kernel i e).real
      ((dyadicGrid hQ hJ).index n ⁻¹' (meetingCells (J n) K : Set ℤ))ᶜ ∂P ≤
        n * P.real {x | K - cellWidth J 0 < |x|} := by
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h3 : (0 : ℝ) < a + n := by positivity
  rw [inv_mul_le_iff₀ h3]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)




theorem grid_integral_half_tvDist_mean_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hK : 0 ≤ K) (n : ℕ) :
    ∫ ω, tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω))
        ((dyadicGrid hQ hJ).meanOpinion P a n) / 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      √((2 * K / cellWidth J n + 2) * n) / (a + n) / 2 +
        (a / (a + n) * Q₀.real (Set.Icc (-K) K)ᶜ + P.real {x | K - cellWidth J 0 < |x|}) := by
  refine ((dyadicGrid hQ hJ).integral_half_tvDist_mean_le (P := P) ha n
    (meetingCells (J n) K)).trans (add_le_add ?_ (meanOpinion_compl_meetingCells_le P ha hQ hJ n K))
  have h1 : ((meetingCells (J n) K).card : ℝ) ≤ 2 * K / cellWidth J n + 2 :=
    card_meetingCells_le hK (J n)
  have h2 : (0 : ℝ) < a + n := by positivity
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))) h2.le) zero_le_two

omit [IsProbabilityMeasure Q₀] in
 
theorem sqrt_cells_le (ha : 0 < a) (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) :
    √((2 * K / w + 2) * n) / (a + n) ≤ √((2 * K + 2) / (n * w)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < a + n := by positivity
  have h2 : √((2 * K / w + 2) * n) / (a + n) = √((2 * K / w + 2) * n / (a + n) ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1.le]
  have h3 : 2 * K / w + 2 ≤ (2 * K + 2) / w := by
    rw [add_div]
    exact add_le_add le_rfl ((le_div_iff₀ hw).2 (by linarith))
  rw [h2]
  refine Real.sqrt_le_sqrt ?_
  calc (2 * K / w + 2) * n / (a + n) ^ 2 ≤ (2 * K + 2) / w * n / (n : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h3 hn0.le) (by positivity)
          (pow_le_pow_left₀ hn0.le (by linarith) 2)
    _ = (2 * K + 2) / (n * w) := by field_simp

theorem tendsto_measureReal_tail (s : ℝ) :
    Tendsto (fun K : ℝ => P.real {x | K - s < |x|}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := P))
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h1
  have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).comp
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  rw [ENNReal.toReal_zero] at h2
  exact h2



theorem grid_tendsto_integral_half_tvDist_mean (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop) :
    Tendsto (fun n => ∫ ω, tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω))
      ((dyadicGrid hQ hJ).meanOpinion P a n) / 2 ∂(Measure.infinitePi fun _ : ℕ => P))
        atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun ω => div_nonneg tvDist_nonneg zero_le_two), fun b hb => ?_⟩
  obtain ⟨K, hK0, hK⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_measureReal_tail P (cellWidth J 0)).eventually_lt_const (half_pos hb))).exists
  have h1 : Tendsto (fun n : ℕ => √((2 * K + 2) / (n * cellWidth J n))) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := 2 * K + 2)).div_atTop hw |>.sqrt
    rwa [Real.sqrt_zero] at h2
  have h3 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h4 := (h1.div_const 2).add (h3.mul_const (Q₀.real (Set.Icc (-K) K)ᶜ))
  rw [zero_div, zero_mul, add_zero] at h4
  filter_upwards [h4.eventually_lt_const (half_pos hb), eventually_gt_atTop 0] with n h5 hn
  have h6 := grid_integral_half_tvDist_mean_le P ha hQ hJ hK0 n
  have h7 := sqrt_cells_le ha hK0 hn (cellWidth_pos J n) (cellWidth_le_one J n)
  linarith



theorem grid_tendsto_integral_half_tvDist (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop) (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop)
    (hP : P ≪ volume) :
    Tendsto (fun n => ∫ ω, tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hPQ : P ≪ Q₀ := hP.trans hQ
  have h1 := (grid_tendsto_integral_half_tvDist_mean P ha hQ hJ hw).add
    ((dyadicGrid hQ hJ).tendsto_tvDist_meanOpinion ha hPQ (borel_le_cellFiltration hQ hJ hJ'))
  rw [add_zero] at h1
  refine squeeze_zero (fun n => integral_nonneg fun ω => div_nonneg tvDist_nonneg zero_le_two)
    (fun n => ?_) h1
  have hq := (dyadicGrid hQ hJ).isProbabilityMeasure_meanOpinion (P := P) ha n
  have h2 := (dyadicGrid hQ hJ).integrable_half_tvDist P ha
    ((dyadicGrid hQ hJ).meanOpinion_absolutelyContinuous P (a := a) n) n
  have h3 (ω : ℕ → ℝ) : tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2 ≤
      tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω))
        ((dyadicGrid hQ hJ).meanOpinion P a n) / 2 +
          tvDist ((dyadicGrid hQ hJ).meanOpinion P a n) P / 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (tvDist_triangle _ _ _) zero_le_two
  refine (integral_mono ((dyadicGrid hQ hJ).integrable_half_tvDist P ha hPQ n)
    (h2.add (integrable_const _)) h3).trans_eq ?_
  rw [integral_add' h2 (integrable_const _), integral_const, probReal_univ, one_smul]




theorem refining_grid_tv_consistency_by_cells (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop) (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop)
    (hP : P ≪ volume) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
        atTop (𝓝 0) :=
  (dyadicGrid hQ hJ).ae_tendsto_half_tvDist P ha (q := fun _ => P) (fun _ => hP.trans hQ)
    (grid_tendsto_integral_half_tvDist P ha hQ hJ hJ' hw hP)



theorem refining_grid_tv_near_mean (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω))
        ((dyadicGrid hQ hJ).meanOpinion P a n) / 2) atTop (𝓝 0) := by
  have h (n : ℕ) := (dyadicGrid hQ hJ).isProbabilityMeasure_meanOpinion (P := P) ha n
  exact (dyadicGrid hQ hJ).ae_tendsto_half_tvDist P ha
    (fun n => (dyadicGrid hQ hJ).meanOpinion_absolutelyContinuous P n)
    (grid_tendsto_integral_half_tvDist_mean P ha hQ hJ hw)

end Grid

end CovarianceLoss.Intervention
