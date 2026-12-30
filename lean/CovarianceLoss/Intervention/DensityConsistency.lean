import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.DensityTools
import CovarianceLoss.Intervention.RefiningPartition
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Martingale.Convergence


















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Independent

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] {ζ : ℕ → E → ℝ} {b : ℕ → ℝ}

 
theorem boundedMartingale_sum_next (hζ : ∀ i, Measurable (ζ i)) (hb : ∀ i e, |ζ i e| ≤ b i)
    (h0 : ∀ i, ∫ e, ζ i e ∂P = 0) :
    BoundedMartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun n ω => ∑ i ∈ range n, ζ i (ω i)) b where
  start := ae_of_all _ fun ω => by simp
  adapted k := Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    ((hζ i).comp (measurable_snd.comp
      (measurable_prefix_next (mem_range.mp hi)))).stronglyMeasurable
  bound k := ae_of_all _ fun ω => by
    simp only [sum_range_succ, add_sub_cancel_left]
    exact hb k (ω k)
  centred k := by
    simp only [sum_range_succ, add_sub_cancel_left]
    refine (condExp_prefix_next P (n := k) (g := fun _ e => ζ k e)
      ((hζ k).comp measurable_snd).stronglyMeasurable fun _ e => hb k e).trans
      (ae_of_all _ fun ω => h0 k)

omit [StandardBorelSpace E] [Nonempty E] in
theorem integral_sq_next (hζ : ∀ i, Measurable (ζ i)) (hb : ∀ i e, |ζ i e| ≤ b i) (k : ℕ) :
    ∫ ω, (∑ i ∈ range (k + 1), ζ i (ω i) - ∑ i ∈ range k, ζ i (ω i)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ e, ζ k e ^ 2 ∂P := by
  simp only [sum_range_succ, add_sub_cancel_left]
  have h := integral_prefix_next P (n := k) (g := fun _ e => ζ k e ^ 2) (C := b k ^ 2)
    (((hζ k).comp measurable_snd).pow_const 2).stronglyMeasurable fun _ e => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb k e) 2
  rw [h, integral_const, probReal_univ, one_smul]



theorem ae_tendsto_sum_div {s : ℝ} (hs : 0 < s) {ξ : ℕ → E → ℝ} {c v : ℕ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hc : ∀ i e, |ξ i e| ≤ c i) (h0 : ∀ i, ∫ e, ξ i e ∂P = 0)
    (hv : ∀ i, ∫ e, ξ i e ^ 2 ∂P ≤ v i) (hsum : Summable fun i : ℕ => v i / (s + i + 1) ^ 2) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (∑ i ∈ range n, ξ i (ω i)) / (s + n)) atTop (𝓝 0) := by
  have hp (i : ℕ) : (0 : ℝ) < s + i + 1 := by positivity
  have hζ (i : ℕ) : Measurable fun e => ξ i e / (s + i + 1) := (hξ i).div_const _
  have hb (i : ℕ) (e : E) : |ξ i e / (s + i + 1)| ≤ c i / (s + i + 1) := by
    rw [abs_div, abs_of_pos (hp i)]
    exact div_le_div_of_nonneg_right (hc i e) (hp i).le
  have h1 : BoundedMartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun n ω => ∑ i ∈ range n, ξ i (ω i) / (s + i + 1)) fun i => c i / (s + i + 1) :=
    boundedMartingale_sum_next hζ hb fun i => by rw [integral_div, h0 i, zero_div]
  obtain ⟨T, hT⟩ := exists_limit_of_summable h1 (fun k => (integral_sq_next hζ hb k).trans_le (by
    simp_rw [div_pow]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hv k) (by positivity))) hsum
  filter_upwards [hT] with ω hω
  exact tendsto_div_of_tendsto_sum hs hω

end Independent

namespace RefiningPartition

variable {E : Type u} [m₀ : MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

 
def cellFiltration : Filtration ℕ m₀ where
  seq i := MeasurableSpace.comap (𝒜.index i) inferInstance
  mono' i m him := by
    rintro _ ⟨S, -, rfl⟩
    refine ⟨𝒜.index m '' (𝒜.index i ⁻¹' S), (Set.to_countable _).measurableSet, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [Set.mem_preimage, ← 𝒜.refines him hzy]
      exact hz
    · exact fun hy => ⟨y, hy, rfl⟩
  le' i := (𝒜.charges i).measurable.comap_le

 
noncomputable def cellRatio (P : Measure E) (i : ℕ) (y : E) : ℝ :=
  P.real (𝒜.cell i y) / Q₀.real (𝒜.cell i y)

theorem stronglyMeasurable_cellRatio (P : Measure E) (i : ℕ) :
    StronglyMeasurable[𝒜.cellFiltration i] (𝒜.cellRatio P i) := by
  have h : Measurable fun j => P.real (𝒜.index i ⁻¹' {j}) / Q₀.real (𝒜.index i ⁻¹' {j}) :=
    measurable_of_countable _
  exact h.stronglyMeasurable.comp_measurable (comap_measurable (𝒜.index i))

theorem cellRatio_nonneg (P : Measure E) (i : ℕ) (y : E) : 0 ≤ 𝒜.cellRatio P i y :=
  div_nonneg measureReal_nonneg measureReal_nonneg

variable [IsProbabilityMeasure Q₀] {P : Measure E} [IsProbabilityMeasure P]

 
theorem setLIntegral_cellRatio (i : ℕ) (S : Set J) :
    ∫⁻ y in 𝒜.index i ⁻¹' S, ENNReal.ofReal (𝒜.cellRatio P i y) ∂Q₀ = P (𝒜.index i ⁻¹' S) := by
  have hc := (𝒜.charges i).measurable
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have h1 := setLIntegral_comp_cell (Q₀ := P) hc (fun _ => 1) (𝒜.index i ⁻¹' S)
  rw [setLIntegral_const, one_mul] at h1
  have h2 := setLIntegral_comp_cell (Q₀ := Q₀) hc
    (fun j => ENNReal.ofReal (P.real (𝒜.index i ⁻¹' {j}) / Q₀.real (𝒜.index i ⁻¹' {j})))
    (𝒜.index i ⁻¹' S)
  rw [h1]
  refine Eq.trans h2 (tsum_congr fun j => ?_)
  rw [one_mul, Measure.restrict_apply (hc (measurableSet_singleton j)),
    Measure.restrict_apply (hc (measurableSet_singleton j)), ← Set.preimage_inter]
  by_cases hj : j ∈ S
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hj)]
    rcases Set.eq_empty_or_nonempty (𝒜.index i ⁻¹' {j}) with h3 | ⟨y, hy⟩
    · rw [h3, measure_empty, measure_empty, mul_zero]
    · have hy' : 𝒜.index i y = j := hy
      have h4 : Q₀ (𝒜.index i ⁻¹' {j}) ≠ 0 := hy' ▸ (𝒜.charges i).ne_zero y
      rw [Measure.real, Measure.real, ENNReal.ofReal_div_of_pos
        (ENNReal.toReal_pos h4 (measure_ne_top _ _)), ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.div_mul_cancel h4 (measure_ne_top _ _)]
  · rw [Set.singleton_inter_eq_empty.2 hj, Set.preimage_empty, measure_empty, measure_empty,
      mul_zero]



theorem cellRatio_eq_condExp (hP : P ≪ Q₀) (i : ℕ) :
    𝒜.cellRatio P i =ᵐ[Q₀] Q₀[fun y => (P.rnDeriv Q₀ y).toReal | 𝒜.cellFiltration i] := by
  have hm : StronglyMeasurable (𝒜.cellRatio P i) :=
    (𝒜.stronglyMeasurable_cellRatio P i).mono (𝒜.cellFiltration.le i)
  have h1 (S : Set J) : ∫⁻ y in 𝒜.index i ⁻¹' S, ENNReal.ofReal (𝒜.cellRatio P i y) ∂Q₀ ≠ ∞ := by
    rw [𝒜.setLIntegral_cellRatio]
    exact measure_ne_top _ _
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝒜.cellFiltration.le i)
    Measure.integrable_toReal_rnDeriv ?_ ?_
    (𝒜.stronglyMeasurable_cellRatio P i).aestronglyMeasurable
  · rintro _ ⟨S, -, rfl⟩ -
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (𝒜.cellRatio_nonneg P i))]
    exact (h1 S).lt_top
  · rintro _ ⟨S, -, rfl⟩ -
    rw [Measure.setIntegral_toReal_rnDeriv hP, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (𝒜.cellRatio_nonneg P i)) hm.aestronglyMeasurable, 𝒜.setLIntegral_cellRatio]
    rfl



theorem ae_tendsto_cellRatio (hP : P ≪ Q₀) (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i) :
    ∀ᵐ y ∂Q₀, Tendsto (fun i => 𝒜.cellRatio P i y) atTop (𝓝 (P.rnDeriv Q₀ y).toReal) := by
  have h1 := Integrable.tendsto_ae_condExp (ℱ := 𝒜.cellFiltration)
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q₀))
    ((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.mono hG le_rfl).stronglyMeasurable
  filter_upwards [h1, ae_all_iff.2 (𝒜.cellRatio_eq_condExp hP)] with y hy h2
  exact hy.congr fun i => (h2 i).symm

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] in


theorem density_samplePrefix (n : ℕ) (ω : ℕ → E) (y : E) :
    𝒜.density a n (samplePrefix n ω) y =
      a / (a + n) + (∑ i ∈ range n, 𝒜.cellRatio P i y) / (a + n) +
        (∑ i ∈ range n, (cellDensity Q₀ (𝒜.index i) (ω i) y - 𝒜.cellRatio P i y)) / (a + n) := by
  have h : ∑ i : Fin n, cellDensity Q₀ (𝒜.index i) (samplePrefix n ω i) y =
      ∑ i ∈ range n, cellDensity Q₀ (𝒜.index i) (ω i) y :=
    Fin.sum_univ_eq_sum_range (fun i => cellDensity Q₀ (𝒜.index i) (ω i) y) n
  rw [density, h, sum_sub_distrib]
  ring

variable [StandardBorelSpace E] [Nonempty E]



theorem ae_tendsto_density (ha : 0 < a) {y : E} {l : ℝ}
    (hl : Tendsto (fun i => 𝒜.cellRatio P i y) atTop (𝓝 l))
    (hS : Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => 𝒜.density a n (samplePrefix n ω) y) atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  have hC' (i : ℕ) : 𝒜.cellRatio P i y ≤ C := hC ⟨i, rfl⟩
  have hq (i : ℕ) : 0 < Q₀.real (𝒜.cell i y) := 𝒜.cell_real_pos i y
  have hm (i : ℕ) : Measurable fun e => cellDensity Q₀ (𝒜.index i) e y :=
    (measurable_cellDensity (𝒜.charges i).measurable).comp (measurable_id.prodMk measurable_const)
  have hi (i : ℕ) : Integrable (fun e => cellDensity Q₀ (𝒜.index i) e y) P :=
    Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ fun e => by
      rw [Real.norm_of_nonneg (cellDensity_nonneg _ _)]
      exact 𝒜.cellDensity_le i e y)
  have h1 := ae_tendsto_sum_div (P := P) ha
    (ξ := fun i e => cellDensity Q₀ (𝒜.index i) e y - 𝒜.cellRatio P i y)
    (c := fun i => (Q₀.real (𝒜.cell i y))⁻¹) (v := fun i => C * (Q₀.real (𝒜.cell i y))⁻¹)
    (fun i => (hm i).sub_const _) (fun i e => by
      have h2 : 𝒜.cellRatio P i y ≤ (Q₀.real (𝒜.cell i y))⁻¹ := by
        rw [cellRatio, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 (hq i).le) measureReal_le_one
      rw [abs_le]
      constructor <;> linarith [cellDensity_nonneg (Q₀ := Q₀) (c := 𝒜.index i) e y,
        𝒜.cellDensity_le i e y, 𝒜.cellRatio_nonneg P i y])
    (fun i => by
      rw [integral_sub (hi i) (integrable_const _), 𝒜.integral_cellDensity, integral_const,
        probReal_univ, one_smul, cellRatio, sub_self])
    (fun i => (𝒜.integral_sq_cellDensity_sub_le P i y).trans
      (mul_le_mul_of_nonneg_right (hC' i) (inv_nonneg.2 (hq i).le)))
    ((hS.mul_left C).congr fun i => by rw [mul_inv]; ring)
  filter_upwards [h1] with ω hω
  have h2 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h3 := (h2.add (tendsto_sum_div_of_tendsto a hl)).add hω
  rw [zero_add, add_zero] at h3
  exact h3.congr fun n => (𝒜.density_samplePrefix n ω y).symm





theorem ae_tendsto_tvDist_opinion (ha : 0 < a) (hP : P ≪ Q₀)
    (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i)
    (hS : ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2 :=
    (𝒜.measurable_density (a := a) n).comp
      (g := fun q : (Fin n → E) × E => 𝒜.density a n q.1 q.2)
      (f := fun p : (ℕ → E) × E => (samplePrefix n p.1, p.2))
      (((measurable_samplePrefix n).comp measurable_fst).prodMk measurable_snd)
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᵐ y ∂Q₀,
      Tendsto (fun n => 𝒜.density a n (samplePrefix n ω) y) atTop
        (𝓝 (P.rnDeriv Q₀ y).toReal) := by
    rw [Measure.ae_ae_comm (measurableSet_tendsto_fun hm
      ((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.comp measurable_snd))]
    filter_upwards [hS, 𝒜.ae_tendsto_cellRatio hP hG] with y hy hl
    exact 𝒜.ae_tendsto_density ha hl hy
  filter_upwards [h1] with ω hω
  have hPd : Q₀.withDensity (P.rnDeriv Q₀) = P := Measure.withDensity_rnDeriv_eq P Q₀ hP
  have hk (n : ℕ) : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n (samplePrefix n ω) y)) := by
    rw [← 𝒜.opinion_eq_withDensity ha]
    infer_instance
  have hp : IsProbabilityMeasure (Q₀.withDensity (P.rnDeriv Q₀)) := by rwa [hPd]
  have h2 := tendsto_half_tvDist_withDensity (μ := Q₀)
    (f := fun n y => ENNReal.ofReal (𝒜.density a n (samplePrefix n ω) y)) (g := P.rnDeriv Q₀)
    (fun n => ((hm n).comp (g := fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2)
      (f := fun y => (ω, y)) measurable_prodMk_left).ennreal_ofReal)
    (Measure.measurable_rnDeriv P Q₀) (by
      filter_upwards [hω, Measure.rnDeriv_lt_top P Q₀] with y hy hy1
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp hy
      rwa [ENNReal.ofReal_toReal hy1.ne] at h3)
  rw [hPd] at h2
  simpa only [𝒜.opinion_eq_withDensity ha] using h2

end RefiningPartition

end CovarianceLoss.Intervention
