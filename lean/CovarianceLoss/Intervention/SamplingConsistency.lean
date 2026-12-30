import CovarianceLoss.Intervention.BoundedDifferences
import CovarianceLoss.Intervention.GridDichotomy
import CovarianceLoss.Intervention.WeightedSum















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

namespace RefiningPartition

variable {E : Type u} [m₀ : MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ} {P : Measure E}

 
noncomputable def shortfall (P : Measure E) (a : ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  ∫ y, max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0 ∂Q₀

 
theorem integral_cellDensity_right (i : ℕ) (z : E) :
    ∫ y, cellDensity Q₀ (𝒜.index i) z y ∂Q₀ = 1 := by
  have h := 𝒜.integral_cellDensity Q₀ i z
  rw [div_self (𝒜.cell_real_pos i z).ne'] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun y => cellDensity_comm z y)

omit [IsProbabilityMeasure Q₀] in
theorem measurable_shortfall_integrand (P : Measure E) (a : ℝ) (n : ℕ) :
    Measurable fun p : (Fin n → E) × E =>
      max ((P.rnDeriv Q₀ p.2).toReal - 𝒜.density a n p.1 p.2) 0 :=
  (((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.comp measurable_snd).sub
    (𝒜.measurable_density n)).max measurable_const

omit [IsProbabilityMeasure Q₀] in
theorem measurable_shortfall_integrand_right (P : Measure E) (a : ℝ) (n : ℕ) (x : Fin n → E) :
    Measurable fun y => max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0 :=
  (𝒜.measurable_shortfall_integrand P a n).comp
    (g := fun p : (Fin n → E) × E => max ((P.rnDeriv Q₀ p.2).toReal - 𝒜.density a n p.1 p.2) 0)
    (f := fun y => (x, y)) measurable_prodMk_left

theorem measurable_shortfall (n : ℕ) : Measurable (𝒜.shortfall P a n) :=
  ((𝒜.measurable_shortfall_integrand P a n).stronglyMeasurable.integral_prod_right').measurable

omit [IsProbabilityMeasure Q₀] in
theorem shortfall_integrand_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0 ≤ (P.rnDeriv Q₀ y).toReal :=
  max_le (sub_le_self _ (𝒜.density_pos ha n x y).le) ENNReal.toReal_nonneg

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure Q₀] in
theorem integrable_shortfall_integrand (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    Integrable (fun y => max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0) Q₀ :=
  Measure.integrable_toReal_rnDeriv.mono'
    (𝒜.measurable_shortfall_integrand_right P a n x).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact 𝒜.shortfall_integrand_le ha n x y)

theorem abs_shortfall_le (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    |𝒜.shortfall P a n x| ≤ 1 := by
  rw [shortfall, abs_of_nonneg (integral_nonneg fun y => le_max_right _ _)]
  refine (integral_mono (𝒜.integrable_shortfall_integrand ha n x)
    Measure.integrable_toReal_rnDeriv fun y => 𝒜.shortfall_integrand_le ha n x y).trans_eq ?_
  rw [Measure.integral_toReal_rnDeriv hP, probReal_univ]

 
theorem half_tvDist_opinion_le (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    tvDist ((𝒜.rule ha).opinion n x) P / 2 ≤ 𝒜.shortfall P a n x := by
  have hPd : Q₀.withDensity (P.rnDeriv Q₀) = P := Measure.withDensity_rnDeriv_eq P Q₀ hP
  have hk : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n x y)) := by
    rw [← 𝒜.opinion_eq_withDensity ha]
    infer_instance
  have hp : IsProbabilityMeasure (Q₀.withDensity (P.rnDeriv Q₀)) := by rwa [hPd]
  have hm : Measurable fun y => ENNReal.ofReal (𝒜.density a n x y) :=
    ((𝒜.measurable_density (a := a) n).comp measurable_prodMk_left).ennreal_ofReal
  have h1 := half_tvDist_withDensity_le (μ := Q₀) (g := P.rnDeriv Q₀) hm
  rw [hPd, ← 𝒜.opinion_eq_withDensity ha] at h1
  refine h1.trans_eq ?_
  rw [shortfall, integral_eq_lintegral_of_nonneg_ae
    (f := fun y => max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0)
    (ae_of_all _ fun y => le_max_right _ _)
    (𝒜.measurable_shortfall_integrand_right P a n x).aestronglyMeasurable]
  refine congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_lt_top P Q₀] with y hy
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
    ENNReal.ofReal_sub _ (𝒜.density_pos ha n x y).le, ENNReal.ofReal_toReal hy.ne]

omit [IsProbabilityMeasure Q₀] in
 
theorem density_sub_update_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (i : Fin n) (e y : E) :
    𝒜.density a n x y - 𝒜.density a n (Function.update x i e) y ≤
      (a + n)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y := by
  have h1 : ∑ j : Fin n, cellDensity Q₀ (𝒜.index j) (x j) y -
      ∑ j : Fin n, cellDensity Q₀ (𝒜.index j) (Function.update x i e j) y =
        cellDensity Q₀ (𝒜.index i) (x i) y - cellDensity Q₀ (𝒜.index i) e y := by
    rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by
      rw [Function.update_of_ne hj, sub_self]) fun h => absurd (mem_univ i) h,
      Function.update_self]
  have h2 : (0 : ℝ) < a + n := by positivity
  rw [density, density, ← sub_div, add_sub_add_left_eq_sub, h1, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (cellDensity_nonneg _ _)) (by positivity)

theorem shortfall_update_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (i : Fin n) (e : E) :
    𝒜.shortfall P a n (Function.update x i e) ≤ 𝒜.shortfall P a n x + (a + n)⁻¹ := by
  have hi : Integrable (fun y => (a + n : ℝ)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y) Q₀ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ((measurable_cellDensity (𝒜.charges i).measurable).comp
      measurable_prodMk_left).aestronglyMeasurable (Q₀.real (𝒜.cell i (x i)))⁻¹
        (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (cellDensity_nonneg _ _), cellDensity_comm]
    exact 𝒜.cellDensity_le i y (x i)
  have h1 := 𝒜.integral_cellDensity_right i (x i)
  calc 𝒜.shortfall P a n (Function.update x i e)
      ≤ ∫ y, (max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0 +
          (a + n : ℝ)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y) ∂Q₀ := by
        refine integral_mono (𝒜.integrable_shortfall_integrand ha n _)
          ((𝒜.integrable_shortfall_integrand ha n x).add hi) fun y => ?_
        have h2 := 𝒜.density_sub_update_le ha n x i e y
        have h3 : 0 ≤ (a + n : ℝ)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y :=
          mul_nonneg (by positivity) (cellDensity_nonneg _ _)
        refine max_le ?_ (add_nonneg (le_max_right _ _) h3)
        have h4 := le_max_left ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0
        beta_reduce
        linarith
    _ = 𝒜.shortfall P a n x + (a + n)⁻¹ := by
        rw [integral_add (𝒜.integrable_shortfall_integrand ha n x) hi, integral_const_mul, h1,
          mul_one]
        rfl

 
theorem hasBoundedDifferences_shortfall (ha : 0 < a) (n : ℕ) :
    HasBoundedDifferences (𝒜.shortfall P a n) fun _ => (a + n)⁻¹ := fun x i e => by
  have h1 := 𝒜.shortfall_update_le (P := P) ha n x i e
  have h2 := 𝒜.shortfall_update_le (P := P) ha n (Function.update x i e) i (x i)
  rw [Function.update_idem, Function.update_eq_self] at h2
  rw [abs_le]
  constructor <;> linarith

section Mean

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def meanDensity (P : Measure E) (a : ℝ) (n : ℕ) (y : E) : ℝ :=
  a / (a + n) + (∑ i ∈ range n, 𝒜.cellRatio P i y) / (a + n)

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E] in
theorem tendsto_meanDensity {y : E} {l : ℝ}
    (hl : Tendsto (fun i => 𝒜.cellRatio P i y) atTop (𝓝 l)) :
    Tendsto (fun n => 𝒜.meanDensity P a n y) atTop (𝓝 l) := by
  have h2 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h3 := h2.add (tendsto_sum_div_of_tendsto a hl)
  rw [zero_add] at h3
  exact h3

 
theorem integral_sq_density_sub_le (ha : 0 < a) {y : E} {C : ℝ}
    (hC : ∀ i, 𝒜.cellRatio P i y ≤ C) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C * (n * Q₀.real (𝒜.cell n y))⁻¹ := by
  have hq (i : ℕ) : 0 < Q₀.real (𝒜.cell i y) := 𝒜.cell_real_pos i y
  have hC0 : 0 ≤ C := (𝒜.cellRatio_nonneg P 0 y).trans (hC 0)
  have hm (i : ℕ) : Measurable fun e => cellDensity Q₀ (𝒜.index i) e y :=
    (measurable_cellDensity (𝒜.charges i).measurable).comp (measurable_id.prodMk measurable_const)
  have hi (i : ℕ) : Integrable (fun e => cellDensity Q₀ (𝒜.index i) e y) P :=
    Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ fun e => by
      rw [Real.norm_of_nonneg (cellDensity_nonneg _ _)]
      exact 𝒜.cellDensity_le i e y)
  have hζ (i : ℕ) : Measurable fun e => cellDensity Q₀ (𝒜.index i) e y - 𝒜.cellRatio P i y :=
    (hm i).sub_const _
  have hb (i : ℕ) (e : E) : |cellDensity Q₀ (𝒜.index i) e y - 𝒜.cellRatio P i y| ≤
      (Q₀.real (𝒜.cell i y))⁻¹ := by
    have h2 := 𝒜.cellRatio_le P i y
    rw [abs_le]
    constructor <;> linarith [cellDensity_nonneg (Q₀ := Q₀) (c := 𝒜.index i) e y,
      𝒜.cellDensity_le i e y, 𝒜.cellRatio_nonneg P i y]
  have h0 (i : ℕ) : ∫ e, (cellDensity Q₀ (𝒜.index i) e y - 𝒜.cellRatio P i y) ∂P = 0 := by
    rw [integral_sub (hi i) (integrable_const _), 𝒜.integral_cellDensity, integral_const,
      probReal_univ, one_smul, cellRatio, sub_self]
  have h1 := integral_sq_le_sum (boundedMartingale_sum_next (P := P) hζ hb h0)
    (v := fun i => C * (Q₀.real (𝒜.cell i y))⁻¹) (fun k => (integral_sq_next hζ hb k).trans_le
      ((𝒜.integral_sq_cellDensity_sub_le P k y).trans
        (mul_le_mul_of_nonneg_right (hC k) (inv_nonneg.2 (hq k).le)))) n
  have h2 : ∑ i ∈ range n, C * (Q₀.real (𝒜.cell i y))⁻¹ ≤ n * (C * (Q₀.real (𝒜.cell n y))⁻¹) := by
    refine (sum_le_card_nsmul _ _ (C * (Q₀.real (𝒜.cell n y))⁻¹) fun i hi => ?_).trans_eq
      (by rw [card_range, nsmul_eq_mul])
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (hq n)
      (𝒜.antitone_cell_real y (mem_range.1 hi).le)) hC0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 (ω : ℕ → E) : (𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y) ^ 2 =
      (∑ i ∈ range n, (cellDensity Q₀ (𝒜.index i) (ω i) y - 𝒜.cellRatio P i y)) ^ 2 /
        (a + n) ^ 2 := by
    rw [𝒜.density_samplePrefix, meanDensity, add_sub_cancel_left, div_pow]
  simp only [h3]
  rw [integral_div]
  calc _ ≤ n * (C * (Q₀.real (𝒜.cell n y))⁻¹) / (a + n) ^ 2 :=
        div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
    _ ≤ n * (C * (Q₀.real (𝒜.cell n y))⁻¹) / (n : ℝ) ^ 2 := by
        have h4 := hq n
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hn0.le (by linarith) 2)
    _ = C * (n * Q₀.real (𝒜.cell n y))⁻¹ := by
        rw [mul_inv]
        field_simp

omit [IsProbabilityMeasure Q₀] [StandardBorelSpace E] [Nonempty E] in
theorem measurable_density_samplePrefix (n : ℕ) :
    Measurable fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2 :=
  (𝒜.measurable_density (a := a) n).comp
    (g := fun q : (Fin n → E) × E => 𝒜.density a n q.1 q.2)
    (f := fun p : (ℕ → E) × E => (samplePrefix n p.1, p.2))
    (((measurable_samplePrefix n).comp measurable_fst).prodMk measurable_snd)



theorem tendsto_integral_density_shortfall (ha : 0 < a) {y : E} {l : ℝ}
    (hl : Tendsto (fun i => 𝒜.cellRatio P i y) atTop (𝓝 l))
    (hq : Tendsto (fun n : ℕ => n * Q₀.real (𝒜.cell n y)) atTop atTop) :
    Tendsto (fun n => ∫ ω, max (l - 𝒜.density a n (samplePrefix n ω) y) 0
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  have hC' (i : ℕ) : 𝒜.cellRatio P i y ≤ C := hC ⟨i, rfl⟩
  have h1 : Tendsto (fun n : ℕ => √(C * (n * Q₀.real (𝒜.cell n y))⁻¹) +
      |𝒜.meanDensity P a n y - l|) atTop (𝓝 0) := by
    have h2 := ((tendsto_inv_atTop_zero.comp hq).const_mul C).sqrt
    have h3 := ((𝒜.tendsto_meanDensity (a := a) hl).sub_const l).abs
    rw [mul_zero, Real.sqrt_zero] at h2
    rw [sub_self, abs_zero] at h3
    simpa using h2.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => integral_nonneg fun ω => le_max_right _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm : Measurable fun ω : ℕ → E => 𝒜.density a n (samplePrefix n ω) y :=
    (𝒜.measurable_density_samplePrefix (a := a) n).comp
      (g := fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2)
      (f := fun ω => (ω, y)) (measurable_id.prodMk measurable_const)
  have hL : MemLp (fun ω : ℕ → E => 𝒜.density a n (samplePrefix n ω) y -
      𝒜.meanDensity P a n y) 2 (Measure.infinitePi fun _ : ℕ => P) := by
    refine MemLp.of_bound (hm.sub_const _).aestronglyMeasurable
      ((Q₀.real (𝒜.cell n y))⁻¹ + |𝒜.meanDensity P a n y|) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_pos (𝒜.density_pos ha _ _ _)]
    exact 𝒜.density_le ha le_rfl _ y
  have h2 := (integral_abs_le_sqrt hL).trans
    (Real.sqrt_le_sqrt (𝒜.integral_sq_density_sub_le ha hC' hn))
  have h3 : Integrable (fun ω : ℕ → E => |𝒜.density a n (samplePrefix n ω) y -
      𝒜.meanDensity P a n y| + |𝒜.meanDensity P a n y - l|)
        (Measure.infinitePi fun _ : ℕ => P) :=
    (hL.integrable one_le_two).abs.add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _) h3
    (ae_of_all _ fun ω => ?_)).trans ?_
  · refine max_le ?_ (by positivity)
    have h4 := neg_abs_le (𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y)
    have h5 := neg_abs_le (𝒜.meanDensity P a n y - l)
    linarith
  · rw [integral_add (hL.integrable one_le_two).abs (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact add_le_add h2 le_rfl

 
theorem tendsto_integral_shortfall (ha : 0 < a) (hP : P ≪ Q₀)
    (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i)
    (hq : ∀ᵐ y ∂Q₀, Tendsto (fun n : ℕ => n * Q₀.real (𝒜.cell n y)) atTop atTop) :
    Tendsto (fun n => ∫ ω, 𝒜.shortfall P a n (samplePrefix n ω)
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hm (n : ℕ) : Measurable fun p : (ℕ → E) × E =>
      max ((P.rnDeriv Q₀ p.2).toReal - 𝒜.density a n (samplePrefix n p.1) p.2) 0 :=
    (((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.comp measurable_snd).sub
      (𝒜.measurable_density_samplePrefix n)).max measurable_const
  have hr : Integrable (fun p : (ℕ → E) × E => (P.rnDeriv Q₀ p.2).toReal) (μ.prod Q₀) :=
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q₀)).comp_snd μ
  have hswap (n : ℕ) : ∫ ω, 𝒜.shortfall P a n (samplePrefix n ω) ∂μ =
      ∫ y, ∫ ω, max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y) 0 ∂μ ∂Q₀ := by
    refine integral_integral_swap (f := fun ω y =>
      max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y) 0) ?_
    refine hr.mono' (hm n).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry, Real.norm_of_nonneg (le_max_right _ _)]
    exact 𝒜.shortfall_integrand_le ha n _ _
  simp only [hswap]
  have h1 := tendsto_integral_of_dominated_convergence (μ := Q₀)
    (F := fun n y => ∫ ω, max ((P.rnDeriv Q₀ y).toReal -
      𝒜.density a n (samplePrefix n ω) y) 0 ∂μ) (f := fun _ => 0)
    (fun y => (P.rnDeriv Q₀ y).toReal) (fun n =>
      ((hm n).stronglyMeasurable.integral_prod_left').aestronglyMeasurable)
    Measure.integrable_toReal_rnDeriv (fun n => ae_of_all _ fun y => ?_) (by
      filter_upwards [hq, 𝒜.ae_tendsto_cellRatio hP hG] with y hy hl
      exact 𝒜.tendsto_integral_density_shortfall ha hl hy)
  · rwa [integral_zero] at h1
  · have h2 : 0 ≤ ∫ ω, max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y) 0 ∂μ :=
      integral_nonneg fun ω => le_max_right _ _
    rw [Real.norm_of_nonneg h2]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _) (integrable_const _)
      (ae_of_all _ fun ω => 𝒜.shortfall_integrand_le ha n _ _)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]

 
theorem ae_tendsto_shortfall (ha : 0 < a) (hP : P ≪ Q₀) (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i)
    (hq : ∀ᵐ y ∂Q₀, Tendsto (fun n : ℕ => n * Q₀.real (𝒜.cell n y)) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => 𝒜.shortfall P a n (samplePrefix n ω)) atTop (𝓝 0) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have h1 (ε : ℝ) (hε : 0 < ε) (n : ℕ) : μ {ω | ε ≤ 𝒜.shortfall P a n (samplePrefix n ω) -
      ∫ ω', 𝒜.shortfall P a n (samplePrefix n ω') ∂μ} ≤
        ENNReal.ofReal (Real.exp (n * (-(2 * ε ^ 2)))) := by
    have h2 := measure_ge_le_of_boundedDifferences P (𝒜.measurable_shortfall (P := P) (a := a) n)
      (𝒜.abs_shortfall_le ha hP n) (𝒜.hasBoundedDifferences_shortfall ha n) hε.le
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h2.trans (Real.exp_le_exp.2 ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (n : ℝ) * ((a + n)⁻¹ ^ 2) ≤ (n : ℝ)⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hn0]
      nlinarith
    rw [neg_div, mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc (n : ℝ) * (2 * ε ^ 2) * (n * (a + n)⁻¹ ^ 2) ≤ n * (2 * ε ^ 2) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * ε ^ 2 := by field_simp
  have h2 (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      𝒜.shortfall P a n (samplePrefix n ω) -
        ∫ ω', 𝒜.shortfall P a n (samplePrefix n ω') ∂μ < ε := by
    have h3 : Summable fun n : ℕ => Real.exp (n * (-(2 * ε ^ 2))) :=
      Real.summable_exp_nat_mul_iff.2 (by nlinarith [sq_pos_of_pos hε])
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top h3.tsum_ofReal_ne_top
      (tsum_le_tsum (h1 ε hε)))] with ω hω
    exact hω.mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 fun m : ℕ => h2 (1 / ((m : ℝ) + 1)) (by positivity)] with ω hω
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun y => le_max_right _ _), fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hb)
  filter_upwards [hω m, (𝒜.tendsto_integral_shortfall ha hP hG hq).eventually_lt_const
    (half_pos hb)] with n h3 h4
  linarith




theorem ae_tendsto_tvDist_opinion_of_mass (ha : 0 < a) (hP : P ≪ Q₀)
    (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i)
    (hq : ∀ᵐ y ∂Q₀, Tendsto (fun n : ℕ => n * Q₀.real (𝒜.cell n y)) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0) := by
  filter_upwards [𝒜.ae_tendsto_shortfall ha hP hG hq] with ω hω
  exact squeeze_zero (fun n => div_nonneg tvDist_nonneg zero_le_two)
    (fun n => 𝒜.half_tvDist_opinion_le ha hP n _) hω

end Mean

end RefiningPartition

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

 
theorem ae_tendsto_mul_cell (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop) (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop) :
    ∀ᵐ y ∂Q₀, Tendsto (fun n : ℕ => n * Q₀.real ((dyadicGrid hQ hJ).cell n y)) atTop atTop := by
  filter_upwards [ae_exists_tendsto_width_div hQ hQ' hJ hJ'] with y ⟨l, hl, hy⟩
  refine tendsto_atTop_mono' _ ?_ (hw.const_mul_atTop (inv_pos.2 (by positivity : 0 < 2 * l)))
  filter_upwards [hy.eventually_lt_const (by linarith : l < 2 * l)] with n hn
  have hq := (dyadicGrid hQ hJ).cell_real_pos n y
  rw [div_lt_iff₀ hq] at hn
  rw [inv_mul_le_iff₀ (by positivity)]
  calc (n : ℝ) * cellWidth J n ≤ n * (2 * l * Q₀.real ((dyadicGrid hQ hJ).cell n y)) :=
        mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)
    _ = 2 * l * (n * Q₀.real ((dyadicGrid hQ hJ).cell n y)) := by ring





theorem refining_grid_tv_consistency_of_width (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hJ' : Tendsto J atTop atTop)
    (hw : Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop) (P : Measure ℝ)
    [IsProbabilityMeasure P] (hP : P ≪ volume) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
        atTop (𝓝 0) :=
  (dyadicGrid hQ hJ).ae_tendsto_tvDist_opinion_of_mass ha (hP.trans hQ)
    (borel_le_cellFiltration hQ hJ hJ') (ae_tendsto_mul_cell hQ hQ' hJ hJ' hw)

end CovarianceLoss.Intervention
