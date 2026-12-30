import CovarianceLoss.Intervention.SamplingConsistency




















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u



theorem exists_subseq_tendsto_ae_of_integral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {G : ℕ → E → ℝ} (hG : ∀ k, Integrable (G k) μ) (h0 : ∀ k y, 0 ≤ G k y)
    (h : Tendsto (fun k => ∫ y, G k y ∂μ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ y ∂μ, Tendsto (fun k => G (ψ k) y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => eLpNorm (G k - fun _ => 0) 1 μ) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    have h3 : (G k - fun _ => (0 : ℝ)) = G k := funext fun y => sub_zero _
    rw [h3, eLpNorm_one_eq_lintegral_eNorm (hG k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hG k)]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun y => (Real.norm_of_nonneg (h0 k y)).symm))
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae

namespace RefiningPartition

variable {E : Type u} [m₀ : MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ} {P : Measure E}

section Variation

omit [IsProbabilityMeasure Q₀] in
theorem measurable_density_right (n : ℕ) (x : Fin n → E) :
    Measurable fun y => 𝒜.density a n x y :=
  (𝒜.measurable_density (a := a) n).comp
    (g := fun p : (Fin n → E) × E => 𝒜.density a n p.1 p.2)
    (f := fun y => (x, y)) measurable_prodMk_left

theorem lintegral_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    ∫⁻ y, ENNReal.ofReal (𝒜.density a n x y) ∂Q₀ = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← 𝒜.opinion_eq_withDensity ha, measure_univ]

theorem integrable_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    Integrable (fun y => 𝒜.density a n x y) Q₀ := by
  refine ⟨(𝒜.measurable_density_right n x).aestronglyMeasurable, ?_⟩
  have h : 0 ≤ᵐ[Q₀] fun y => 𝒜.density a n x y := ae_of_all _ fun y => (𝒜.density_pos ha n x y).le
  rw [hasFiniteIntegral_iff_ofReal h, 𝒜.lintegral_density ha]
  exact ENNReal.one_lt_top

theorem integral_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    ∫ y, 𝒜.density a n x y ∂Q₀ = 1 := by
  have h : 0 ≤ᵐ[Q₀] fun y => 𝒜.density a n x y := ae_of_all _ fun y => (𝒜.density_pos ha n x y).le
  rw [integral_eq_lintegral_of_nonneg_ae h (𝒜.measurable_density_right n x).aestronglyMeasurable,
    𝒜.lintegral_density ha, ENNReal.toReal_one]

variable [IsProbabilityMeasure P]

theorem integrable_sub_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    Integrable (fun y => (P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) Q₀ :=
  Measure.integrable_toReal_rnDeriv.sub (𝒜.integrable_density ha n x)

theorem integrable_abs_sub_density (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    Integrable (fun y => |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y|) Q₀ :=
  (𝒜.integrable_sub_density ha n x).abs

 
theorem integral_abs_sub_density (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    ∫ y, |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y| ∂Q₀ = 2 * 𝒜.shortfall P a n x := by
  have h1 (y : E) : |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y| =
      2 * max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0 -
        ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) := by
    rcases le_total 0 ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  have h2 : ∫ y, ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) ∂Q₀ = 0 := by
    rw [integral_sub Measure.integrable_toReal_rnDeriv (𝒜.integrable_density ha n x),
      Measure.integral_toReal_rnDeriv hP, probReal_univ, 𝒜.integral_density ha, sub_self]
  have h3 : Integrable (fun y => 2 * max ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y) 0) Q₀ :=
    (𝒜.integrable_shortfall_integrand ha n x).const_mul 2
  simp only [h1]
  rw [integral_sub h3 (𝒜.integrable_sub_density ha n x), h2, sub_zero, integral_const_mul]
  rfl

theorem integral_abs_sub_density_le (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    ∫ y, |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y| ∂Q₀ ≤
      tvDist ((𝒜.rule ha).opinion n x) P := by
  have hrm : Measurable fun y => (P.rnDeriv Q₀ y).toReal :=
    (Measure.measurable_rnDeriv P Q₀).ennreal_toReal
  have hgm : Measurable fun y => 𝒜.density a n x y := 𝒜.measurable_density_right n x
  set f : E → ℝ := fun y => if 𝒜.density a n x y ≤ (P.rnDeriv Q₀ y).toReal then 1 else -1 with hf
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le hgm hrm) measurable_const measurable_const
  have hf1 (y : E) : |f y| ≤ 1 := by
    simp only [hf]
    split_ifs <;> simp
  have h1 := integral_sub_integral_le_tvDist (μ := P) (ν := (𝒜.rule ha).opinion n x) (f := f)
    hfm.aestronglyMeasurable (ae_of_all _ hf1)
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf1)
  have h2 : ∫ y, f y ∂P = ∫ y, (P.rnDeriv Q₀ y).toReal * f y ∂Q₀ := (integral_rnDeriv_smul hP).symm
  have h3 : ∫ y, f y ∂((𝒜.rule ha).opinion n x) = ∫ y, 𝒜.density a n x y * f y ∂Q₀ := by
    rw [𝒜.opinion_eq_withDensity ha, integral_withDensity_eq_integral_toReal_smul
      hgm.ennreal_ofReal (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (𝒜.density_pos ha n x y).le, smul_eq_mul]
  have h4 : Integrable (fun y => (P.rnDeriv Q₀ y).toReal * f y) Q₀ :=
    (integrable_rnDeriv_smul_iff hP).2 hfi
  have h5 : Integrable (fun y => 𝒜.density a n x y * f y) Q₀ :=
    (𝒜.integrable_density ha n x).mono' (hgm.mul hfm).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_of_nonneg (𝒜.density_pos ha n x y).le, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (𝒜.density_pos ha n x y).le (hf1 y))
  rw [h2, h3, ← integral_sub h4 h5] at h1
  rw [tvDist_comm]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans_le h1
  simp only [hf]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [abs_of_neg (sub_neg.2 (not_le.1 h))]
    ring

 
theorem tvDist_opinion_eq (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) (x : Fin n → E) :
    tvDist ((𝒜.rule ha).opinion n x) P =
      ∫ y, |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n x y| ∂Q₀ := by
  refine le_antisymm ?_ (𝒜.integral_abs_sub_density_le ha hP n x)
  rw [𝒜.integral_abs_sub_density ha hP]
  linarith [𝒜.half_tvDist_opinion_le ha hP n x]

end Variation

section Missed

 
def missed (n : ℕ) (y : E) : Set (ℕ → E) :=
  Set.pi (Finset.Ico n (2 * n)) fun i => (𝒜.cell i y)ᶜ

omit [IsProbabilityMeasure Q₀] in
theorem measurableSet_missed (n : ℕ) (y : E) : MeasurableSet (𝒜.missed n y) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun i _ =>
    ((𝒜.charges i).measurableSet_cell _).compl

omit [IsProbabilityMeasure Q₀] in
theorem real_missed [IsProbabilityMeasure P] (n : ℕ) (y : E) :
    (Measure.infinitePi fun _ : ℕ => P).real (𝒜.missed n y) =
      ∏ i ∈ Finset.Ico n (2 * n), (1 - P.real (𝒜.cell i y)) := by
  rw [Measure.real, missed, Measure.infinitePi_pi (t := fun i => (𝒜.cell i y)ᶜ) _ fun i _ =>
    ((𝒜.charges i).measurableSet_cell _).compl, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => probReal_compl_eq_one_sub ((𝒜.charges i).measurableSet_cell _)

omit [IsProbabilityMeasure Q₀] in


theorem density_double_of_missed (ha : 0 < a) {n : ℕ} {y : E} {ω : ℕ → E}
    (h : ω ∈ 𝒜.missed n y) :
    (a + 2 * n) * 𝒜.density a (2 * n) (samplePrefix (2 * n) ω) y =
      (a + n) * 𝒜.density a n (samplePrefix n ω) y := by
  have h1 (m : ℕ) : (a + m) * 𝒜.density a m (samplePrefix m ω) y =
      a + ∑ i ∈ range m, cellDensity Q₀ (𝒜.index i) (ω i) y := by
    have h2 : ∑ i : Fin m, cellDensity Q₀ (𝒜.index i) (samplePrefix m ω i) y =
        ∑ i ∈ range m, cellDensity Q₀ (𝒜.index i) (ω i) y :=
      Fin.sum_univ_eq_sum_range (fun i => cellDensity Q₀ (𝒜.index i) (ω i) y) m
    rw [density, h2, mul_div_cancel₀ _ (by positivity)]
  have h2 := h1 (2 * n)
  push_cast at h2
  rw [h2, h1, ← sum_range_add_sum_Ico _ (by lia : n ≤ 2 * n),
    sum_eq_zero (s := Finset.Ico n (2 * n)) fun i hi => cellDensity_of_ne ?_, add_zero]
  exact fun h3 => h i (Finset.mem_coe.2 hi) h3.symm

omit [IsProbabilityMeasure Q₀] in
 
theorem eventually_le_prod [IsProbabilityMeasure P] (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y, n * P.real (𝒜.cell n y) ≤ c →
      Real.exp (-c) / 2 ≤ ∏ i ∈ Finset.Ico n (2 * n), (1 - P.real (𝒜.cell i y)) := by
  filter_upwards [(Real.tendsto_one_add_div_pow_exp (-c)).eventually_const_lt
    (half_lt_self (Real.exp_pos (-c))), eventually_gt_atTop 0, eventually_ge_atTop ⌈c⌉₊]
    with n hn hn0 hnc y hy
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h2 : c / n ≤ 1 := (div_le_one hn1).2 (Nat.ceil_le.1 hnc)
  have h3 (i : ℕ) (hi : i ∈ Finset.Ico n (2 * n)) : P.real (𝒜.cell i y) ≤ c / n := by
    rw [le_div_iff₀ hn1, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (𝒜.cell_subset (Finset.mem_Ico.1 hi).1 y))
      hn1.le).trans hy
  calc Real.exp (-c) / 2 ≤ (1 + -c / n) ^ n := hn.le
    _ = ∏ _i ∈ Finset.Ico n (2 * n), (1 - c / n) := by
        rw [prod_const, Nat.card_Ico, show 2 * n - n = n by lia, neg_div, ← sub_eq_add_neg]
    _ ≤ _ := prod_le_prod₀ (fun i _ => sub_nonneg.2 h2) fun i hi => sub_le_sub_left (h3 i hi) _

end Missed

section PointError

 
noncomputable def pointError (P : Measure E) (a : ℝ) (n : ℕ) (y : E) : ℝ :=
  ∫ ω, |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y|
    ∂(Measure.infinitePi fun _ : ℕ => P)

omit [IsProbabilityMeasure Q₀] in
theorem pointError_nonneg (n : ℕ) (y : E) : 0 ≤ 𝒜.pointError P a n y :=
  integral_nonneg fun _ => abs_nonneg _

variable [IsProbabilityMeasure P]

theorem integrable_pointError_integrand (ha : 0 < a) (n : ℕ) (y : E) :
    Integrable (fun ω => |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y|)
      (Measure.infinitePi fun _ : ℕ => P) := by
  have hm : Measurable fun ω : ℕ → E => 𝒜.density a n (samplePrefix n ω) y :=
    (𝒜.measurable_density_samplePrefix (a := a) n).comp
      (g := fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2)
      (f := fun ω => (ω, y)) (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound
    (continuous_abs.measurable.comp (measurable_const.sub hm)).aestronglyMeasurable
    ((P.rnDeriv Q₀ y).toReal + (Q₀.real (𝒜.cell n y))⁻¹) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  refine (abs_sub _ _).trans (add_le_add (abs_of_nonneg ENNReal.toReal_nonneg).le ?_)
  rw [abs_of_pos (𝒜.density_pos ha _ _ _)]
  exact 𝒜.density_le ha le_rfl _ y



theorem le_pointError_add (ha : 0 < a) (n : ℕ) (y : E) :
    (∏ i ∈ Finset.Ico n (2 * n), (1 - P.real (𝒜.cell i y))) *
      (n / (a + 2 * n) * (P.rnDeriv Q₀ y).toReal) ≤
        𝒜.pointError P a n y + 𝒜.pointError P a (2 * n) y := by
  have hi (m : ℕ) := 𝒜.integrable_pointError_integrand (P := P) ha m y
  rw [← 𝒜.real_missed, pointError, pointError, ← integral_add (hi n) (hi (2 * n)), ← smul_eq_mul,
    ← integral_indicator_const _ (𝒜.measurableSet_missed n y)]
  refine integral_mono ((integrable_const _).indicator (𝒜.measurableSet_missed n y))
    ((hi n).add (hi _)) fun ω => Set.indicator_apply_le' (fun hω => ?_) fun _ => by positivity
  have h1 := 𝒜.density_double_of_missed ha hω
  have h2 : (0 : ℝ) < a + 2 * n := by positivity
  have h3 := le_abs_self
    ((P.rnDeriv Q₀ y).toReal - 𝒜.density a (2 * n) (samplePrefix (2 * n) ω) y)
  have h4 := neg_abs_le ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y)
  have h5 := abs_nonneg ((P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  beta_reduce
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith

 
theorem integral_pointError (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) :
    Integrable (𝒜.pointError P a n) Q₀ ∧ ∫ y, 𝒜.pointError P a n y ∂Q₀ =
      ∫ ω, tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P
        ∂(Measure.infinitePi fun _ : ℕ => P) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hm : Measurable fun p : (ℕ → E) × E =>
      |(P.rnDeriv Q₀ p.2).toReal - 𝒜.density a n (samplePrefix n p.1) p.2| :=
    continuous_abs.measurable.comp (((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.comp
      measurable_snd).sub (𝒜.measurable_density_samplePrefix n))
  have hi : Integrable (fun p : (ℕ → E) × E =>
      |(P.rnDeriv Q₀ p.2).toReal - 𝒜.density a n (samplePrefix n p.1) p.2|) (μ.prod Q₀) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => 𝒜.integrable_abs_sub_density ha n _, ?_⟩
    simp only [Real.norm_eq_abs, abs_abs, 𝒜.integral_abs_sub_density ha hP]
    refine Integrable.const_mul (Integrable.of_bound ((𝒜.measurable_shortfall n).comp
      (measurable_samplePrefix n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)) 2
    exact 𝒜.abs_shortfall_le ha hP n _
  refine ⟨hi.integral_prod_right, ?_⟩
  simp only [𝒜.tvDist_opinion_eq ha hP]
  exact (integral_integral_swap (f := fun ω y =>
    |(P.rnDeriv Q₀ y).toReal - 𝒜.density a n (samplePrefix n ω) y|) hi).symm



theorem not_tendsto_integral_tvDist (ha : 0 < a) (hP : P ≪ Q₀) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hc : ∀ᵐ y ∂P, ∃ c : ℝ, ∀ᶠ k in atTop, φ k * P.real (𝒜.cell (φ k) y) ≤ c) :
    ¬ Tendsto (fun n => ∫ ω, tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun k => ∫ y, (𝒜.pointError P a (φ k) y + 𝒜.pointError P a (2 * φ k) y) ∂Q₀)
      atTop (𝓝 0) := by
    have h2 := (h.comp hφ).add (h.comp (hφ.const_mul_atTop' (r := 2) (by norm_num)))
    rw [add_zero] at h2
    refine h2.congr fun k => ?_
    rw [integral_add (𝒜.integral_pointError ha hP _).1 (𝒜.integral_pointError ha hP _).1,
      (𝒜.integral_pointError ha hP _).2, (𝒜.integral_pointError ha hP _).2]
    rfl
  obtain ⟨ψ, hψ, h2⟩ := exists_subseq_tendsto_ae_of_integral
    (fun k => (𝒜.integral_pointError ha hP _).1.add (𝒜.integral_pointError ha hP _).1)
    (fun k y => add_nonneg (𝒜.pointError_nonneg _ y) (𝒜.pointError_nonneg _ y)) h1
  have h0 : ∀ᵐ y ∂P, Tendsto (fun k => 𝒜.pointError P a (φ (ψ k)) y +
      𝒜.pointError P a (2 * φ (ψ k)) y) atTop (𝓝 0) := hP.ae_le h2
  have h02 : ∀ᵐ y ∂P, P.rnDeriv Q₀ y < ∞ := hP.ae_le (Measure.rnDeriv_lt_top P Q₀)
  obtain ⟨y, ⟨⟨⟨c, hy⟩, hy2⟩, hy3⟩, hy4⟩ :=
    (((hc.and h0).and (Measure.rnDeriv_pos hP)).and h02).exists
  have hr : 0 < (P.rnDeriv Q₀ y).toReal := ENNReal.toReal_pos hy3.ne' hy4.ne
  have hχ : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.comp hψ.tendsto_atTop
  have h3 : ∀ᶠ k in atTop, Real.exp (-max c 0) / 2 * (3⁻¹ * (P.rnDeriv Q₀ y).toReal) ≤
      𝒜.pointError P a (φ (ψ k)) y + 𝒜.pointError P a (2 * φ (ψ k)) y := by
    filter_upwards [hψ.tendsto_atTop.eventually hy,
      hχ.eventually (𝒜.eventually_le_prod (P := P) (max c 0)),
      hχ.eventually (eventually_ge_atTop ⌈a⌉₊)] with k hk1 hk2 hk3
    have h4 := hk2 y (hk1.trans (le_max_left _ _))
    have h5 : a ≤ φ (ψ k) := Nat.ceil_le.1 hk3
    have h6 : (3 : ℝ)⁻¹ ≤ φ (ψ k) / (a + 2 * φ (ψ k)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    refine le_trans ?_ (𝒜.le_pointError_add ha (φ (ψ k)) y)
    exact mul_le_mul h4 (mul_le_mul_of_nonneg_right h6 hr.le) (by positivity)
      ((div_pos (Real.exp_pos _) two_pos).le.trans h4)
  have h4 := ge_of_tendsto hy2 h3
  have h5 := Real.exp_pos (-max c 0)
  exact absurd h4 (not_le.2 (by positivity))

 
theorem tendsto_integral_tvDist (ha : 0 < a) (hP : P ≪ Q₀)
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have h1 (n : ℕ) (x : Fin n → E) :
      tvDist ((𝒜.rule ha).opinion n x) P = 2 * 𝒜.shortfall P a n x := by
    rw [𝒜.tvDist_opinion_eq ha hP, 𝒜.integral_abs_sub_density ha hP]
  have h2 := tendsto_integral_of_dominated_convergence (μ := Measure.infinitePi fun _ : ℕ => P)
    (F := fun n ω => tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) P) (f := fun _ => 0)
    (fun _ => 2) (fun n => by
      simp only [h1]
      exact (((𝒜.measurable_shortfall n).comp
        (measurable_samplePrefix n)).const_mul 2).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      rw [h1, norm_mul, Real.norm_two, Real.norm_eq_abs]
      linarith [𝒜.abs_shortfall_le ha hP n (samplePrefix n ω)]) (by
      filter_upwards [h] with ω hω
      have h3 := hω.const_mul 2
      rw [mul_zero] at h3
      exact h3.congr fun n => by ring)
  rwa [integral_zero] at h2

end PointError

end RefiningPartition

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

 
theorem exists_bounded_mul_cellWidth
    (hw : ¬ Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop) :
    ∃ (K : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, φ k * cellWidth J (φ k) ≤ K := by
  rw [tendsto_atTop] at hw
  push Not at hw
  obtain ⟨K, hK⟩ := hw
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hK
  exact ⟨K, φ, hφ, fun k => (h k).le⟩



theorem tendsto_mul_cellWidth_of_integral (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hJ' : Tendsto J atTop atTop) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : P ≪ volume)
    (h : Tendsto (fun n => ∫ ω, tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop := by
  by_contra hw
  obtain ⟨K, φ, hφ, hK⟩ := exists_bounded_mul_cellWidth hw
  have hPQ : P ≪ Q₀ := hP.trans hQ
  refine (dyadicGrid hQ hJ).not_tendsto_integral_tvDist ha hPQ hφ.tendsto_atTop ?_ h
  filter_upwards [hPQ.ae_le (ae_exists_tendsto_width_div hQ hQ' hJ hJ'),
    hPQ.ae_le ((dyadicGrid hQ hJ).ae_tendsto_cellRatio hPQ
      (borel_le_cellFiltration hQ hJ hJ'))] with y ⟨l, hl, hy⟩ hy2
  obtain ⟨C, hC⟩ := (hy2.div hy hl.ne').bddAbove_range
  have hC' (i : ℕ) : P.real ((dyadicGrid hQ hJ).cell i y) ≤ C * cellWidth J i := by
    have h1 : (dyadicGrid hQ hJ).cellRatio P i y /
        (cellWidth J i / Q₀.real ((dyadicGrid hQ hJ).cell i y)) ≤ C := hC ⟨i, rfl⟩
    rwa [RefiningPartition.cellRatio,
      div_div_div_cancel_right₀ ((dyadicGrid hQ hJ).cell_real_pos i y).ne',
      div_le_iff₀ (cellWidth_pos J i)] at h1
  have hC0 : 0 ≤ C :=
    nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hC' 0)) (cellWidth_pos J 0)
  refine ⟨C * K, Eventually.of_forall fun k => ?_⟩
  calc (φ k : ℝ) * P.real ((dyadicGrid hQ hJ).cell (φ k) y)
      ≤ φ k * (C * cellWidth J (φ k)) := mul_le_mul_of_nonneg_left (hC' _) (Nat.cast_nonneg _)
    _ = C * (φ k * cellWidth J (φ k)) := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hK k) hC0




theorem refining_grid_tv_consistency_iff (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hJ' : Tendsto J atTop atTop) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : P ≪ volume) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
        atTop (𝓝 0)) ↔ Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop :=
  ⟨fun h => tendsto_mul_cellWidth_of_integral ha hQ hQ' hJ hJ' P hP
    ((dyadicGrid hQ hJ).tendsto_integral_tvDist ha (hP.trans hQ) h),
    fun h => refining_grid_tv_consistency_of_width ha hQ hQ' hJ hJ' h P hP⟩

section BoundedExponents

 
theorem abs_real_sub_le_tvDist {E : Type*} [MeasurableSpace E] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set E} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ tvDist P Q := by
  have h := norm_integral_sub_le_tvDist (P := P) (Q := Q) (g := A.indicator fun _ => (1 : ℝ))
    (stronglyMeasurable_const.indicator hA) (δ := 1) fun y => by
      by_cases hy : y ∈ A <;> simp [hy]
  rwa [integral_indicator_const _ hA, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, mul_one, Real.norm_eq_abs] at h



theorem opinion_real_mul_of_bounded (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J) {b : ℕ}
    (hb : ∀ i, J i ≤ b) (n : ℕ) (x : Fin n → ℝ) {S T : Set ℝ} (hS : S ⊆ dyadicIndex b ⁻¹' {0})
    (hT : T ⊆ dyadicIndex b ⁻¹' {0}) :
    (((dyadicGrid hQ hJ).rule ha).opinion n x).real S * Q₀.real T =
      (((dyadicGrid hQ hJ).rule ha).opinion n x).real T * Q₀.real S := by
  have h0 : dyadicIndex b 0 = 0 := by simp [dyadicIndex]
  have h1 {U : Set ℝ} (hU : U ⊆ dyadicIndex b ⁻¹' {0}) :
      (((dyadicGrid hQ hJ).rule ha).opinion n x).real U =
        (dyadicGrid hQ hJ).density a n x 0 * Q₀.real U := by
    have h2 : U ⊆ (dyadicGrid hQ hJ).cell n 0 := fun y hy =>
      dyadicIndex_eq_of_le (hb n) ((show dyadicIndex b y = 0 from hU hy).trans h0.symm)
    have h3 := congrArg (fun q : Measure ℝ => q.real U)
      ((dyadicGrid hQ hJ).restrict_opinion_cell ha le_rfl x 0)
    beta_reduce at h3
    rw [measureReal_ennreal_smul_apply, Measure.real, Measure.restrict_eq_self _ h2,
      Measure.real, Measure.restrict_eq_self _ h2,
      ENNReal.toReal_ofReal ((dyadicGrid hQ hJ).density_pos ha n x 0).le] at h3
    exact h3
  rw [h1 hS, h1 hT]
  ring




theorem exists_not_tendsto_tvDist_of_bounded (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) {b : ℕ} (hb : ∀ i, J i ≤ b) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧ ∀ ω : ℕ → ℝ,
      ¬ Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
        atTop (𝓝 0) := by
  have hc := chargesCells_dyadicIndex hQ (b + 1)
  set S : Set ℝ := dyadicIndex (b + 1) ⁻¹' {0} with hS
  set T : Set ℝ := dyadicIndex (b + 1) ⁻¹' {1} with hT
  have hSm : MeasurableSet S := hc.measurableSet_cell 0
  have hTm : MeasurableSet T := hc.measurableSet_cell 1
  have hpow : (0 : ℝ) < 2 ^ b := by positivity
  have hS0 : Q₀ S ≠ 0 := by
    have h := hc.ne_zero 0
    rwa [show dyadicIndex (b + 1) 0 = 0 by simp [dyadicIndex]] at h
  have hT0 : Q₀ T ≠ 0 := by
    have h := hc.ne_zero ((2 ^ (b + 1))⁻¹)
    rwa [show dyadicIndex (b + 1) ((2 ^ (b + 1))⁻¹) = 1 by
      rw [dyadicIndex, mul_inv_cancel₀ (by positivity), Int.floor_one]] at h
  have hSb : S ⊆ dyadicIndex b ⁻¹' {0} := fun y hy => by
    have h1 : ⌊(2 : ℝ) ^ (b + 1) * y⌋ = 0 := hy
    rw [Int.floor_eq_zero_iff, Set.mem_Ico, pow_succ] at h1
    change ⌊(2 : ℝ) ^ b * y⌋ = 0
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    constructor <;> linarith [h1.1, h1.2]
  have hTb : T ⊆ dyadicIndex b ⁻¹' {0} := fun y hy => by
    have h1 : ⌊(2 : ℝ) ^ (b + 1) * y⌋ = 1 := hy
    rw [Int.floor_eq_iff, pow_succ] at h1
    push_cast at h1
    change ⌊(2 : ℝ) ^ b * y⌋ = 0
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    constructor <;> linarith [h1.1, h1.2]
  have hP : IsProbabilityMeasure Q₀[|S] := cond_isProbabilityMeasure hS0
  refine ⟨Q₀[|S], hP, cond_absolutelyContinuous.trans hQ', fun ω h => ?_⟩
  have h1 : (Q₀[|S]).real S = 1 := by
    rw [Measure.real, cond_apply_self hS0 (measure_ne_top _ _), ENNReal.toReal_one]
  have h2 : (Q₀[|S]).real T = 0 := by
    have h3 : S ∩ T = ∅ := by
      ext y
      simp only [hS, hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      lia
    rw [Measure.real, cond_apply hSm, h3, measure_empty, mul_zero, ENNReal.toReal_zero]
  have h3 : Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω))
      Q₀[|S]) atTop (𝓝 0) := by
    have h4 := h.const_mul 2
    rw [mul_zero] at h4
    exact h4.congr fun n => by ring
  have h4 {U : Set ℝ} (hU : MeasurableSet U) :
      Tendsto (fun n => (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)).real U) atTop
        (𝓝 ((Q₀[|S]).real U)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => abs_real_sub_le_tvDist _ _ hU) h3
  have h5 := tendsto_nhds_unique ((h4 hSm).mul_const (Q₀.real T))
    (((h4 hTm).mul_const (Q₀.real S)).congr fun n =>
      (opinion_real_mul_of_bounded ha hQ hJ hb n _ hSb hTb).symm)
  rw [h1, h2, one_mul, zero_mul] at h5
  exact (ENNReal.toReal_pos hT0 (measure_ne_top _ _)).ne' h5

end BoundedExponents




theorem refining_grid_tv_consistency_forall_iff (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) :
    (∀ P : Measure ℝ, ∀ _ : IsProbabilityMeasure P, P ≪ volume →
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
          atTop (𝓝 0)) ↔
      Tendsto J atTop atTop ∧ Tendsto (fun n : ℕ => n * cellWidth J n) atTop atTop := by
  refine ⟨fun h => ?_, fun h P _ hP =>
    refining_grid_tv_consistency_of_width ha hQ hQ' hJ h.1 h.2 P hP⟩
  have hJ' : Tendsto J atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hJ fun b => ?_
    by_contra hb
    push Not at hb
    obtain ⟨P, hP, hP', h1⟩ := exists_not_tendsto_tvDist_of_bounded ha hQ hQ' hJ fun i => (hb i).le
    obtain ⟨ω, hω⟩ := (h P hP hP').exists
    exact h1 ω hω
  exact ⟨hJ', (refining_grid_tv_consistency_iff ha hQ hQ' hJ hJ' Q₀ hQ').1 (h Q₀ inferInstance hQ')⟩

end CovarianceLoss.Intervention
