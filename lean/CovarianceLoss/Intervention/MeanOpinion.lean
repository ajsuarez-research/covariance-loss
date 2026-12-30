import CovarianceLoss.Intervention.SamplingConsistency
import CovarianceLoss.Intervention.TerminalIdentification















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Variation

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {f g : E → ℝ}

 
theorem tvDist_withDensity_eq (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ y, 0 ≤ f y)
    (hg0 : ∀ y, 0 ≤ g y) [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (g y))] :
    tvDist (ν.withDensity fun y => ENNReal.ofReal (f y))
      (ν.withDensity fun y => ENNReal.ofReal (g y)) = ∫ y, |f y - g y| ∂ν := by
  have hfi : Integrable f ν := integrable_of_withDensity hf hf0
  have hgi : Integrable g ν := integrable_of_withDensity hg hg0
  set s : Set E := {y | f y ≤ g y} with hs
  have hsm : MeasurableSet s := measurableSet_le hf hg
  have h : IsHahnDecomposition (ν.withDensity fun y => ENNReal.ofReal (f y))
      (ν.withDensity fun y => ENNReal.ofReal (g y)) s := by
    refine ⟨hsm, ?_, ?_⟩
    · rw [restrict_withDensity hsm, restrict_withDensity hsm]
      exact withDensity_mono (ae_restrict_of_forall_mem hsm fun y hy => ENNReal.ofReal_le_ofReal hy)
    · rw [restrict_withDensity hsm.compl, restrict_withDensity hsm.compl]
      exact withDensity_mono (ae_restrict_of_forall_mem hsm.compl fun y hy =>
        ENNReal.ofReal_le_ofReal (not_le.1 hy).le)
  have h1 : ∫ y in s, |f y - g y| ∂ν = ∫ y in s, g y ∂ν - ∫ y in s, f y ∂ν := by
    rw [← integral_sub hgi.integrableOn hfi.integrableOn]
    refine setIntegral_congr_fun hsm fun y hy => ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy)]
  have h2 : ∫ y in sᶜ, |f y - g y| ∂ν = ∫ y in sᶜ, f y ∂ν - ∫ y in sᶜ, g y ∂ν := by
    rw [← integral_sub hfi.integrableOn hgi.integrableOn]
    refine setIntegral_congr_fun hsm.compl fun y hy => ?_
    rw [abs_of_nonneg (sub_nonneg.2 (not_le.1 hy).le)]
  rw [h.tvDist_eq, withDensity_real_apply hg0 hgi hsm, withDensity_real_apply hf0 hfi hsm,
    withDensity_real_apply hf0 hfi hsm.compl, withDensity_real_apply hg0 hgi hsm.compl, ← h1,
    ← h2]
  exact integral_add_compl hsm (hfi.sub hgi).abs

 
theorem integral_abs_eq_eLpNorm (hf : Integrable f ν) :
    ∫ y, |f y| ∂ν = (eLpNorm f 1 ν).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  rfl

theorem withDensity_rnDeriv_toReal {P : Measure E} [IsFiniteMeasure P] [SigmaFinite ν]
    (hP : P ≪ ν) : (ν.withDensity fun y => ENNReal.ofReal (P.rnDeriv ν y).toReal) = P := by
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq P ν hP]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P ν] with y hy
  exact ENNReal.ofReal_toReal hy.ne

end Variation

namespace RefiningPartition

variable {E : Type u} [m₀ : MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ} {P : Measure E}

 
noncomputable def meanOpinion (P : Measure E) (a : ℝ) (n : ℕ) : Measure E :=
  Q₀.withDensity fun y => ENNReal.ofReal (𝒜.meanDensity P a n y)

omit [IsProbabilityMeasure Q₀] in
theorem meanDensity_nonneg (ha : 0 < a) (n : ℕ) (y : E) : 0 ≤ 𝒜.meanDensity P a n y :=
  add_nonneg (by positivity)
    (div_nonneg (sum_nonneg fun i _ => 𝒜.cellRatio_nonneg P i y) (by positivity))

omit [IsProbabilityMeasure Q₀] in
theorem measurable_meanDensity (n : ℕ) : Measurable (𝒜.meanDensity P a n) := by
  have h1 (i : ℕ) : Measurable (𝒜.cellRatio P i) :=
    ((𝒜.stronglyMeasurable_cellRatio P i).mono (𝒜.cellFiltration.le i)).measurable
  have h2 : Measurable fun y => (∑ i ∈ range n, 𝒜.cellRatio P i y) / (a + n) :=
    (Finset.measurable_fun_sum (range n) fun i _ => h1 i).div_const _
  exact h2.const_add _

 
theorem meanDensity_eq_condExp [IsProbabilityMeasure P] (hP : P ≪ Q₀) (n : ℕ) :
    𝒜.meanDensity P a n =ᵐ[Q₀] fun y => (a + n)⁻¹ * (a + ∑ i ∈ range n,
      (Q₀[fun z => (P.rnDeriv Q₀ z).toReal | 𝒜.cellFiltration i]) y) := by
  filter_upwards [ae_all_iff.2 fun i => 𝒜.cellRatio_eq_condExp hP i] with y hy
  simp_rw [meanDensity, hy]
  ring

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_density_samplePrefix (n : ℕ) (y : E) :
    ∫ ω, 𝒜.density a n (samplePrefix n ω) y ∂(Measure.infinitePi fun _ : ℕ => P) =
      𝒜.meanDensity P a n y := by
  have hm (i : ℕ) := 𝒜.measurable_cellDensity_left i y
  have hb (i : ℕ) (e : E) : ‖cellDensity Q₀ (𝒜.index i) e y‖ ≤ (Q₀.real (𝒜.cell i y))⁻¹ := by
    rw [Real.norm_of_nonneg (cellDensity_nonneg _ _)]
    exact 𝒜.cellDensity_le i e y
  have hi (i : ℕ) : Integrable (fun ω : ℕ → E => cellDensity Q₀ (𝒜.index i) (ω i) y)
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound ((hm i).comp (measurable_pi_apply i)).aestronglyMeasurable _
      (ae_of_all _ fun ω => hb i (ω i))
  have h1 (i : ℕ) : ∫ ω, cellDensity Q₀ (𝒜.index i) (ω i) y
      ∂(Measure.infinitePi fun _ : ℕ => P) = 𝒜.cellRatio P i y := by
    have h2 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) (φ := fun ω : ℕ → E => ω i)
      (measurable_pi_apply i).aemeasurable
      (f := fun e => cellDensity Q₀ (𝒜.index i) e y) (hm i).aestronglyMeasurable
    rw [← h2, show (fun ω : ℕ → E => ω i) = Function.eval i from rfl,
      Measure.infinitePi_map_eval, 𝒜.integral_cellDensity, cellRatio]
  have h3 (ω : ℕ → E) : 𝒜.density a n (samplePrefix n ω) y =
      a / (a + n) + (∑ i ∈ range n, cellDensity Q₀ (𝒜.index i) (ω i) y) / (a + n) := by
    have h : ∑ i : Fin n, cellDensity Q₀ (𝒜.index i) (samplePrefix n ω i) y =
        ∑ i ∈ range n, cellDensity Q₀ (𝒜.index i) (ω i) y :=
      Fin.sum_univ_eq_sum_range (fun i => cellDensity Q₀ (𝒜.index i) (ω i) y) n
    rw [density, h, add_div]
  simp_rw [h3]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i _ => hi i).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_finsetSum _ fun i _ => hi i]
  simp_rw [h1]
  rfl

 
theorem lintegral_opinion_samplePrefix (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    ∫⁻ ω, (𝒜.rule ha).opinion n (samplePrefix n ω) S ∂(Measure.infinitePi fun _ : ℕ => P) =
      𝒜.meanOpinion P a n S := by
  have hm := (𝒜.measurable_density_samplePrefix (a := a) n).ennreal_ofReal
  simp_rw [𝒜.opinion_eq_withDensity ha, withDensity_apply _ hS]
  rw [lintegral_lintegral_swap hm.aemeasurable, meanOpinion, withDensity_apply _ hS]
  refine lintegral_congr fun y => ?_
  have hmy : Measurable fun ω : ℕ → E => 𝒜.density a n (samplePrefix n ω) y :=
    (𝒜.measurable_density_samplePrefix (a := a) n).comp
      (g := fun p : (ℕ → E) × E => 𝒜.density a n (samplePrefix n p.1) p.2)
      (f := fun ω : ℕ → E => (ω, y)) (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun ω : ℕ → E => 𝒜.density a n (samplePrefix n ω) y)
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound hmy.aestronglyMeasurable (Q₀.real (𝒜.cell n y))⁻¹
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (𝒜.density_pos ha n _ y).le]
        exact 𝒜.density_le ha le_rfl _ y)
  rw [← 𝒜.integral_density_samplePrefix (P := P) n y,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (𝒜.density_pos ha n _ y).le)]

theorem isProbabilityMeasure_meanOpinion (ha : 0 < a) (n : ℕ) :
    IsProbabilityMeasure (𝒜.meanOpinion P a n) := by
  constructor
  rw [← 𝒜.lintegral_opinion_samplePrefix ha n MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, mul_one]

 
theorem integral_opinion_samplePrefix (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    ∫ ω, ((𝒜.rule ha).opinion n (samplePrefix n ω)).real S
        ∂(Measure.infinitePi fun _ : ℕ => P) = (𝒜.meanOpinion P a n).real S := by
  have hm : Measurable fun ω : ℕ → E => (𝒜.rule ha).opinion n (samplePrefix n ω) S :=
    (((𝒜.rule ha).opinion n).measurable_coe hS).comp (measurable_samplePrefix n)
  rw [Measure.real, ← 𝒜.lintegral_opinion_samplePrefix ha n hS]
  exact integral_toReal hm.aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)

 

 
theorem tendsto_integral_abs_cellRatio_sub (hP : P ≪ Q₀) (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i) :
    Tendsto (fun i => ∫ y, |𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal| ∂Q₀) atTop (𝓝 0) := by
  have hg : Integrable (fun y => (P.rnDeriv Q₀ y).toReal) Q₀ := Measure.integrable_toReal_rnDeriv
  have h1 := hg.tendsto_eLpNorm_condExp (ℱ := 𝒜.cellFiltration)
    ((Measure.measurable_rnDeriv P Q₀).ennreal_toReal.mono hG le_rfl).stronglyMeasurable
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  refine h2.congr fun i => ?_
  rw [Function.comp_apply, ← integral_abs_eq_eLpNorm (integrable_condExp.sub hg)]
  refine integral_congr_ae ?_
  filter_upwards [𝒜.cellRatio_eq_condExp hP i] with y hy
  rw [Pi.sub_apply, hy]

theorem integrable_cellRatio (hP : P ≪ Q₀) (i : ℕ) : Integrable (𝒜.cellRatio P i) Q₀ :=
  integrable_condExp.congr (𝒜.cellRatio_eq_condExp hP i).symm

 
theorem half_tvDist_meanOpinion_eq (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) :
    tvDist (𝒜.meanOpinion P a n) P / 2 =
      (∫ y, |𝒜.meanDensity P a n y - (P.rnDeriv Q₀ y).toReal| ∂Q₀) / 2 := by
  have h1 := withDensity_rnDeriv_toReal hP
  have h2 : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (P.rnDeriv Q₀ y).toReal) := by rwa [h1]
  have h3 : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.meanDensity P a n y)) :=
    𝒜.isProbabilityMeasure_meanOpinion ha n
  have h4 := tvDist_withDensity_eq (ν := Q₀) (𝒜.measurable_meanDensity (P := P) (a := a) n)
    (Measure.measurable_rnDeriv P Q₀).ennreal_toReal (𝒜.meanDensity_nonneg ha n)
    fun y => ENNReal.toReal_nonneg
  rw [h1] at h4
  rw [meanOpinion, h4]



theorem integral_abs_meanDensity_sub_le (ha : 0 < a) (hP : P ≪ Q₀) (n : ℕ) :
    ∫ y, |𝒜.meanDensity P a n y - (P.rnDeriv Q₀ y).toReal| ∂Q₀ ≤
      a / (a + n) * ∫ y, |1 - (P.rnDeriv Q₀ y).toReal| ∂Q₀ +
        (∑ i ∈ range n, ∫ y, |𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal| ∂Q₀) / (a + n) := by
  have hg : Integrable (fun y => (P.rnDeriv Q₀ y).toReal) Q₀ := Measure.integrable_toReal_rnDeriv
  have hs : (0 : ℝ) < a + n := by positivity
  have h1 : Integrable (fun y => |1 - (P.rnDeriv Q₀ y).toReal|) Q₀ :=
    ((integrable_const (1 : ℝ)).sub hg).abs
  have h2 (i : ℕ) : Integrable (fun y => |𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal|) Q₀ :=
    ((𝒜.integrable_cellRatio hP i).sub hg).abs
  have h3 : Integrable (fun y => (∑ i ∈ range n,
      |𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal|) / (a + n)) Q₀ :=
    (integrable_finsetSum _ fun i _ => h2 i).div_const _
  have h4 (y : E) : 𝒜.meanDensity P a n y - (P.rnDeriv Q₀ y).toReal =
      a / (a + n) * (1 - (P.rnDeriv Q₀ y).toReal) +
        (∑ i ∈ range n, (𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal)) / (a + n) := by
    rw [meanDensity, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  calc ∫ y, |𝒜.meanDensity P a n y - (P.rnDeriv Q₀ y).toReal| ∂Q₀
      ≤ ∫ y, (a / (a + n) * |1 - (P.rnDeriv Q₀ y).toReal| +
          (∑ i ∈ range n, |𝒜.cellRatio P i y - (P.rnDeriv Q₀ y).toReal|) / (a + n)) ∂Q₀ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
          ((h1.const_mul _).add h3) (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [h4]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · rw [abs_div, abs_of_pos hs]
          exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hs.le
    _ = _ := by
        rw [integral_add (h1.const_mul _) h3, integral_const_mul, integral_div,
          integral_finsetSum _ fun i _ => h2 i]

 
theorem tendsto_tvDist_meanOpinion (ha : 0 < a) (hP : P ≪ Q₀)
    (hG : m₀ ≤ ⨆ i, 𝒜.cellFiltration i) :
    Tendsto (fun n => tvDist (𝒜.meanOpinion P a n) P / 2) atTop (𝓝 0) := by
  simp_rw [𝒜.half_tvDist_meanOpinion_eq ha hP]
  have h1 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h2 := (h1.mul_const (∫ y, |1 - (P.rnDeriv Q₀ y).toReal| ∂Q₀)).add
    (tendsto_sum_div_of_tendsto a (𝒜.tendsto_integral_abs_cellRatio_sub hP hG))
  rw [zero_mul, zero_add] at h2
  have h3 := (squeeze_zero (fun n => integral_nonneg fun y => abs_nonneg _)
    (fun n => 𝒜.integral_abs_meanDensity_sub_le ha hP n) h2).div_const 2
  rwa [zero_div] at h3

end RefiningPartition

end CovarianceLoss.Intervention
