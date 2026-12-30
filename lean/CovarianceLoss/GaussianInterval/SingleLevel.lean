import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.DistinctDraws
import CovarianceLoss.GaussianInterval.ExitConvergence












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

universe u




theorem tendsto_coverage_of_quantiles {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {μ : ∀ n, Measure (𝒳 n)} {ν : ∀ n, 𝒳 n → Measure ℝ} [∀ n x, IsProbabilityMeasure (ν n x)]
    {c θ : ∀ n, 𝒳 n → ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {α l u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1)
    (hL : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x |
      η ≤ |lawQuantile ((ν n x).map fun y => r n * (y - c n x)) (α / 2) - l|}) atTop (𝓝 0))
    (hU : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x |
      η ≤ |lawQuantile ((ν n x).map fun y => r n * (y - c n x)) (1 - α / 2) - u|}) atTop (𝓝 0))
    {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hγ : ∀ s t : ℝ, Tendsto (fun n => μ n {x | r n * (θ n x - c n x) ∈ Icc s t}) atTop
      (𝓝 (γ (Icc s t)))) :
    Tendsto (fun n => μ n {x | θ n x ∈ equalTailed (ν n x) α}) atTop (𝓝 (γ (Icc l u))) := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  refine (tendsto_measure_between hγ hL hU).congr' ?_
  filter_upwards [hr] with n hn
  congr 1
  ext x
  simp only [equalTailed, mem_ofPred_eq, mem_Icc]
  rw [lawQuantile_rescale _ hn _ h1, lawQuantile_rescale _ hn _ h2, mul_le_mul_iff_right₀ hn,
    mul_le_mul_iff_right₀ hn, sub_le_sub_iff_right, sub_le_sub_iff_right]

 
theorem ConvergesInProbability.tendsto_measure_le_abs {E : Type*} [MeasurableSpace E]
    {P : Measure E} {X : ∀ n, (Fin n → E) → ℝ} (h : ConvergesInProbability P X 0) {η : ℝ}
    (hη : 0 < η) : Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | η ≤ |X n (samplePrefix n ω)|}) atTop (𝓝 0) := by
  refine (h (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).congr fun n => ?_
  simp only [sub_zero, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {g : E → ℝ}

 
theorem cellMean_id (hg : Measurable g) : cellMean (Kernel.id : Kernel E E) g = g :=
  funext fun y => by rw [cellMean, Kernel.id_apply, integral_dirac' _ _ hg.stronglyMeasurable]

 
theorem variance_of_sq_eq_one {P : Measure E} [IsProbabilityMeasure P] (hg : Measurable g)
    (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0) : Var[g; P] = 1 := by
  have h1 : (g ^ 2) = fun _ => (1 : ℝ) := funext fun y => hg1 y
  rw [variance_eq_sub (memLp_two_of_abs_le hg (abs_le_one_of_sq_eq_one hg1)), hP, h1,
    integral_const, probReal_univ, one_smul]
  norm_num

 
theorem variance_opinion_of_sq_eq_one (Q : HarmonicRule E a) (hg : Measurable g)
    (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ) (x : Fin n → E) :
    Var[g; Q.opinion n x] = 1 - Q.predictiveMean g n x ^ 2 := by
  have := Q.markov_opinion n
  have hL : MemLp g 2 (Q.opinion n x) :=
    memLp_two_of_abs_le hg (abs_le_one_of_sq_eq_one hg1)
  rw [variance_eq_sub hL]
  congr 1
  have h1 : (g ^ 2) = fun _ => (1 : ℝ) := funext fun y => hg1 y
  rw [h1, integral_const, probReal_univ, one_smul]

variable [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hg : Measurable g) {z : ℝ}

omit [Nonempty E] in
 
theorem urnExitRule_opinion_of_injective {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (urnExitRule Q₀ ha hg z).opinion n x = (polyaRule Q₀ ha).opinion n x :=
  exitRule_opinion_of_injective (polyaRule Q₀ ha) ha.le hg hx

omit [Nonempty E] in
 
theorem abs_sqrt_mul_urnExitRule_sub_le (hg1 : ∀ x, g x ^ 2 = 1) {n : ℕ} {x : Fin n → E}
    (hx : Function.Injective x) :
    |√n * (∫ y, g y ∂((urnExitRule Q₀ ha hg z).opinion n x) - empMean g n x)| ≤
      2 * a * (√n / (a + n)) := by
  have h := abs_sqrt_mul_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hg
    (abs_le_one_of_sq_eq_one hg1) n x
  rw [cellMean_id hg, mul_one] at h
  rw [urnExitRule_opinion_of_injective Q₀ ha hg hx]
  exact h

variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]

omit [Nonempty E] in
 
theorem ae_tendsto_displacement_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n * (∫ y, g y ∂((urnExitRule Q₀ ha hg z).opinion n (samplePrefix n ω)) -
        empMean g n (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_injective_samplePrefix P] with ω hω
  exact squeeze_zero_norm (fun n => abs_sqrt_mul_urnExitRule_sub_le Q₀ ha hg hg1 (hω n))
    (tendsto_const_mul_sqrt_div ha (2 * a))

omit [Nonempty E] in
 
theorem ae_tendsto_predictiveMean_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      (urnExitRule Q₀ ha hg z).predictiveMean g n (samplePrefix n ω)) atTop (𝓝 0) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  filter_upwards [ae_injective_samplePrefix P,
    ae_tendsto_empMean (P := P) hg (integrable_of_abs_le hg hB)] with ω hω hlim
  rw [hP] at hlim
  have h1 : Tendsto (fun n : ℕ => (urnExitRule Q₀ ha hg z).predictiveMean g n (samplePrefix n ω) -
      empMean g n (samplePrefix n ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_add_nat (a := a) (2 * a * 1))
    have h2 := abs_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hg hB n
      (samplePrefix n ω)
    rw [cellMean_id hg] at h2
    rw [predictiveMean, urnExitRule_opinion_of_injective Q₀ ha hg (hω n)]
    exact h2
  simpa using h1.add hlim

omit [Nonempty E] in
 
theorem ae_tendsto_variance_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      Var[g; (urnExitRule Q₀ ha hg z).opinion n (samplePrefix n ω)]) atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_predictiveMean_urnExitRule Q₀ ha hg (z := z) hg1 hP] with ω hω
  simp only [variance_opinion_of_sq_eq_one _ hg hg1]
  simpa using (hω.pow 2).const_sub 1

omit [Nonempty E] in
 
theorem converges_predictiveMean_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0) :
    ConvergesInProbability P ((urnExitRule Q₀ ha hg z).predictiveMean g) 0 := by
  rw [convergesInProbability_iff]
  exact tendstoInMeasure_of_tendsto_ae (fun n =>
    (((urnExitRule Q₀ ha hg z).measurable_predictiveMean hg n).comp
      (measurable_samplePrefix n)).aestronglyMeasurable)
    (ae_tendsto_predictiveMean_urnExitRule Q₀ ha hg hg1 hP)

variable {ν : Measure ℝ}



theorem vanishes_wassersteinTwo_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0)
    (hz : 0 < z) (hν : IsExitLaw z ν) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) n x) ν := by
  intro ε hε
  have h1 := (tendsto_wassersteinTwo_urnExitRule Q₀ ha hg hg1 hz hν).eventually_lt_const hε
  have h2 := tendsto_measure_of_eventually h1 (X := fun n => samplePrefix (E := E) n)
    (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (fun n => (ae_injective_samplePrefix P).mono fun ω hω => hω n)
    fun η hη => (converges_predictiveMean_urnExitRule Q₀ ha hg hg1 hP).tendsto_measure_le_abs hη
  simpa only [not_lt] using h2

omit [IsProbabilityMeasure Q₀] in


theorem tendsto_futureLoss_of_wassersteinTwo (Q : HarmonicRule E a) (ha : 0 < a)
    (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => x ^ 2) ν) {l : Filter (Σ n, Fin n → E)}
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop)
    (hm : Tendsto (fun p : Σ n, Fin n → E => Q.predictiveMean g p.1 p.2) l (𝓝 0))
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (Q.terminalLaw g) p.1 p.2) ν) l (𝓝 0)) :
    Tendsto (fun p : Σ n, Fin n → E => Q.futureLoss g p.1 p.2) l
      (𝓝 (1 - ∫ x, x ^ 2 ∂ν)) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hmk : ∀ n, IsMarkovKernel (Q.terminalLaw g n) := Q.isMarkovKernel_terminalLaw hg
  have hT := Q.terminalBounds ha hg hB
  have h4 := fourth_moment_le_of_terminalBounds hT
  have hν3 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν = ENNReal.ofReal (∫ x, x ^ 2 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun x => sq_nonneg x)).symm
  have hν4 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ∞ := by
    rw [hν3]
    exact ENNReal.ofReal_ne_top
  have h1 := tendsto_lintegral_sq_of_wassersteinTwo hW hν4
  have h2 := (ENNReal.tendsto_toReal hν4).comp h1
  rw [hν3, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg x)] at h2
  have h3 := (tendsto_nat_div_add ha).comp hN
  have h6 := (h3.mul ((hm.pow 2).const_sub 1)).sub h2
  rw [one_mul, zero_pow two_ne_zero, sub_zero] at h6
  refine h6.congr fun p => ?_
  have h7 := (hT p.1 p.2).variance_identity
  rw [variance_opinion_of_sq_eq_one Q hg hg1] at h7
  have h8 := congrArg ENNReal.toReal (lintegral_sq_centredErrorLaw h4 p.1 p.2)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun y => sq_nonneg _), h7] at h8
  simp only [Function.comp_apply]
  rw [h8]
  ring



theorem converges_futureLoss_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0)
    (hz : 0 < z) (hν : IsExitLaw z ν) :
    ConvergesInProbability P ((urnExitRule Q₀ ha hg z).futureLoss g) (1 - ∫ x, x ^ 2 ∂ν) := by
  intro ε hε
  have := hν.isProbabilityMeasure
  have h0 := (urnExitRule Q₀ ha hg z).tendsto_futureLoss_of_wassersteinTwo ha hg hg1
    hν.integrable_sq (tendsto_length _) (tendsto_statistic _)
    (tendsto_wassersteinTwo_urnExitRule Q₀ ha hg hg1 hz hν)
  have h1 : Tendsto (fun p : Σ n, Fin n → E => ENNReal.ofReal
      |(urnExitRule Q₀ ha hg z).futureLoss g p.1 p.2 - (1 - ∫ x, x ^ 2 ∂ν)|)
        (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g)) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (h0.sub_const (1 - ∫ x, x ^ 2 ∂ν)).abs
    simpa using h
  have h2 := tendsto_measure_of_eventually (h1.eventually_lt_const hε)
    (X := fun n => samplePrefix (E := E) n) (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (fun n => (ae_injective_samplePrefix P).mono fun ω hω => hω n)
    fun η hη => (converges_predictiveMean_urnExitRule Q₀ ha hg hg1 hP).tendsto_measure_le_abs hη
  simpa only [not_lt] using h2



theorem tendsto_measure_sub_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0)
    (h s t : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      √n * (∫ y, g y ∂(localTilt P (score P g) n h) -
        ∫ y, y ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x)) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 1 (Icc s t))) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hV := variance_of_sq_eq_one (P := P) hg hg1 hP
  have hid := cellMean_id (E := E) hg
  have hV0 : (0 : ℝ) < Var[g; P] := by rw [hV]; exact one_pos
  have h1 := tendsto_measure_opinion_sub (P := P) ha (isCellKernel_id Q₀) hg hB hV0
    (by rwa [hid]) (by rw [hid]) h (-t) (-s)
  rw [hid, covariance_self hg.aemeasurable, sub_self, zero_div, mul_zero, hV,
    Real.toNNReal_one] at h1
  have h2 := gaussianReal_Icc_div 0 one_pos s t
  rw [Real.sqrt_one, one_mul, one_mul, zero_div, neg_zero, Real.toNNReal_one] at h2
  rw [h2] at h1
  refine h1.congr fun n => measure_congr ?_
  filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hx
  have h3 : ∫ y, y ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x) =
      ∫ y, g y ∂((polyaRule Q₀ ha).opinion n x) := by
    rw [(urnExitRule Q₀ ha hg z).integral_terminalLaw ha hg hB,
      urnExitRule_opinion_of_injective Q₀ ha hg hx]
  change √n * (∫ y, g y ∂((polyaRule Q₀ ha).opinion n x) -
      ∫ y, g y ∂(localTilt P (score P g) n h)) ∈ Icc (-t) (-s) ↔
    √n * (∫ y, g y ∂(localTilt P (score P g) n h) -
      ∫ y, y ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x)) ∈ Icc s t
  rw [h3, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h4, h5⟩
    constructor <;> linarith




theorem tendsto_coverageProb_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hP : ∫ x, g x ∂P = 0) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hν : IsExitLaw (normalQuantile (1 - α / 2)) ν)
    (hatoms : α < ν.real {x | |x| = normalQuantile (1 - α / 2)}) (h : ℝ) :
    Tendsto (fun n => coverageProb P g
      ((urnExitRule Q₀ ha hg (normalQuantile (1 - α / 2))).terminalLaw g) n h α) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  obtain ⟨hmass, hz⟩ := gaussianReal_Icc_normalQuantile hα
  have := hν.isProbabilityMeasure
  have hB := abs_le_one_of_sq_eq_one hg1
  have hV0 : (0 : ℝ) < Var[g; P] := by
    rw [variance_of_sq_eq_one hg hg1 hP]
    exact one_pos
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨⟨hq1, hc1⟩, hq2, hc2⟩ := hν.lawQuantile_outer hz hα hatoms
  have hsamp := fun s t => tendsto_measure_sub_urnExitRule (P := P) Q₀ ha hg
    (z := normalQuantile (1 - α / 2)) hg1 hP h s t
  have hmk : ∀ n, IsMarkovKernel
      ((urnExitRule Q₀ ha hg (normalQuantile (1 - α / 2))).terminalLaw g n) :=
    (urnExitRule Q₀ ha hg _).isMarkovKernel_terminalLaw hg
  have hweak := tendsto_centredErrorLaw_urnExitRule Q₀ ha hg hg1 hz hν
  have hmean := fun η (hη : (0 : ℝ) < η) =>
    (converges_predictiveMean_urnExitRule (P := P) Q₀ ha hg (z := normalQuantile (1 - α / 2)) hg1
      hP).tendsto_localTilt (fun n => (urnExitRule Q₀ ha hg _).measurable_predictiveMean hg n) hg
        hB hV0 h hη
  simp only [sub_zero] at hmean
  have hend {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (lawQuantile ν) p)
      (hq : lawQuantile ν p = q) (η : ℝ) (hη : 0 < η) :
      Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
        η ≤ |lawQuantile (centredErrorLaw
          ((urnExitRule Q₀ ha hg (normalQuantile (1 - α / 2))).terminalLaw g) n x) p - q|}) atTop
        (𝓝 0) := by
    have h3 := tendsto_lawQuantile_of_continuousAt hweak hp hc
    have h4 := (h3.eventually (Metric.ball_mem_nhds _ hη))
    have h5 := tendsto_measure_of_eventually h4 (X := fun n (x : Fin n → E) => x)
      (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      (fun n => ae_injective_pi _ n) hmean
    refine h5.congr fun n => ?_
    congr 1
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, not_lt, Real.dist_eq, ← hq]
    rfl
  have hr : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h6 := tendsto_coverage_of_quantiles hr hα (hend h1 hc1 hq1) (hend h2 hc2 hq2) hsamp
  rw [hmass] at h6
  exact h6

end HarmonicRule

end CovarianceLoss.GaussianInterval
