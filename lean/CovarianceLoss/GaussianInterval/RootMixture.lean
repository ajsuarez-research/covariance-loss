import Probability.Gaussian
import CovarianceLoss.GaussianInterval.HarmonicContinuation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Weierstrass










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

section Sine

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (t φ : ℝ)

 
theorem integral_sin_eq_im :
    ∫ x, Real.sin (t * x + φ) ∂μ = (Complex.exp (φ * Complex.I) * charFun μ t).im :=
  Agreement.Probability.integral_sin_eq_im μ t φ

 
theorem charFun_eq_integral_sin : charFun μ t =
    ((∫ x, Real.sin (t * x + π / 2) ∂μ : ℝ) : ℂ) +
      ((∫ x, Real.sin (t * x + 0) ∂μ : ℝ) : ℂ) * Complex.I := by
  rw [integral_sin_eq_im, integral_sin_eq_im, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    Complex.I_mul_im, Complex.re_add_im]

variable {μ}

 
theorem integral_sin_gaussianReal (v : ℝ≥0) :
    ∫ y, Real.sin (t * y + φ) ∂(gaussianReal 0 v) =
      Real.exp (-(t ^ 2 / 2 * v)) * Real.sin φ :=
  Agreement.Probability.integral_sin_gaussianReal t φ v

 
theorem tendsto_of_tendsto_sin {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ θ φ : ℝ, Tendsto (fun i => ∫ x, Real.sin (θ * x + φ) ∂(L i : Measure ℝ)) l
      (𝓝 (∫ x, Real.sin (θ * x + φ) ∂(ν : Measure ℝ)))) : Tendsto L l (𝓝 ν) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have h1 := ((Complex.continuous_ofReal.tendsto _).comp ((h t (π / 2)).comp hu)).add
    (((Complex.continuous_ofReal.tendsto _).comp ((h t 0).comp hu)).mul_const Complex.I)
  rw [← charFun_eq_integral_sin] at h1
  refine h1.congr fun n => ?_
  exact (charFun_eq_integral_sin (u n |> L : Measure ℝ) t).symm

end Sine

section Moments

 
theorem tendsto_integral_mul_of_moments {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {U W : ∀ i, Ω i → ℝ} (hU : ∀ i, Measurable (U i)) (hW : ∀ i, Measurable (W i))
    (hU1 : ∀ᶠ i in l, ∀ ω, U i ω ∈ Icc (0 : ℝ) 1 ∧ |W i ω| ≤ 1) {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, u ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : |c| ≤ 1)
    (h : ∀ r : ℕ, Tendsto (fun i => ∫ ω, U i ω ^ r * W i ω ∂(P i)) l
      (𝓝 ((∫ u, u ^ r ∂β) * c))) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun i => ∫ ω, ψ (U i ω) * W i ω ∂(P i)) l (𝓝 ((∫ u, ψ u ∂β) * c)) := by
  have hint {ψ : ℝ → ℝ} (hψ : Continuous ψ) {i : ι}
      (hi : ∀ ω, U i ω ∈ Icc (0 : ℝ) 1 ∧ |W i ω| ≤ 1) :
      Integrable (fun ω => ψ (U i ω) * W i ω) (P i) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hψ.continuousOn
    refine Integrable.of_bound ((hψ.measurable.comp (hU i)).mul (hW i)).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hi ω).2).trans (hC _ (hi ω).1)
  have hintβ {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Integrable ψ β := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hψ.continuousOn
    exact Integrable.of_bound hψ.measurable.aestronglyMeasurable C (hβ.mono fun u hu => hC u hu)
  have hpoly (p : Polynomial ℝ) : Tendsto (fun i => ∫ ω, p.eval (U i ω) * W i ω ∂(P i)) l
      (𝓝 ((∫ u, p.eval u ∂β) * c)) := by
    have h1 : (∫ u, p.eval u ∂β) * c =
        ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r * ((∫ u, u ^ r ∂β) * c) := by
      simp only [Polynomial.eval_eq_sum_range]
      rw [integral_finsetSum _ fun r _ => (hintβ (continuous_pow r)).const_mul _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_const_mul, mul_assoc]
    rw [h1]
    refine (tendsto_finsetSum _ fun r _ => (h r).const_mul (p.coeff r)).congr' ?_
    filter_upwards [hU1] with i hi
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun r _ => (hint (continuous_pow r) hi).const_mul _]
    exact Finset.sum_congr rfl fun r _ => (integral_const_mul _ _).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn (ε / 4)
    (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hpoly p) (ε / 4) (by positivity), hU1] with i h1 hi
  have h2 : |∫ ω, ψ (U i ω) * W i ω ∂(P i) - ∫ ω, p.eval (U i ω) * W i ω ∂(P i)| ≤ ε / 4 := by
    rw [← integral_sub (hint hψ hi) (hint p.continuous hi)]
    refine abs_integral_le_of_abs_le fun ω => ?_
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hi ω).2).trans (hp _ (hi ω).1).le
  have h3 : |(∫ u, ψ u ∂β) * c - (∫ u, p.eval u ∂β) * c| ≤ ε / 4 := by
    rw [← sub_mul, abs_mul, ← integral_sub (hintβ hψ) (hintβ p.continuous)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hc).trans ?_
    have h4 := norm_integral_le_of_norm_le_const (μ := β) (C := ε / 4)
      (f := fun u => ψ u - p.eval u) (hβ.mono fun u hu => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp u hu).le)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h4
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1
  rw [abs_le] at h2 h3
  rw [abs_lt]
  constructor <;> linarith



theorem tendsto_integral_mul_of_tilted_moments {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {U D : ∀ i, Ω i → ℝ} (hU : ∀ i, Measurable (U i)) (hD : ∀ i, Measurable (D i))
    (hU1 : ∀ᶠ i in l, ∀ ω, U i ω ∈ Icc (0 : ℝ) 1) (hD1 : ∀ i ω, |D i ω| ≤ 1) {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, u ∈ Icc (0 : ℝ) 1) {s c : ℝ} (hs : |s| ≤ 1)
    (hc : 0 ≤ c)
    (h : ∀ r : ℕ, Tendsto (fun i => ∫ ω, U i ω ^ r * (Real.exp (-(c * U i ω)) * D i ω) ∂(P i)) l
      (𝓝 ((∫ u, u ^ r ∂β) * (Real.exp (-c) * s)))) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun i => ∫ ω, ψ (U i ω) * D i ω ∂(P i)) l
      (𝓝 ((∫ u, ψ u * Real.exp (-(c * (1 - u))) ∂β) * s)) := by
  have hexp {u : ℝ} (hu : 0 ≤ u) {w : ℝ} (hw : |w| ≤ 1) : |Real.exp (-(c * u)) * w| ≤ 1 := by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by positivity)))).trans hw
  have h1 := tendsto_integral_mul_of_moments (U := U)
    (W := fun i ω => Real.exp (-(c * U i ω)) * D i ω) hU
    (fun i => (Real.measurable_exp.comp ((hU i).const_mul c).neg).mul (hD i))
    (hU1.mono fun i hi ω => ⟨hi ω, hexp (hi ω).1 (hD1 i ω)⟩) hβ
    (by simpa only [mul_one] using hexp zero_le_one hs) h
    (ψ := fun u => ψ u * Real.exp (c * u)) (by fun_prop)
  have h2 : (∫ u, ψ u * Real.exp (c * u) ∂β) * (Real.exp (-c) * s) =
      (∫ u, ψ u * Real.exp (-(c * (1 - u))) ∂β) * s := by
    rw [← mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only []
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h2] at h1
  refine h1.congr fun i => integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only []
  rw [mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

end Moments

section Beta

 
theorem map_one_sub_betaMeasure (a b : ℝ) :
    (betaMeasure a b).map (fun x => 1 - x) = betaMeasure b a := by
  have hm : Measurable fun x : ℝ => 1 - x := by fun_prop
  have hpdf (x : ℝ) : betaPDF b a (1 - x) = betaPDF a b x := by
    have h1 : beta b a = beta a b := by
      rw [beta, beta, mul_comm, add_comm]
    rw [betaPDF_eq, betaPDF_eq, h1]
    congr 1
    by_cases h : 0 < x ∧ x < 1
    · rw [ite_eq_left h, ite_eq_left ⟨by linarith [h.2], by linarith [h.1]⟩, sub_sub_cancel]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h2 => h ⟨by linarith [h2.2], by linarith [h2.1]⟩]
  ext s hs
  rw [Measure.map_apply hm hs, betaMeasure, betaMeasure, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    ← lintegral_sub_left_eq_self (fun x => s.indicator (betaPDF b a) x) 1]
  refine lintegral_congr fun x => ?_
  by_cases h : 1 - x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ (fun x => 1 - x) ⁻¹' s from h), hpdf]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ (fun x => 1 - x) ⁻¹' s from h)]

end Beta

section Mixture

 
noncomputable def rootMixture (β γ : Measure ℝ) : Measure ℝ :=
  (β.prod γ).map fun p => √p.1 * p.2

theorem measurable_sqrt_mul : Measurable fun p : ℝ × ℝ => √p.1 * p.2 := by fun_prop

variable (β γ : Measure ℝ) [IsProbabilityMeasure γ]

instance isProbabilityMeasure_rootMixture [IsProbabilityMeasure β] :
    IsProbabilityMeasure (rootMixture β γ) := by
  unfold rootMixture
  infer_instance

theorem rootMixture_apply {s : Set ℝ} (hs : MeasurableSet s) :
    rootMixture β γ s = ∫⁻ u, γ {y | √u * y ∈ s} ∂β := by
  rw [rootMixture, Measure.map_apply measurable_sqrt_mul hs,
    Measure.prod_apply (measurable_sqrt_mul hs)]
  rfl

theorem lintegral_rootMixture {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(rootMixture β γ) = ∫⁻ u, ∫⁻ y, g (√u * y) ∂γ ∂β := by
  have h : Measurable fun p : ℝ × ℝ => g (√p.1 * p.2) := hg.comp measurable_sqrt_mul
  rw [rootMixture, lintegral_map hg measurable_sqrt_mul, lintegral_prod _ h.aemeasurable]

theorem integral_rootMixture [IsProbabilityMeasure β] {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    ∫ z, g z ∂(rootMixture β γ) = ∫ u, ∫ y, g (√u * y) ∂γ ∂β := by
  have h : Integrable (fun p : ℝ × ℝ => g (√p.1 * p.2)) (β.prod γ) :=
    integrable_of_abs_le (hg.comp measurable_sqrt_mul) fun p => hC _
  rw [rootMixture, integral_map measurable_sqrt_mul.aemeasurable hg.aestronglyMeasurable,
    integral_prod _ h]

variable {β}

 
theorem integral_sin_rootMixture [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 ≤ u) (v : ℝ≥0)
    (θ φ : ℝ) :
    ∫ z, Real.sin (θ * z + φ) ∂(rootMixture β (gaussianReal 0 v)) =
      (∫ u, Real.exp (-(θ ^ 2 / 2 * v * u)) ∂β) * Real.sin φ := by
  rw [integral_rootMixture β _ (by fun_prop) fun x => Real.abs_sin_le_one _, ← integral_mul_const]
  refine integral_congr_ae (hβ.mono fun u hu => ?_)
  have h1 (y : ℝ) : θ * (√u * y) + φ = θ * √u * y + φ := by ring
  simp only [h1]
  rw [integral_sin_gaussianReal, mul_pow, Real.sq_sqrt hu]
  congr 2
  ring

 
theorem lintegral_even_pow_rootMixture (hβ : ∀ᵐ u ∂β, 0 ≤ u) (m : ℕ) :
    ∫⁻ z, ENNReal.ofReal (z ^ (2 * m)) ∂(rootMixture β γ) =
      (∫⁻ u, ENNReal.ofReal (u ^ m) ∂β) * ∫⁻ y, ENNReal.ofReal (y ^ (2 * m)) ∂γ := by
  rw [lintegral_rootMixture β γ (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_ae (hβ.mono fun u hu => ?_)
  have h1 (y : ℝ) : ENNReal.ofReal ((√u * y) ^ (2 * m)) =
      ENNReal.ofReal (u ^ m) * ENNReal.ofReal (y ^ (2 * m)) := by
    rw [mul_pow, pow_mul (√u), Real.sq_sqrt hu, ENNReal.ofReal_mul (by positivity)]
  simp only [h1]
  exact lintegral_const_mul _ (by fun_prop)

 
theorem nullSingletonClass_rootMixture (hβ : ∀ᵐ u ∂β, 0 < u) [NullSingletonClass γ] :
    NullSingletonClass (rootMixture β γ) := by
  refine ⟨fun z => ?_⟩
  rw [rootMixture_apply β γ (measurableSet_singleton z)]
  refine (lintegral_congr_ae (hβ.mono fun u hu => ?_)).trans lintegral_zero
  have h1 : {y : ℝ | √u * y ∈ ({z} : Set ℝ)} ⊆ {z / √u} := fun y hy => by
    have h2 : √u * y = z := hy
    rw [mem_singleton_iff, eq_div_iff (Real.sqrt_pos.2 hu).ne', mul_comm]
    exact h2
  exact measure_mono_null h1 (measure_singleton _)

theorem rootMixture_Iic (hβ : ∀ᵐ u ∂β, 0 < u) (x : ℝ) :
    rootMixture β γ (Iic x) = ∫⁻ u, γ (Iic (x / √u)) ∂β := by
  rw [rootMixture_apply β γ measurableSet_Iic]
  refine lintegral_congr_ae (hβ.mono fun u hu => congrArg γ ?_)
  ext y
  change √u * y ≤ x ↔ y ≤ x / √u
  rw [le_div_iff₀ (Real.sqrt_pos.2 hu), mul_comm]

theorem rootMixture_Icc (hβ : ∀ᵐ u ∂β, 0 < u) (c : ℝ) :
    rootMixture β γ (Icc (-c) c) = ∫⁻ u, γ (Icc (-(c / √u)) (c / √u)) ∂β := by
  rw [rootMixture_apply β γ measurableSet_Icc]
  refine lintegral_congr_ae (hβ.mono fun u hu => congrArg γ ?_)
  have hs := Real.sqrt_pos.2 hu
  ext y
  change -c ≤ √u * y ∧ √u * y ≤ c ↔ -(c / √u) ≤ y ∧ y ≤ c / √u
  rw [le_div_iff₀ hs, ← neg_div, div_le_iff₀ hs, mul_comm]



theorem lt_rootMixture_Icc [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 < u ∧ u < 1) {c : ℝ}
    (hc : 0 < c) (hγ : ∀ d, c < d → 0 < γ (Ioc c d)) :
    γ (Icc (-c) c) < rootMixture β γ (Icc (-c) c) := by
  rw [rootMixture_Icc γ (hβ.mono fun u hu => hu.1)]
  have h1 : γ (Icc (-c) c) = ∫⁻ _, γ (Icc (-c) c) ∂β := by
    rw [lintegral_const, measure_univ, mul_one]
  have hm : Measurable fun u : ℝ => γ (Icc (-(c / √u)) (c / √u)) := by
    have h3 : Measurable fun p : ℝ × ℝ => c / √p.1 := by fun_prop
    have h2 : MeasurableSet {p : ℝ × ℝ | -(c / √p.1) ≤ p.2 ∧ p.2 ≤ c / √p.1} :=
      (measurableSet_le h3.neg measurable_snd).inter (measurableSet_le measurable_snd h3)
    exact measurable_measure_prodMk_left h2
  rw [h1]
  refine lintegral_strict_mono (NeZero.ne β) hm.aemeasurable ?_ (hβ.mono fun u hu => ?_)
  · rw [← h1]
    exact measure_ne_top _ _
  · have hs := Real.sqrt_pos.2 hu.1
    have hs1 : √u < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact hu.2
    have h2 : c < c / √u := by
      rw [lt_div_iff₀ hs]
      nlinarith
    have h3 : Icc (-c) c ∪ Ioc c (c / √u) ⊆ Icc (-(c / √u)) (c / √u) := by
      rintro y (hy | hy)
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1], hy.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono h3)
    have h4 : Disjoint (Icc (-c) c) (Ioc c (c / √u)) :=
      Set.disjoint_left.2 fun y hy1 hy2 => not_lt.2 hy1.2 hy2.1
    rw [measure_union h4 measurableSet_Ioc]
    exact ENNReal.lt_add_right (measure_ne_top _ _) (hγ _ h2).ne'

end Mixture

end CovarianceLoss.GaussianInterval
