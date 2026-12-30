import CovarianceLoss.TraceClass.DirichletExponent






















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open Operator
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Scalar

variable {E : Type*} [MeasurableSpace E] {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  (hs1 : Tendsto s atTop atTop) {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
  {g : ℕ → E → ℝ} (hg : ∀ n, Measurable (g n)) (hi : ∀ n, MemLp (g n) 2 (q n))
  (h0 : ∀ n, ∫ y, g n y ∂q n = 0) {v : ℝ}
  (hv : Tendsto (fun n => ∫ y, g n y ^ 2 ∂q n) atTop (𝓝 v))

include hs1 hg hi h0 hv

 
theorem tendsto_charFun_sub_exponent (t : ℝ) :
    Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, g n y ∂(p : Measure E)) t - Complex.exp (meanExponent (s n) (q n) (g n) t))
        atTop (𝓝 0) := by
  refine squeeze_zero_norm
    (fun n => norm_charFun_stickLaw_sub_exponent_le (hs n) (q n) (hg n) (hi n) (h0 n) t) ?_
  have h1 : Tendsto (fun n => (∫ y, g n y ^ 2 ∂q n) / s n) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
      hv.mul (tendsto_inv_atTop_zero.comp hs1)
  have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul |t|
  rwa [Real.sqrt_zero, mul_zero] at h2

 
theorem tendsto_charFun_of_lindeberg
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => tailSquare (δ * √(s n)) (q n) (g n)) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, g n y ∂(p : Measure E)) t) atTop
        (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun n => ((-(t ^ 2 / 2 * ∫ y, g n y ^ 2 ∂q n) : ℝ) : ℂ)) atTop
      (𝓝 ((-(t ^ 2 / 2 * v) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.const_mul (t ^ 2 / 2)).neg
  have h2 : Tendsto (fun n => meanExponent (s n) (q n) (g n) t -
      ((-(t ^ 2 / 2 * ∫ y, g n y ^ 2 ∂q n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let δ : ℝ := ε / (2 * (|t| ^ 3 * (|v| + 1) + 1))
    have hδ : 0 < δ := by positivity
    have h3 : |t| ^ 3 * δ * (|v| + 1) ≤ ε / 2 := by
      have h4 : |t| ^ 3 * δ * (|v| + 1) =
          ε / 2 * ((|t| ^ 3 * (|v| + 1)) / (|t| ^ 3 * (|v| + 1) + 1)) := by
        simp only [δ]
        field_simp
      rw [h4]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have h5 : ∀ᶠ n in atTop, ∫ y, g n y ^ 2 ∂q n < |v| + 1 :=
      hv.eventually (gt_mem_nhds ((le_abs_self v).trans_lt (lt_add_one _)))
    have h6 : ∀ᶠ n in atTop, t ^ 2 * tailSquare (δ * √(s n)) (q n) (g n) < ε / 2 := by
      have h7 := (hL δ hδ).const_mul (t ^ 2)
      rw [mul_zero] at h7
      exact h7.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h5, h6] with n h7 h8
    rw [dist_zero_right]
    have h9 := norm_meanExponent_add_le (hs n) (q n) (hg n) (hi n) t hδ.le
    have h10 : |t| ^ 3 * δ * ∫ y, g n y ^ 2 ∂q n ≤ |t| ^ 3 * δ * (|v| + 1) := by gcongr
    linarith
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add] at h3
  have h4 := (tendsto_charFun_sub_exponent hs hs1 hg hi h0 hv t).add
    ((Complex.continuous_exp.tendsto _).comp h3)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using h4



theorem lindeberg_of_tendsto_charFun
    (h : Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map
      fun p : ProbabilityMeasure E => √(s n) * ∫ y, g n y ∂(p : Measure E)) 1) atTop
        (𝓝 (Complex.exp ((-(v / 2) : ℝ) : ℂ)))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => tailSquare (δ * √(s n)) (q n) (g n)) atTop (𝓝 0) := by
  have h1 := (h.sub (tendsto_charFun_sub_exponent hs hs1 hg hi h0 hv 1)).norm
  simp only [sub_sub_cancel, sub_zero, Complex.norm_exp, Complex.ofReal_re] at h1
  have h2 : Tendsto (fun n => (meanExponent (s n) (q n) (g n) 1).re) atTop (𝓝 (-(v / 2))) := by
    have h3 := (Real.continuousAt_log (Real.exp_pos (-(v / 2))).ne').tendsto.comp h1
    simpa only [Function.comp_def, Real.log_exp] using h3
  have h3 : Tendsto (fun n => (tailConstant δ)⁻¹ *
      (∫ y, g n y ^ 2 ∂q n + 2 * (meanExponent (s n) (q n) (g n) 1).re)) atTop (𝓝 0) := by
    have h4 := (hv.add (h2.const_mul 2)).const_mul (tailConstant δ)⁻¹
    have h5 : (tailConstant δ)⁻¹ * (v + 2 * -(v / 2)) = 0 := by ring
    rwa [h5] at h4
  refine squeeze_zero (fun n => tailSquare_nonneg _ _ _) (fun n => ?_) h3
  rw [le_inv_mul_iff₀ (tailConstant_pos hδ)]
  exact tail_le_meanExponent (hs n) (q n) (hg n) (hi n) hδ




theorem tendsto_charFun_iff_lindeberg :
    (∀ t : ℝ, Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map
      fun p : ProbabilityMeasure E => √(s n) * ∫ y, g n y ∂(p : Measure E)) t) atTop
        (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ)))) ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n => tailSquare (δ * √(s n)) (q n) (g n)) atTop (𝓝 0) := by
  refine ⟨fun h δ hδ => lindeberg_of_tendsto_charFun hs hs1 hg hi h0 hv ?_ hδ,
    fun hL t => tendsto_charFun_of_lindeberg hs hs1 hg hi h0 hv hL t⟩
  have h1 := h 1
  have h2 : -((1 : ℝ) ^ 2 / 2 * v) = -(v / 2) := by ring
  rwa [h2] at h1

end Scalar

section Split

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {q : Measure E} {g : E → H}

 
theorem tailSquare_inner_le (hg : StronglyMeasurable g) (hi : MemLp g 2 q) (u : H) {K R : ℝ}
    (hK : 0 < K) (hu : ‖u‖ ≤ K) :
    tailSquare (K * R) q (fun y => ⟪u, g y⟫) ≤ K ^ 2 * tailSquare R q g := by
  have h1 : StronglyMeasurable fun y => ⟪u, g y⟫ := stronglyMeasurable_const.inner hg
  have h2 : Integrable (fun y => ‖g y‖ ^ 2) q := hi.integrable_norm_pow two_ne_zero
  have h3 : MemLp (fun y => ⟪u, g y⟫) 2 q := hi.const_inner u
  have h4 : Integrable (fun y => ‖⟪u, g y⟫‖ ^ 2) q := h3.integrable_norm_pow two_ne_zero
  rw [tailSquare_eq_indicator h1, tailSquare_eq_indicator hg, ← integral_const_mul]
  refine integral_mono (h4.indicator (measurableSet_lt measurable_const h1.norm.measurable))
    ((h2.indicator (measurableSet_lt measurable_const hg.norm.measurable)).const_mul _) fun y => ?_
  have h5 : ‖⟪u, g y⟫‖ ≤ K * ‖g y‖ :=
    (norm_inner_le_norm u (g y)).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  by_cases hy : K * R < ‖⟪u, g y⟫‖
  · have h6 : R < ‖g y‖ := lt_of_mul_lt_mul_left (hy.trans_le h5) hK.le
    rw [indicator_of_mem (s := {y | K * R < ‖⟪u, g y⟫‖}) hy,
      indicator_of_mem (s := {y | R < ‖g y‖}) h6, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  · rw [indicator_of_notMem (s := {y | K * R < ‖⟪u, g y⟫‖}) hy]
    exact mul_nonneg (sq_nonneg K) (indicator_nonneg (fun _ _ => sq_nonneg _) y)

variable [CompleteSpace H] {ι : Type*}

 
theorem norm_sq_eq_sum_add_complProj {b : ι → H} (hb : Orthonormal ℝ b) (t : Finset ι) (x : H) :
    ‖x‖ ^ 2 = ∑ i ∈ t, ⟪b i, x⟫ ^ 2 + ‖complProj b t x‖ ^ 2 := by
  have h1 := trace_compress_compl hb t (tensor x x)
  rw [compress_tensor, trace_tensor, trace_tensor, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h1
  simp only [tensor_apply, real_inner_smul_left] at h1
  have h2 : ∑ i ∈ t, ⟪b i, x⟫ ^ 2 = ∑ i ∈ t, ⟪x, b i⟫ * ⟪x, b i⟫ :=
    Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x (b i), pow_two]
  rw [h1, h2, add_sub_cancel]



theorem tailSquare_le_split {b : ι → H} (hb : Orthonormal ℝ b) (t : Finset ι)
    (hg : StronglyMeasurable g) (hi : MemLp g 2 q) {R η : ℝ} (hR : 0 ≤ R)
    (ht : (t.card : ℝ) * η ^ 2 ≤ 1 / 2) :
    tailSquare R q g ≤ 2 * ∑ i ∈ t, tailSquare (η * R) q (fun y => ⟪b i, g y⟫) +
      2 * ∫ y, ‖complProj b t (g y)‖ ^ 2 ∂q := by
  have h1 (i : ι) : StronglyMeasurable fun y => ⟪b i, g y⟫ := stronglyMeasurable_const.inner hg
  have h2 : Integrable (fun y => ‖g y‖ ^ 2) q := hi.integrable_norm_pow two_ne_zero
  have h3 (i : ι) : Integrable (fun y => {y | η * R < ‖⟪b i, g y⟫‖}.indicator
      (fun y => ‖⟪b i, g y⟫‖ ^ 2) y) q := by
    have h3 : MemLp (fun y => ⟪b i, g y⟫) 2 q := hi.const_inner (b i)
    have h4 : Integrable (fun y => ‖⟪b i, g y⟫‖ ^ 2) q := h3.integrable_norm_pow two_ne_zero
    exact h4.indicator (measurableSet_lt measurable_const (h1 i).norm.measurable)
  have h4 : MemLp (fun y => complProj b t (g y)) 2 q := (complProj b t).comp_memLp' hi
  have h5 : Integrable (fun y => ‖complProj b t (g y)‖ ^ 2) q :=
    h4.integrable_norm_pow two_ne_zero
  rw [tailSquare_eq_indicator hg]
  simp only [tailSquare_eq_indicator (h1 _)]
  rw [← integral_finsetSum _ fun i _ => h3 i, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum _ fun i _ => h3 i).const_mul 2) (h5.const_mul 2)]
  refine integral_mono (h2.indicator (measurableSet_lt measurable_const hg.norm.measurable))
    (((integrable_finsetSum _ fun i _ => h3 i).const_mul 2).add (h5.const_mul 2)) fun y => ?_
  have h6 : 0 ≤ ∑ i ∈ t, {y | η * R < ‖⟪b i, g y⟫‖}.indicator (fun y => ‖⟪b i, g y⟫‖ ^ 2) y :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) y
  by_cases hy : R < ‖g y‖
  · rw [indicator_of_mem (s := {y | R < ‖g y‖}) hy]
    have h7 : ∑ i ∈ t, ⟪b i, g y⟫ ^ 2 ≤
        ∑ i ∈ t, ({y | η * R < ‖⟪b i, g y⟫‖}.indicator (fun y => ‖⟪b i, g y⟫‖ ^ 2) y +
          η ^ 2 * R ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hz : η * R < ‖⟪b i, g y⟫‖
      · rw [indicator_of_mem (s := {y | η * R < ‖⟪b i, g y⟫‖}) hz, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (by positivity)
      · rw [indicator_of_notMem (s := {y | η * R < ‖⟪b i, g y⟫‖}) hz, zero_add, ← mul_pow,
          ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hz) 2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h7
    have h8 : (t.card : ℝ) * (η ^ 2 * R ^ 2) ≤ ‖g y‖ ^ 2 / 2 := by
      have h9 := mul_le_mul_of_nonneg_right ht (sq_nonneg R)
      have h10 := pow_le_pow_left₀ hR hy.le 2
      linarith
    have h9 := norm_sq_eq_sum_add_complProj hb t (g y)
    beta_reduce
    linarith
  · rw [indicator_of_notMem (s := {y | R < ‖g y‖}) hy]
    positivity

end Split

section Tail

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H] {q : Measure E}
  {g : E → H}

 
theorem tailSquare_anti (hi : MemLp g 2 q) {R R' : ℝ} (h : R ≤ R') :
    tailSquare R' q g ≤ tailSquare R q g := by
  have h2 : Integrable (fun y => ‖g y‖ ^ 2) q := hi.integrable_norm_pow two_ne_zero
  exact setIntegral_mono_set h2.integrableOn (ae_of_all _ fun y => sq_nonneg _)
    (Eventually.of_forall fun y (hy : R' < ‖g y‖) => h.trans_lt hy)

 
theorem tailSquare_eq_zero {R : ℝ} (h : ∀ y, ‖g y‖ ≤ R) : tailSquare R q g = 0 := by
  have h1 : {y | R < ‖g y‖} = ∅ := eq_empty_of_forall_notMem fun y hy => (h y).not_gt hy
  rw [tailSquare, h1, Measure.restrict_empty, integral_zero_measure]

end Tail

section Hilbert

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]



def Lindeberg (s : ℕ → ℝ) (q : ℕ → Measure E) (Φ : ℕ → E → H) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
    tailSquare (δ * √(s n)) (q n) fun y => Φ n y - ∫ z, Φ n z ∂q n) atTop (𝓝 0)

 
theorem integral_norm_sq_clm {p : Measure E} [IsProbabilityMeasure p] {Ψ : E → H}
    (A : H →L[ℝ] H) (hi : MemLp Ψ 2 p) :
    ∫ y, ‖A (Ψ y - ∫ z, Ψ z ∂p)‖ ^ 2 ∂p = trace (compress A (covariance p Ψ)) := by
  have h1 : MemLp (fun y => A (Ψ y)) 2 p := A.comp_memLp' hi
  rw [← covariance_comp A hi, trace_covariance h1, featureVariance_eq h1,
    A.integral_comp_comm (hi.integrable one_le_two)]
  simp only [map_sub]

variable {s : ℕ → ℝ} {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {Φ : ℕ → E → H}
  {C : Operator H}



theorem lindeberg_of_projections (hΦ : ∀ n, StronglyMeasurable (Φ n))
    (hi : ∀ n, MemLp (Φ n) 2 (q n))
    (hC : Tendsto (fun n => covariance (q n) (Φ n)) atTop (𝓝 C))
    (hu : ∀ (u : H) (δ : ℝ), 0 < δ → Tendsto (fun n =>
      tailSquare (δ * √(s n)) (q n) fun y => ⟪u, Φ n y - ∫ z, Φ n z ∂q n⟫) atTop (𝓝 0)) :
    Lindeberg s q Φ := by
  intro δ hδ
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (tailSquare_nonneg _ _ _), fun ε hε => ?_⟩
  obtain ⟨t, ht⟩ := ((tendsto_trace_compress_compl b C).eventually
    (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let η : ℝ := (√(2 * (t.card + 1)))⁻¹
  have hη : 0 < η := by positivity
  have hη2 : (t.card : ℝ) * η ^ 2 ≤ 1 / 2 := by
    simp only [η]
    rw [inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      two_pos]
    linarith
  have h1 : ∀ᶠ n in atTop,
      trace (compress (complProj b t) (covariance (q n) (Φ n))) < ε / 4 := by
    have h2 := ((trace ∘L compress (complProj b t)).continuous.tendsto C).comp hC
    exact h2.eventually (gt_mem_nhds ht)
  have h2 : ∀ᶠ n in atTop, ∑ i ∈ t, tailSquare (η * δ * √(s n)) (q n)
      (fun y => ⟪b i, Φ n y - ∫ z, Φ n z ∂q n⟫) < ε / 4 := by
    have h3 := tendsto_finsetSum t fun i _ => hu (b i) (η * δ) (by positivity)
    rw [Finset.sum_const_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with n hn1 hn2
  have h3 : MemLp (fun y => Φ n y - ∫ z, Φ n z ∂q n) 2 (q n) := (hi n).sub (memLp_const _)
  have h4 := tailSquare_le_split (g := fun y => Φ n y - ∫ z, Φ n z ∂q n) b.orthonormal t
    ((hΦ n).sub stronglyMeasurable_const) h3 (R := δ * √(s n)) (by positivity) hη2
  rw [integral_norm_sq_clm _ (hi n)] at h4
  simp only [← mul_assoc] at h4
  linarith

 
theorem tendsto_integral_sq_inner_sub [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (hi : ∀ n, MemLp (Φ n) 2 (q n))
    (hC : Tendsto (fun n => covariance (q n) (Φ n)) atTop (𝓝 C)) (u : H) :
    Tendsto (fun n => ∫ y, ⟪u, Φ n y - ∫ z, Φ n z ∂q n⟫ ^ 2 ∂q n) atTop
      (𝓝 ⟪(C : H →L[ℝ] H) u, u⟫) := by
  have h1 := ((coeff u u).continuous.tendsto C).comp hC
  simp only [Function.comp_def, coeff_apply] at h1
  exact h1.congr fun n => (integral_sq_inner_sub (q n) (hi n) u).symm

 
noncomputable def dirichletProb [MeasurableSpace H] [BorelSpace H] (r : ℝ) (hr : 0 < r)
    (p : Measure E) [IsProbabilityMeasure p] {Ψ : E → H} (hΨ : StronglyMeasurable Ψ) :
    ProbabilityMeasure H :=
  ⟨dirichletLaw r hr p Ψ, isProbabilityMeasure_dirichletLaw hr p hΨ⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (hs : ∀ n, 0 < s n)
  (hs1 : Tendsto s atTop atTop) (hΦ : ∀ n, StronglyMeasurable (Φ n))
  (hi : ∀ n, MemLp (Φ n) 2 (q n)) (hC : Tendsto (fun n => covariance (q n) (Φ n)) atTop (𝓝 C))

include hs1 hΦ hi hC



theorem exists_tendsto_wassersteinTwo_of_lindeberg (hL : Lindeberg s q Φ) :
    ∃ G : ProbabilityMeasure H, IsCenteredGaussian (G : Measure H) C ∧
      Tendsto (fun n => wassersteinTwo (dirichletLaw (s n) (hs n) (q n) (Φ n)) (G : Measure H))
        atTop (𝓝 0) := by
  refine exists_tendsto_wassersteinTwo_of_charFun hs hs1 hΦ hi hC fun u t => ?_
  have hg (n : ℕ) : StronglyMeasurable fun y => Φ n y - ∫ z, Φ n z ∂q n :=
    (hΦ n).sub stronglyMeasurable_const
  have hg2 (n : ℕ) : MemLp (fun y => Φ n y - ∫ z, Φ n z ∂q n) 2 (q n) :=
    (hi n).sub (memLp_const _)
  refine tendsto_charFun_of_lindeberg hs hs1
    (fun n => (stronglyMeasurable_const.inner (hg n)).measurable)
    (fun n => (hg2 n).const_inner u) (fun n => integral_inner_sub (q n) (hi n) u)
    (tendsto_integral_sq_inner_sub hi hC u) (fun δ hδ => ?_) t
  have hK : 0 < ‖u‖ + 1 := by positivity
  have h1 := (hL (δ / (‖u‖ + 1)) (by positivity)).const_mul ((‖u‖ + 1) ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => tailSquare_nonneg _ _ _) (fun n => ?_) h1
  have h2 := tailSquare_inner_le (hg n) (hg2 n) u (R := δ / (‖u‖ + 1) * √(s n)) hK
    (le_add_of_nonneg_right zero_le_one)
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at h2

variable {G : ProbabilityMeasure H} (hG : IsCenteredGaussian (G : Measure H) C)

include hG

 
theorem lindeberg_of_tendsto
    (h : Tendsto (fun n => dirichletProb (s n) (hs n) (q n) (hΦ n)) atTop (𝓝 G)) :
    Lindeberg s q Φ := by
  have hpos : (C : H →L[ℝ] H).IsPositive :=
    tendsto_isPositive hC fun n => covariance_isPositive (hi n)
  refine lindeberg_of_projections hΦ hi hC fun u δ hδ => ?_
  have hg (n : ℕ) : StronglyMeasurable fun y => Φ n y - ∫ z, Φ n z ∂q n :=
    (hΦ n).sub stronglyMeasurable_const
  have hg2 (n : ℕ) : MemLp (fun y => Φ n y - ∫ z, Φ n z ∂q n) 2 (q n) :=
    (hi n).sub (memLp_const _)
  refine lindeberg_of_tendsto_charFun hs hs1
    (fun n => (stronglyMeasurable_const.inner (hg n)).measurable)
    (fun n => (hg2 n).const_inner u) (fun n => integral_inner_sub (q n) (hi n) u)
    (tendsto_integral_sq_inner_sub hi hC u) ?_ hδ
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      (f := fun x : H => ⟪u, x⟫) (by fun_prop)) 1
  rw [ProbabilityMeasure.toMeasure_map, hG u, charFun_gaussianReal] at h1
  have h2 : Complex.exp ((1 : ℝ) * (0 : ℝ) * Complex.I -
      (⟪(C : H →L[ℝ] H) u, u⟫.toNNReal : ℝ) * (1 : ℝ) ^ 2 / 2) =
        Complex.exp ((-(⟪(C : H →L[ℝ] H) u, u⟫ / 2) : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ (hpos.inner_nonneg_left u)]
    congr 1
    push_cast
    ring
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [← map_inner_dirichletLaw (hs n) (q n) (hΦ n) (hi n) u, ProbabilityMeasure.toMeasure_map]
  rfl




theorem tendsto_wassersteinTwo_dirichletLaw_iff_lindeberg :
    Tendsto (fun n => wassersteinTwo (dirichletLaw (s n) (hs n) (q n) (Φ n)) (G : Measure H))
      atTop (𝓝 0) ↔ Lindeberg s q Φ := by
  constructor
  · intro h
    exact lindeberg_of_tendsto hs hs1 hΦ hi hC hG (tendsto_weak_of_wassersteinTwo h)
  · intro hL
    obtain ⟨G', hG', h⟩ := exists_tendsto_wassersteinTwo_of_lindeberg hs hs1 hΦ hi hC hL
    rwa [hG.unique hG']

 
theorem tendsto_dirichletLaw_iff_lindeberg :
    Tendsto (fun n => dirichletProb (s n) (hs n) (q n) (hΦ n)) atTop (𝓝 G) ↔ Lindeberg s q Φ :=
  ⟨lindeberg_of_tendsto hs hs1 hΦ hi hC hG, fun hL => tendsto_weak_of_wassersteinTwo
    ((tendsto_wassersteinTwo_dirichletLaw_iff_lindeberg hs hs1 hΦ hi hC hG).2 hL)⟩

end Hilbert

section Bounded

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℕ → ℝ} {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
  {Φ : ℕ → E → H}

 
theorem lindeberg_of_bound (hs : ∀ n, 0 < s n) {B : ℕ → ℝ} (hB : ∀ n y, ‖Φ n y‖ ≤ B n)
    (hBs : Tendsto (fun n => B n / √(s n)) atTop (𝓝 0)) : Lindeberg s q Φ := by
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hBs.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))] with n hn
  have h1 : 0 < √(s n) := Real.sqrt_pos.2 (hs n)
  rw [div_lt_iff₀ h1] at hn
  have h2 : ‖∫ z, Φ n z ∂q n‖ ≤ B n := by
    have h3 := norm_integral_le_of_norm_le_const (μ := q n) (ae_of_all _ (hB n))
    rwa [probReal_univ, mul_one] at h3
  exact (tailSquare_eq_zero fun y => (norm_sub_le _ _).trans (by linarith [hB n y])).symm

end Bounded

end CovarianceLoss.TraceClass
