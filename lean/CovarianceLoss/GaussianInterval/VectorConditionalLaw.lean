import CovarianceLoss.GaussianInterval.ConditionalConvergence
import CovarianceLoss.GaussianInterval.ProductLimits














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal InnerProductSpace BoundedContinuousFunction

section Frequencies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem integrable_exp_inner (ν : Measure E) [IsFiniteMeasure ν] (t : E) :
    Integrable (fun x : E => Complex.exp (⟪x, t⟫_ℝ * Complex.I)) ν :=
  .of_bound (by fun_prop) 1 (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])



theorem norm_charFun_sub_sq_le_vector (ν : Measure E) [IsProbabilityMeasure ν] (t s : E) :
    ‖charFun ν t - charFun ν s‖ ^ 2 ≤ 2 * (1 - (charFun ν (t - s)).re) := by
  have hsq (x : E) : ‖Complex.exp (⟪x, t⟫_ℝ * Complex.I) - Complex.exp (⟪x, s⟫_ℝ * Complex.I)‖ ^ 2 =
      2 * (1 - (Complex.exp (⟪x, t - s⟫_ℝ * Complex.I)).re) := by
    have h1 : Complex.exp (⟪x, t⟫_ℝ * Complex.I) - Complex.exp (⟪x, s⟫_ℝ * Complex.I) =
        Complex.exp (⟪x, s⟫_ℝ * Complex.I) * (Complex.exp (⟪x, t - s⟫_ℝ * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one, inner_sub_right]
      push_cast
      congr 2
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    linarith [Real.sin_sq_add_cos_sq ⟪x, t - s⟫_ℝ, sq (Real.sin ⟪x, t - s⟫_ℝ),
      sq (Real.cos ⟪x, t - s⟫_ℝ)]
  have h1 : charFun ν t - charFun ν s =
      ∫ x : E, (Complex.exp (⟪x, t⟫_ℝ * Complex.I) - Complex.exp (⟪x, s⟫_ℝ * Complex.I)) ∂ν := by
    rw [charFun_apply, charFun_apply, integral_sub (integrable_exp_inner ν t)
      (integrable_exp_inner ν s)]
  have h2 : ConvexOn ℝ Set.univ fun z : ℂ => ‖z‖ ^ 2 :=
    (convexOn_univ_norm (E := ℂ)).pow (fun _ _ => norm_nonneg _) 2
  have h3 : Integrable (fun x : E => (Complex.exp (⟪x, t - s⟫_ℝ * Complex.I)).re) ν :=
    (integrable_exp_inner ν (t - s)).re
  have h4 : Integrable (fun x : E =>
      ‖Complex.exp (⟪x, t⟫_ℝ * Complex.I) - Complex.exp (⟪x, s⟫_ℝ * Complex.I)‖ ^ 2) ν := by
    simp only [hsq]
    exact ((integrable_const 1).sub h3).const_mul 2
  rw [h1]
  refine (h2.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    ((integrable_exp_inner ν t).sub (integrable_exp_inner ν s)) h4).trans (le_of_eq ?_)
  refine (integral_congr_ae (ae_of_all _ hsq)).trans ?_
  rw [integral_const_mul, integral_sub (integrable_const 1) h3, integral_const, probReal_univ,
    one_smul, charFun_apply]
  congr 2
  exact integral_re (integrable_exp_inner ν (t - s))

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in


theorem exists_shift_of_ae_vector {ρ : Measure E} [ρ.IsAddLeftInvariant] [ρ.IsOpenPosMeasure]
    {P Q : E → Prop} (h : ∀ᵐ t ∂ρ, P t) (t : E) (hQ : ∀ᶠ r in 𝓝 (0 : E), Q r) :
    ∃ r, P r ∧ P (t + r) ∧ Q r := by
  have h1 : ∀ᵐ r ∂ρ, P r ∧ P (t + r) :=
    h.and ((measurePreserving_add_left ρ t).quasiMeasurePreserving.ae h)
  have h2 := mem_closure_iff_frequently.1 (Measure.dense_of_ae h1 (0 : E))
  obtain ⟨r, hr1, hr2⟩ := (h2.and_eventually hQ).exists
  exact ⟨r, hr1.1, hr1.2, hr2⟩




theorem tendsto_charFun_of_ae_vector {ρ : Measure E} [ρ.IsAddLeftInvariant] [ρ.IsOpenPosMeasure]
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)] {ν₀ : Measure E}
    [IsProbabilityMeasure ν₀]
    (h : ∀ᵐ t ∂ρ, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t))) (t : E) :
    Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t)) := by
  have hcont : Continuous (charFun ν₀) := by fun_prop
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hQ : ∀ᶠ r in 𝓝 (0 : E), 2 * (1 - (charFun ν₀ r).re) < (ε / 4) ^ 2 ∧
      ‖charFun ν₀ (t + r) - charFun ν₀ t‖ < ε / 4 := by
    have h1 : Continuous fun r => 2 * (1 - (charFun ν₀ r).re) :=
      continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hcont))
    have h2 := h1.tendsto 0
    rw [charFun_zero, probReal_univ, Complex.ofReal_one, Complex.one_re, sub_self, mul_zero] at h2
    have h3 : Continuous fun r => ‖charFun ν₀ (t + r) - charFun ν₀ t‖ :=
      ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    have h4 := h3.tendsto 0
    rw [add_zero, sub_self, norm_zero] at h4
    exact (h2.eventually (gt_mem_nhds (pow_pos hε4 2))).and (h4.eventually (gt_mem_nhds hε4))
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_shift_of_ae_vector
    (P := fun t => Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t))) h t hQ
  have h5 : Tendsto (fun n => 2 * (1 - (charFun (ν n) r).re)) atTop
      (𝓝 (2 * (1 - (charFun ν₀ r).re))) :=
    (((Complex.continuous_re.tendsto _).comp hr1).const_sub 1).const_mul 2
  have h6 : Tendsto (fun n => ‖charFun (ν n) (t + r) - charFun ν₀ (t + r)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hr2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h5.eventually (gt_mem_nhds hr3)).and
    (h6.eventually (gt_mem_nhds hε4)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h7, h8⟩ := hN n hn
  have h9 : ‖charFun (ν n) (t + r) - charFun (ν n) t‖ < ε / 4 := by
    have h10 := norm_charFun_sub_sq_le_vector (ν n) (t + r) t
    rw [add_sub_cancel_left] at h10
    exact lt_of_pow_lt_pow_left₀ 2 hε4.le (h10.trans_lt h7)
  rw [dist_eq_norm]
  have h10 : charFun (ν n) t - charFun ν₀ t = -(charFun (ν n) (t + r) - charFun (ν n) t) +
      (charFun (ν n) (t + r) - charFun ν₀ (t + r)) + (charFun ν₀ (t + r) - charFun ν₀ t) := by
    ring
  rw [h10]
  refine norm_add₃_le.trans_lt ?_
  rw [norm_neg]
  linarith



theorem tendsto_charFun_moving {ν : ℕ → ProbabilityMeasure E} {ν₀ : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 ν₀)) {t : ℕ → E} {t₀ : E} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => charFun (ν n : Measure E) (t n)) atTop
      (𝓝 (charFun (ν₀ : Measure E) t₀)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ProbabilityMeasure E → E → ProbabilityMeasure (E × E),
      ∀ ν s, (Q ν s : Measure (E × E)) = (ν : Measure E).map fun x => (x, s) :=
    ⟨fun ν s => ν.map fun x => (x, s), fun ν s => rfl⟩
  have h1 : Tendsto (fun n => Q (ν n) (t n)) atTop (𝓝 (Q ν₀ t₀)) := by
    refine tendsto_of_integral_prod_mul fun f g => ?_
    have h2 (ν : ProbabilityMeasure E) (s : E) :
        ∫ z, f z.1 * g z.2 ∂(Q ν s : Measure (E × E)) = (∫ x, f x ∂(ν : Measure E)) * g s := by
      rw [hQ, integral_map (by fun_prop) (by fun_prop)]
      exact integral_mul_const (g s) _
    simp only [h2]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f).mul
      ((g.continuous.tendsto t₀).comp ht)
  obtain ⟨e, he⟩ : ∃ e : E × E →ᵇ ℂ, ∀ z, e z = Complex.exp (⟪z.1, z.2⟫_ℝ * Complex.I) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => Complex.exp (⟪z.1, z.2⟫_ℝ * Complex.I)) (by fun_prop) 1 fun z => by
        rw [Complex.norm_exp_ofReal_mul_I], fun z => rfl⟩
  have h3 (ν : ProbabilityMeasure E) (s : E) :
      ∫ z, e z ∂(Q ν s : Measure (E × E)) = charFun (ν : Measure E) s := by
    rw [hQ, integral_map (by fun_prop) e.continuous.aestronglyMeasurable, charFun_apply]
    simp only [he]
  have h4 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h1 e
  simpa only [h3] using h4

section Random

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem measurable_charFun_vector {κ : Ω → ProbabilityMeasure E} (hκ : Measurable κ) :
    Measurable fun p : Ω × E => charFun (κ p.1 : Measure E) p.2 := by
  set K : Kernel Ω E := ⟨fun ω => (κ ω : Measure E), measurable_subtypeVal.comp hκ⟩ with hK
  have : IsMarkovKernel K := ⟨fun ω => (κ ω).2⟩
  have h1 : StronglyMeasurable (Function.uncurry fun (p : Ω × E) (x : E) =>
      Complex.exp (⟪x, p.2⟫_ℝ * Complex.I)) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  have h2 := h1.integral_kernel_prod_right (κ := K.comap Prod.fst measurable_fst)
  have h3 : (fun p : Ω × E => charFun (κ p.1 : Measure E) p.2) = fun p : Ω × E =>
      ∫ x : E, Complex.exp (⟪x, p.2⟫_ℝ * Complex.I) ∂(κ p.1 : Measure E) :=
    funext fun p => charFun_apply _
  rw [h3]
  exact h2.measurable



theorem ae_tendsto_of_forall_frequency [FiniteDimensional ℝ E] [SFinite μ]
    {κ : ℕ → Ω → ProbabilityMeasure E} (hκ : ∀ n, Measurable (κ n)) {K : Ω → ProbabilityMeasure E}
    (hK : Measurable K) (h : ∀ t : E, ∀ᵐ ω ∂μ,
      Tendsto (fun n => charFun (κ n ω : Measure E) t) atTop (𝓝 (charFun (K ω : Measure E) t))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => κ n ω) atTop (𝓝 (K ω)) := by
  have := FiniteDimensional.proper ℝ E
  have h1 : MeasurableSet {p : Ω × E | Tendsto (fun n => charFun (κ n p.1 : Measure E) p.2) atTop
      (𝓝 (charFun (K p.1 : Measure E) p.2))} :=
    measurableSet_tendsto_fun (fun n => measurable_charFun_vector (hκ n))
      (measurable_charFun_vector hK)
  have h2 := (Measure.ae_ae_comm (μ := μ) (ν := Measure.addHaar) h1).2 (ae_of_all _ h)
  filter_upwards [h2] with ω hω
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => tendsto_charFun_of_ae_vector hω t

end Random

end Frequencies

end CovarianceLoss.GaussianInterval
