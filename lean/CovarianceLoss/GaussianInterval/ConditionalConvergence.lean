import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Kernel.CondDistrib
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

section CharFun



theorem norm_charFun_sub_sq_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (t s : ℝ) :
    ‖charFun ν t - charFun ν s‖ ^ 2 ≤ 2 * (1 - (charFun ν (t - s)).re) := by
  have hi (r : ℝ) : Integrable (fun x : ℝ => Complex.exp (r * x * Complex.I)) ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hsq (x : ℝ) : ‖Complex.exp (t * x * Complex.I) - Complex.exp (s * x * Complex.I)‖ ^ 2 =
      2 * (1 - (Complex.exp (((t - s : ℝ) : ℂ) * x * Complex.I)).re) := by
    have h1 : Complex.exp (t * x * Complex.I) - Complex.exp (s * x * Complex.I) =
        Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((((t - s) * x : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      push_cast
      congr 2
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
      Complex.normSq_apply, ← Complex.ofReal_mul]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have h2 := Real.sin_sq_add_cos_sq ((t - s) * x)
    linarith [h2, sq (Real.sin ((t - s) * x)), sq (Real.cos ((t - s) * x))]
  have h1 : charFun ν t - charFun ν s =
      ∫ x : ℝ, (Complex.exp (t * x * Complex.I) - Complex.exp (s * x * Complex.I)) ∂ν := by
    rw [charFun_apply_real, charFun_apply_real, integral_sub (hi t) (hi s)]
  have h2 : ConvexOn ℝ Set.univ fun z : ℂ => ‖z‖ ^ 2 :=
    (convexOn_univ_norm (E := ℂ)).pow (fun _ _ => norm_nonneg _) 2
  have h3 : Integrable (fun x : ℝ => (Complex.exp (((t - s : ℝ) : ℂ) * x * Complex.I)).re) ν :=
    (hi (t - s)).re
  have h4 : Integrable (fun x : ℝ =>
      ‖Complex.exp (t * x * Complex.I) - Complex.exp (s * x * Complex.I)‖ ^ 2) ν := by
    simp only [hsq]
    exact ((integrable_const 1).sub h3).const_mul 2
  rw [h1]
  refine (h2.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    ((hi t).sub (hi s)) h4).trans (le_of_eq ?_)
  refine (integral_congr_ae (ae_of_all _ hsq)).trans ?_
  rw [integral_const_mul, integral_sub (integrable_const 1) h3, integral_const, probReal_univ,
    one_smul, charFun_apply_real]
  congr 2
  exact integral_re (hi (t - s))



theorem exists_shift_of_ae {P Q : ℝ → Prop} (h : ∀ᵐ t, P t) (t : ℝ) (hQ : ∀ᶠ r in 𝓝 (0 : ℝ), Q r) :
    ∃ r, P r ∧ P (t + r) ∧ Q r := by
  have h1 : ∀ᵐ r, P r ∧ P (t + r) :=
    h.and ((measurePreserving_add_left volume t).quasiMeasurePreserving.ae h)
  have h2 := mem_closure_iff_frequently.1 (Measure.dense_of_ae h1 (0 : ℝ))
  obtain ⟨r, hr1, hr2⟩ := (h2.and_eventually hQ).exists
  exact ⟨r, hr1.1, hr1.2, hr2⟩



theorem eventually_charFun_shift (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ r in 𝓝 (0 : ℝ),
      2 * (1 - (charFun ν₀ r).re) < δ ^ 2 ∧ ‖charFun ν₀ (t + r) - charFun ν₀ t‖ < δ := by
  have hcont : Continuous (charFun ν₀) := by fun_prop
  have h1 : Continuous fun r => 2 * (1 - (charFun ν₀ r).re) :=
    continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hcont))
  have h2 := h1.tendsto 0
  rw [charFun_zero, probReal_univ, Complex.ofReal_one, Complex.one_re, sub_self, mul_zero] at h2
  have h3 : Continuous fun r => ‖charFun ν₀ (t + r) - charFun ν₀ t‖ :=
    ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).norm
  have h4 := h3.tendsto 0
  rw [add_zero, sub_self, norm_zero] at h4
  exact (h2.eventually (gt_mem_nhds (pow_pos hδ 2))).and (h4.eventually (gt_mem_nhds hδ))




theorem tendsto_charFun_of_ae {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h : ∀ᵐ t, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t))) (t : ℝ) :
    Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_shift_of_ae
    (P := fun t => Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun ν₀ t))) h t
      (eventually_charFun_shift ν₀ t hε4)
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
    have h10 := norm_charFun_sub_sq_le (ν n) (t + r) t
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

end CharFun

variable {Ω : Type*}

section Random

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem measurable_charFun_random {κ : Ω → ProbabilityMeasure ℝ} (hκ : Measurable κ) :
    Measurable fun p : Ω × ℝ => charFun (κ p.1 : Measure ℝ) p.2 := by
  set K : Kernel Ω ℝ := ⟨fun ω => (κ ω : Measure ℝ), measurable_subtypeVal.comp hκ⟩ with hK
  have : IsMarkovKernel K := ⟨fun ω => (κ ω).2⟩
  have h1 : StronglyMeasurable (Function.uncurry fun (p : Ω × ℝ) (x : ℝ) =>
      Complex.exp (p.2 * x * Complex.I)) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  have h2 := h1.integral_kernel_prod_right (κ := K.comap Prod.fst measurable_fst)
  have h3 : (fun p : Ω × ℝ => charFun (κ p.1 : Measure ℝ) p.2) = fun p : Ω × ℝ =>
      ∫ x : ℝ, Complex.exp (p.2 * x * Complex.I) ∂(κ p.1 : Measure ℝ) :=
    funext fun p => charFun_apply_real _
  rw [h3]
  exact h2.measurable



theorem ae_tendsto_of_forall_charFun [SFinite μ] {κ : ℕ → Ω → ProbabilityMeasure ℝ}
    (hκ : ∀ n, Measurable (κ n)) {K : Ω → ProbabilityMeasure ℝ} (hK : Measurable K)
    (h : ∀ t : ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => charFun (κ n ω : Measure ℝ) t) atTop
      (𝓝 (charFun (K ω : Measure ℝ) t))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => κ n ω) atTop (𝓝 (K ω)) := by
  have h1 : MeasurableSet {p : Ω × ℝ | Tendsto (fun n => charFun (κ n p.1 : Measure ℝ) p.2) atTop
      (𝓝 (charFun (K p.1 : Measure ℝ) p.2))} :=
    measurableSet_tendsto_fun (fun n => measurable_charFun_random (hκ n))
      (measurable_charFun_random hK)
  have h2 := (Measure.ae_ae_comm (μ := μ) (ν := volume) h1).2 (ae_of_all _ h)
  filter_upwards [h2] with ω hω
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => tendsto_charFun_of_ae hω t

end Random



structure IsCondLaw {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (X : Ω → ℝ)
    (κ : Ω → ProbabilityMeasure ℝ) : Prop where
  measurable : Measurable[𝒢] κ
  condExp : ∀ B, MeasurableSet B →
    (fun ω => (κ ω : Measure ℝ).real B) =ᵐ[μ] μ[(X ⁻¹' B).indicator fun _ => (1 : ℝ) | 𝒢]



def ConvergesConditionally {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (X : ℕ → Ω → ℝ) (K : Ω → ProbabilityMeasure ℝ) : Prop :=
  ∀ κ : ℕ → Ω → ProbabilityMeasure ℝ, (∀ n, IsCondLaw μ (𝒢 n) (X n) (κ n)) →
    ∀ᵐ ω ∂μ, Tendsto (fun n => κ n ω) atTop (𝓝 (K ω))

section Versions

variable {𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {κ κ' : Ω → ProbabilityMeasure ℝ}

 
theorem IsCondLaw.ae_eq (h : IsCondLaw μ 𝒢 X κ) (h' : IsCondLaw μ 𝒢 X κ') : κ =ᵐ[μ] κ' := by
  have h1 : ∀ᵐ ω ∂μ, ∀ a b : ℚ, (κ ω : Measure ℝ).real (Set.Ioo a b) =
      (κ' ω : Measure ℝ).real (Set.Ioo a b) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      (h.condExp _ measurableSet_Ioo).trans (h'.condExp _ measurableSet_Ioo).symm
  filter_upwards [h1] with ω hω
  refine ProbabilityMeasure.toMeasure_injective (Real.measure_ext_Ioo_rat fun a b => ?_)
  exact (measureReal_eq_measureReal_iff).1 (hω a b)



theorem isCondLaw_condDistrib [IsFiniteMeasure μ] {β : Type*} {mβ : MeasurableSpace β} {Z : Ω → β}
    (hZ : Measurable Z) (hX : AEMeasurable X μ) : IsCondLaw μ (mβ.comap Z) X
      fun ω => ⟨condDistrib X Z μ (Z ω), inferInstance⟩ where
  measurable := (Measurable.subtype_mk (condDistrib X Z μ).measurable).comp (comap_measurable Z)
  condExp B hB := by
    have h1 := condDistrib_ae_eq_condExp (μ := μ) hZ hX.measurable_mk hB
    rw [← condDistrib_congr hX.ae_eq_mk (EventuallyEq.refl _ Z)] at h1
    refine h1.trans (condExp_congr_ae ?_)
    filter_upwards [hX.ae_eq_mk] with ω hω
    have h2 : ω ∈ hX.mk X ⁻¹' B ↔ ω ∈ X ⁻¹' B := by rw [Set.mem_preimage, Set.mem_preimage, hω]
    by_cases h3 : ω ∈ X ⁻¹' B
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h2.2 h3)]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h4 => h3 (h2.1 h4)]

variable [IsFiniteMeasure μ]

 
theorem exists_isCondLaw (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ) : ∃ κ, IsCondLaw μ 𝒢 X κ := by
  have h := isCondLaw_condDistrib (mβ := 𝒢) (Z := id) (measurable_id'' h𝒢) hX
  rw [MeasurableSpace.comap_id] at h
  exact ⟨_, h⟩

 
theorem IsCondLaw.condExp_comp (h : IsCondLaw μ 𝒢 X κ) (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : StronglyMeasurable f) (hfi : Integrable (fun ω => f (X ω)) μ) :
    μ[fun ω => f (X ω) | 𝒢] =ᵐ[μ] fun ω => ∫ x, f x ∂(κ ω : Measure ℝ) := by
  have h1 := isCondLaw_condDistrib (mβ := 𝒢) (Z := id) (measurable_id'' h𝒢) hX
  have h2 := condExp_ae_eq_integral_condDistrib (mβ := 𝒢) (X := id) (measurable_id'' h𝒢) hX hf hfi
  rw [MeasurableSpace.comap_id] at h1 h2
  filter_upwards [h2, h.ae_eq h1] with ω h3 h4
  rw [h3, h4]
  rfl

 
theorem IsCondLaw.condExp_exp (h : IsCondLaw μ 𝒢 X κ) (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ)
    (t : ℝ) : μ[fun ω => Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) | 𝒢] =ᵐ[μ]
      fun ω => charFun (κ ω : Measure ℝ) t := by
  have h1 := h.condExp_comp h𝒢 hX (f := fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I))
    (by fun_prop) (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I]))
  filter_upwards [h1] with ω hω
  rw [hω, charFun_apply_real]
  simp only [Complex.ofReal_mul]

end Versions

section Criterion

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝒢 : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {K K' : Ω → ProbabilityMeasure ℝ}

omit [IsFiniteMeasure μ] in
 
theorem convergesConditionally_iff_of_isCondLaw {κ : ℕ → Ω → ProbabilityMeasure ℝ}
    (hκ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (κ n)) : ConvergesConditionally μ 𝒢 X K ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n => κ n ω) atTop (𝓝 (K ω)) := by
  refine ⟨fun h => h κ hκ, fun h κ' hκ' => ?_⟩
  filter_upwards [h, ae_all_iff.2 fun n => (hκ n).ae_eq (hκ' n)] with ω h1 h2
  exact h1.congr h2

omit [IsFiniteMeasure μ] in
 
theorem ConvergesConditionally.congr_limit (h : ConvergesConditionally μ 𝒢 X K)
    (hK : K =ᵐ[μ] K') : ConvergesConditionally μ 𝒢 X K' := fun κ hκ => by
  filter_upwards [h κ hκ, hK] with ω h1 h2
  rwa [← h2]




theorem convergesConditionally_iff_condExp_exp (h𝒢 : ∀ n, 𝒢 n ≤ m₀)
    (hX : ∀ n, AEMeasurable (X n) μ) (hK : Measurable K) : ConvergesConditionally μ 𝒢 X K ↔
      ∀ t : ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n =>
        (μ[fun ω' => Complex.exp (((t * X n ω' : ℝ) : ℂ) * Complex.I) | 𝒢 n]) ω) atTop
          (𝓝 (charFun (K ω : Measure ℝ) t)) := by
  constructor
  · intro h t
    choose κ hκ using fun n => exists_isCondLaw (h𝒢 n) (hX n)
    filter_upwards [h κ hκ, ae_all_iff.2 fun n => (hκ n).condExp_exp (h𝒢 n) (hX n) t] with ω h1 h2
    exact ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h1) t).congr fun n => (h2 n).symm
  · intro h κ hκ
    refine ae_tendsto_of_forall_charFun (fun n => (hκ n).measurable.mono (h𝒢 n) le_rfl) hK
      fun t => ?_
    filter_upwards [h t, ae_all_iff.2 fun n => (hκ n).condExp_exp (h𝒢 n) (hX n) t] with ω h1 h2
    exact h1.congr h2

end Criterion

end CovarianceLoss.GaussianInterval
