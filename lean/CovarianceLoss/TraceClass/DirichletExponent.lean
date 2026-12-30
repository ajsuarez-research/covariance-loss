import CovarianceLoss.TraceClass.DirichletGaussian























namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology

section Exponent

 
noncomputable def gammaExponent (u : ℝ) : ℂ := Complex.log (1 - u * Complex.I) + u * Complex.I

theorem gammaExponent_zero : gammaExponent 0 = 0 := by simp [gammaExponent]

theorem one_le_norm_one_sub (u : ℝ) : 1 ≤ ‖1 - u * Complex.I‖ := by
  have h := Complex.abs_re_le_norm (1 - u * Complex.I)
  simpa using h

theorem abs_le_norm_one_sub (u : ℝ) : |u| ≤ ‖1 - u * Complex.I‖ := by
  have h := Complex.abs_im_le_norm (1 - u * Complex.I)
  simpa using h

theorem hasDerivAt_gammaExponent (u : ℝ) :
    HasDerivAt gammaExponent (u / (1 - u * Complex.I)) u := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I u := by
    simpa using (hasDerivAt_id u).ofReal_comp.mul_const Complex.I
  have h2 : (1 - u * Complex.I) ∈ Complex.slitPlane := Or.inl (by simp)
  have h3 := ((h1.const_sub 1).clog_real h2).add h1
  have h5 : (1 - u * Complex.I) ≠ 0 := Complex.slitPlane_ne_zero h2
  have h4 : -Complex.I / (1 - u * Complex.I) + Complex.I = u / (1 - u * Complex.I) := by
    rw [div_add' _ _ _ h5]
    congr 1
    linear_combination (-(u : ℂ)) * Complex.I_sq
  rwa [h4] at h3

theorem continuous_gammaExponent : Continuous gammaExponent :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_gammaExponent u).continuousAt

 
theorem norm_gammaExponent_sub_le (u v : ℝ) :
    ‖gammaExponent u - gammaExponent v‖ ≤ (|u| + |v|) * |u - v| := by
  refine (convex_Icc (-(|u| + |v|)) (|u| + |v|)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x : ℝ => (x : ℂ) / (1 - x * Complex.I))
    (fun x _ => (hasDerivAt_gammaExponent x).hasDerivWithinAt) (fun x hx => ?_) ?_ ?_
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_self (abs_nonneg _) (one_le_norm_one_sub x)).trans (abs_le.2 hx)
  · exact abs_le.1 (le_add_of_nonneg_left (abs_nonneg u))
  · exact abs_le.1 (le_add_of_nonneg_right (abs_nonneg v))

 
theorem norm_gammaExponent_le (u : ℝ) : ‖gammaExponent u‖ ≤ u ^ 2 := by
  have h := norm_gammaExponent_sub_le u 0
  rwa [gammaExponent_zero, sub_zero, abs_zero, add_zero, sub_zero, abs_mul_abs_self, ← pow_two] at h

 
theorem norm_gammaExponent_sub_sq_le (u : ℝ) :
    ‖gammaExponent u - ((u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ min (u ^ 2) |u| * |u| := by
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ => gammaExponent x - ((x ^ 2 / 2 : ℝ) : ℂ))
      (x ^ 2 * Complex.I / (1 - x * Complex.I)) x := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const 2
    have h3 := (hasDerivAt_gammaExponent x).sub h2.ofReal_comp
    have h5 : (1 - x * Complex.I) ≠ 0 :=
      norm_pos_iff.1 (zero_lt_one.trans_le (one_le_norm_one_sub x))
    have h4 : (x : ℂ) / (1 - x * Complex.I) - x = x ^ 2 * Complex.I / (1 - x * Complex.I) := by
      rw [div_sub' h5]
      congr 1
      ring
    rwa [h4] at h3
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := min (u ^ 2) |u|) (x := 0) (y := u) (fun x _ => (h1 x).hasDerivWithinAt)
    (fun x hx => ?_) ⟨neg_nonpos.2 (abs_nonneg u), abs_nonneg u⟩ (abs_le.1 le_rfl)
  · simpa [gammaExponent_zero] using h
  · have hx' : |x| ≤ |u| := abs_le.2 hx
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have h6 := one_le_norm_one_sub x
    refine le_min ((div_le_self (sq_nonneg _) h6).trans ?_) ?_
    · rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
    · rw [div_le_iff₀ (zero_lt_one.trans_le h6), pow_two]
      exact mul_le_mul hx' (abs_le_norm_one_sub x) (abs_nonneg _) (abs_nonneg _)

 
theorem re_gammaExponent (u : ℝ) : (gammaExponent u).re = Real.log (1 + u ^ 2) / 2 := by
  have h1 : ‖1 - u * Complex.I‖ = √(1 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [gammaExponent, Complex.add_re, Complex.log_re, h1, Real.log_sqrt (by positivity)]
  simp

theorem re_gammaExponent_nonneg (u : ℝ) : 0 ≤ (gammaExponent u).re := by
  rw [re_gammaExponent]
  exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) two_pos.le

 
noncomputable def tailConstant (δ : ℝ) : ℝ := 1 - 2 / (1 + √(1 + δ ^ 2))

theorem tailConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < tailConstant δ := by
  have h1 : 1 < √(1 + δ ^ 2) := by
    rw [Real.lt_sqrt one_pos.le]
    nlinarith [pow_pos hδ 2]
  rw [tailConstant, sub_pos, div_lt_one (by linarith)]
  linarith

 
theorem tailConstant_mul_le {δ x : ℝ} (hx : δ ^ 2 ≤ x) :
    tailConstant δ * x ≤ x - Real.log (1 + x) := by
  have hx0 : 0 ≤ x := (sq_nonneg δ).trans hx
  have h1 : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  have h2 : Real.log (1 + x) = 2 * Real.log √(1 + x) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : √(1 + δ ^ 2) ≤ √(1 + x) := Real.sqrt_le_sqrt (by linarith)
  have h5 := Real.sq_sqrt (by linarith : 0 ≤ 1 + x)
  have h6 : 2 * (√(1 + x) - 1) ≤ 2 / (1 + √(1 + δ ^ 2)) * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h7 : 1 ≤ √(1 + x) := Real.one_le_sqrt.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h7)]
  rw [tailConstant, sub_mul, one_mul, h2]
  linarith

end Exponent

section Tail

variable {E : Type*} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]

 
noncomputable def tailSquare (R : ℝ) (q : Measure E) (g : E → H) : ℝ :=
  ∫ y in {y | R < ‖g y‖}, ‖g y‖ ^ 2 ∂q

theorem tailSquare_nonneg (R : ℝ) (q : Measure E) (g : E → H) : 0 ≤ tailSquare R q g :=
  integral_nonneg fun _ => sq_nonneg _

theorem tailSquare_eq_indicator {g : E → H} (hg : StronglyMeasurable g) (R : ℝ) (q : Measure E) :
    tailSquare R q g = ∫ y, {y | R < ‖g y‖}.indicator (fun y => ‖g y‖ ^ 2) y ∂q :=
  (integral_indicator (measurableSet_lt measurable_const hg.norm.measurable)).symm

end Tail

section Law

variable {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
  [IsProbabilityMeasure q] {g h : E → ℝ}



theorem exists_cells_approx_sq (hi : MemLp g 2 q) (h0 : ∫ y, g y ∂q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : E → Fin N) (b : Fin N → ℝ), Measurable c ∧ ∫ y, b (c y) ∂q = 0 ∧
      ∫ y, (g y - b (c y)) ^ 2 ∂q ≤ ε ^ 2 := by
  obtain ⟨f, hf, hfi⟩ := hi.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  let e := f.range.equivFin
  let c : E → Fin f.range.card := fun y => e ⟨f y, f.mem_range_self y⟩
  have hb (y : E) : ((e.symm (c y) : f.range) : ℝ) = f y := by
    simp only [c, Equiv.symm_apply_apply]
  have hc : Measurable c := measurable_to_countable' fun j => by
    have h1 : c ⁻¹' {j} = f ⁻¹' {((e.symm j : f.range) : ℝ)} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, ← hb y]
      exact ⟨fun h => by rw [h], fun h => e.symm.injective (Subtype.ext h)⟩
    rw [h1]
    exact f.measurableSet_fiber _
  set m := ∫ y, f y ∂q with hm
  have hd : MemLp (fun y => g y - f y) 2 q := hi.sub hfi
  have hd1 : ∫ y, (g y - f y) ∂q = -m := by
    rw [integral_sub (hi.integrable one_le_two) (hfi.integrable one_le_two), h0, zero_sub]
  refine ⟨f.range.card, c, fun j => ((e.symm j : f.range) : ℝ) - m, hc, ?_, ?_⟩
  · simp only [hb]
    rw [integral_sub (hfi.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  · simp only [hb]
    have h2 : ∫ y, (g y - (f y - m)) ^ 2 ∂q = ∫ y, (g y - f y) ^ 2 ∂q - m ^ 2 := by
      have h3 (y : E) : (g y - (f y - m)) ^ 2 =
          ((g y - f y) ^ 2 + 2 * m * (g y - f y)) + m ^ 2 := by ring
      have h4 : Integrable (fun y => (g y - f y) ^ 2) q := hd.integrable_sq
      have h5 : Integrable (fun y => 2 * m * (g y - f y)) q :=
        (hd.integrable one_le_two).const_mul _
      have h6 : Integrable (fun y => (g y - f y) ^ 2 + 2 * m * (g y - f y)) q := h4.add h5
      simp only [h3]
      rw [integral_add h6 (integrable_const _), integral_add h4 h5, integral_const_mul,
        hd1, integral_const, probReal_univ, one_smul]
      ring
    have h6 : ∫ y, (g y - f y) ^ 2 ∂q ≤ ε ^ 2 := by
      have h7 := integral_sq_eq hd
      simp only [Real.norm_eq_abs, sq_abs] at h7
      rw [h7]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_lt_of_lt_ofReal hf).le 2
    rw [h2]
    linarith [sq_nonneg m]

 
noncomputable def meanExponent (s : ℝ) (q : Measure E) (g : E → ℝ) (t : ℝ) : ℂ :=
  -(s * ∫ y, gammaExponent (t * ((√s)⁻¹ * g y)) ∂q)

include hs

theorem sq_scaled (t x : ℝ) : (t * ((√s)⁻¹ * x)) ^ 2 = t ^ 2 * s⁻¹ * x ^ 2 := by
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le]
  ring

omit [IsProbabilityMeasure q] in
theorem integrable_gammaExponent (hi : MemLp g 2 q) (t : ℝ) :
    Integrable (fun y => gammaExponent (t * ((√s)⁻¹ * g y))) q :=
  (hi.integrable_sq.const_mul (t ^ 2 * s⁻¹)).mono'
    (continuous_gammaExponent.comp_aestronglyMeasurable
      ((hi.aestronglyMeasurable.const_mul _).const_mul _))
    (ae_of_all _ fun _ => (norm_gammaExponent_le _).trans (sq_scaled hs _ _).le)

omit [IsProbabilityMeasure q] in
 
theorem re_meanExponent (hi : MemLp g 2 q) (t : ℝ) : (meanExponent s q g t).re =
    -(s / 2 * ∫ y, Real.log (1 + t ^ 2 * s⁻¹ * g y ^ 2) ∂q) := by
  have h1 := Complex.reCLM.integral_comp_comm (integrable_gammaExponent hs q hi t)
  simp only [Complex.reCLM_apply, re_gammaExponent, sq_scaled hs] at h1
  rw [integral_div] at h1
  rw [meanExponent, Complex.neg_re, Complex.re_ofReal_mul, ← h1]
  ring

omit [IsProbabilityMeasure q] in
theorem re_meanExponent_nonpos (hi : MemLp g 2 q) (t : ℝ) : (meanExponent s q g t).re ≤ 0 := by
  rw [re_meanExponent hs q hi, neg_nonpos]
  refine mul_nonneg (by positivity) (integral_nonneg fun y => Real.log_nonneg ?_)
  have h1 : 0 ≤ t ^ 2 * s⁻¹ * g y ^ 2 := by positivity
  linarith

 
theorem charFun_gammaRow_eq_exponent {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) {b : J → ℝ}
    (h0 : ∫ y, b (c y) ∂q = 0) (t : ℝ) :
    charFun ((gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t =
      Complex.exp (meanExponent s q (fun y => b (c y)) t) := by
  have hbm : Measurable fun y => b (c y) := (measurable_of_countable b).comp hc
  have hbi : MemLp (fun y => b (c y)) 2 q :=
    MemLp.of_bound hbm.aestronglyMeasurable (∑ j, |b j|) (ae_of_all _ fun y =>
      Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ (c y)))
  have h1 : Integrable (fun y => ((t * ((√s)⁻¹ * b (c y)) : ℝ) : ℂ) * Complex.I) q :=
    (((hbi.integrable one_le_two).const_mul _).const_mul t).ofReal.mul_const _
  have h2 : ∫ y, ((t * ((√s)⁻¹ * b (c y)) : ℝ) : ℂ) * Complex.I ∂q = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, integral_const_mul, h0,
      mul_zero, mul_zero, Complex.ofReal_zero, zero_mul]
  have h3 (y : E) : Complex.log (1 - (t * ((√s)⁻¹ * b (c y)) : ℝ) * Complex.I) =
      gammaExponent (t * ((√s)⁻¹ * b (c y))) -
        ((t * ((√s)⁻¹ * b (c y)) : ℝ) : ℂ) * Complex.I := by
    rw [gammaExponent, add_sub_cancel_right]
  rw [charFun_gammaRow hs q hc b t, meanExponent]
  simp only [h3]
  rw [integral_sub (integrable_gammaExponent hs q hbi t) h1, h2, sub_zero]

omit [IsProbabilityMeasure q] in


theorem norm_meanExponent_sub_le (hg : MemLp g 2 q) (hh : MemLp h 2 q) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hgh : ∫ y, (g y - h y) ^ 2 ∂q ≤ ε ^ 2) :
    ‖meanExponent s q g t - meanExponent s q h t‖ ≤
      t ^ 2 * (ε * ∫ y, g y ^ 2 ∂q + ε + ε ^ 2) := by
  have hd : Integrable (fun y => (g y - h y) ^ 2) q := (hg.sub hh).integrable_sq
  have h1 (y : E) : ‖gammaExponent (t * ((√s)⁻¹ * g y)) - gammaExponent (t * ((√s)⁻¹ * h y))‖ ≤
      t ^ 2 * s⁻¹ * (ε * g y ^ 2 + (ε⁻¹ + 1) * (g y - h y) ^ 2) := by
    refine (norm_gammaExponent_sub_le _ _).trans ?_
    have hr : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hs.le]
    have h2 : (|t * ((√s)⁻¹ * g y)| + |t * ((√s)⁻¹ * h y)|) *
        |t * ((√s)⁻¹ * g y) - t * ((√s)⁻¹ * h y)| =
          t ^ 2 * s⁻¹ * ((|g y| + |h y|) * |g y - h y|) := by
      rw [← mul_sub, ← mul_sub]
      simp only [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg s)]
      rw [← hr, ← sq_abs t]
      ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : |h y| ≤ |g y| + |g y - h y| := by
      have := abs_sub_abs_le_abs_sub (h y) (g y)
      rw [abs_sub_comm] at this
      linarith
    have h4 : 2 * (|g y| * |g y - h y|) ≤ ε * g y ^ 2 + ε⁻¹ * (g y - h y) ^ 2 := by
      have h5 : 0 ≤ ε⁻¹ * (ε * |g y| - |g y - h y|) ^ 2 := by positivity
      have h6 : ε⁻¹ * (ε * |g y| - |g y - h y|) ^ 2 =
          ε * |g y| ^ 2 - 2 * (|g y| * |g y - h y|) + ε⁻¹ * |g y - h y| ^ 2 := by
        field_simp
        ring
      rw [h6, sq_abs, sq_abs] at h5
      linarith
    have h7 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (g y - h y))
    have h8 : |g y - h y| * |g y - h y| = (g y - h y) ^ 2 := by rw [abs_mul_abs_self, pow_two]
    nlinarith
  have h2 : Integrable (fun y => t ^ 2 * s⁻¹ * (ε * g y ^ 2 + (ε⁻¹ + 1) * (g y - h y) ^ 2)) q :=
    ((hg.integrable_sq.const_mul ε).add (hd.const_mul _)).const_mul _
  have h3 := norm_integral_le_of_norm_le h2 (ae_of_all q h1)
  rw [integral_const_mul, integral_add (hg.integrable_sq.const_mul ε) (hd.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_gammaExponent hs q hg t) (integrable_gammaExponent hs q hh t)] at h3
  have h4 : meanExponent s q g t - meanExponent s q h t =
      -(s * (∫ y, gammaExponent (t * ((√s)⁻¹ * g y)) ∂q -
        ∫ y, gammaExponent (t * ((√s)⁻¹ * h y)) ∂q)) := by
    rw [meanExponent, meanExponent]
    ring
  rw [h4, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left h3 hs.le).trans ?_
  have h5 : (ε⁻¹ + 1) * ∫ y, (g y - h y) ^ 2 ∂q ≤ ε + ε ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hgh (by positivity)).trans (le_of_eq ?_)
    field_simp
  calc s * (t ^ 2 * s⁻¹ * (ε * ∫ y, g y ^ 2 ∂q + (ε⁻¹ + 1) * ∫ y, (g y - h y) ^ 2 ∂q))
      = t ^ 2 * (ε * ∫ y, g y ^ 2 ∂q + (ε⁻¹ + 1) * ∫ y, (g y - h y) ^ 2 ∂q) := by
        field_simp
    _ ≤ t ^ 2 * (ε * ∫ y, g y ^ 2 ∂q + ε + ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        linarith

 
theorem lintegral_abs_stickLaw_le_sqrt (hg : Measurable g) (hi : MemLp g 2 q)
    (h0 : ∫ y, g y ∂q = 0) :
    ∫⁻ p : ProbabilityMeasure E, ENNReal.ofReal |√s * ∫ y, g y ∂(p : Measure E)|
      ∂(stickLaw s hs q) ≤ ENNReal.ofReal √(∫ y, g y ^ 2 ∂q) := by
  have hm : Measurable fun p : ProbabilityMeasure E => √s * ∫ y, g y ∂(p : Measure E) :=
    (measurable_mean hg).const_mul _
  have h1 : Integrable (fun p : ProbabilityMeasure E =>
      (√s * ∫ y, g y ∂(p : Measure E)) ^ 2) (stickLaw s hs q) := by
    have h2 := (memLp_dirichletLaw hs q hg.stronglyMeasurable hi).integrable_sq
    rw [dirichletLaw, integrable_map_measure (by fun_prop)
      (measurable_scaledMean s hg.stronglyMeasurable q).aemeasurable] at h2
    simpa only [Function.comp_def, id_eq, h0, sub_zero, smul_eq_mul] using h2
  have h2 : ∫⁻ p : ProbabilityMeasure E, ENNReal.ofReal ((√s * ∫ y, g y ∂(p : Measure E)) ^ 2)
      ∂(stickLaw s hs q) ≤ ENNReal.ofReal (∫ y, g y ^ 2 ∂q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun p => sq_nonneg _),
      integral_sq_stickLaw q hs hg hi h0]
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (integral_nonneg fun y => sq_nonneg _) ?_)
    rw [div_le_one (by positivity)]
    linarith
  have h3 := lintegral_abs_mul_le (μ := stickLaw s hs q) hm (measurable_const (a := (1 : ℝ)))
  simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h3
  refine h3.trans ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow]




theorem norm_charFun_stickLaw_sub_exponent_le (hg : Measurable g) (hi : MemLp g 2 q)
    (h0 : ∫ y, g y ∂q = 0) (t : ℝ) :
    ‖charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        √s * ∫ y, g y ∂(p : Measure E)) t - Complex.exp (meanExponent s q g t)‖ ≤
      |t| * √((∫ y, g y ^ 2 ∂q) / s) := by
  set v := ∫ y, g y ^ 2 ∂q with hv
  let F : ℝ → ℝ := fun ε => |t| * ε + |t| * √(((1 + ε) * v + (ε + ε ^ 2)) / s) +
    t ^ 2 * (ε * v + ε + ε ^ 2)
  have hF : Continuous F := by fun_prop
  have hF0 : F 0 = |t| * √(v / s) := by simp [F]
  rw [← hF0]
  refine ge_of_tendsto ((hF.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto F (𝓝[>] 0) _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  obtain ⟨N, c, b, hc, hb0, hgb⟩ := exists_cells_approx_sq q hi h0 hε
  have hbm : Measurable fun y => b (c y) := (measurable_of_countable b).comp hc
  have hbi : MemLp (fun y => b (c y)) 2 q :=
    MemLp.of_bound hbm.aestronglyMeasurable (∑ j, |b j|) (ae_of_all _ fun y =>
      Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ (c y)))
  have hd : MemLp (fun y => g y - b (c y)) 2 q := hi.sub hbi
  have hd0 : ∫ y, (g y - b (c y)) ∂q = 0 := by
    rw [integral_sub (hi.integrable one_le_two) (hbi.integrable one_le_two), h0, hb0, sub_zero]
  have hae {f : E → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 q) :
      ∀ᵐ p : ProbabilityMeasure E ∂(stickLaw s hs q), Integrable f (p : Measure E) := by
    have h1 : MemLp f 2 (evaluation E ∘ₘ stickLaw s hs q) := by rwa [evaluation_comp_stickLaw]
    exact (ae_memLp hf.stronglyMeasurable h1).mono fun p hp => MemLp.integrable one_le_two hp
  have e1 := norm_charFun_map_sub_le (μ := stickLaw s hs q)
    (X := fun p : ProbabilityMeasure E => √s * ∫ y, g y ∂(p : Measure E))
    (Y := fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E))
    ((measurable_mean hg).const_mul _) ((measurable_mean hbm).const_mul _) (δ := ε) hε.le (by
      have h1 : ∀ᵐ p : ProbabilityMeasure E ∂(stickLaw s hs q),
          ENNReal.ofReal |√s * ∫ y, g y ∂(p : Measure E) - √s * ∫ y, b (c y) ∂(p : Measure E)| =
            ENNReal.ofReal |√s * ∫ y, (g y - b (c y)) ∂(p : Measure E)| := by
        filter_upwards [hae hg hi, hae hbm hbi] with p hp1 hp2
        rw [integral_sub hp1 hp2, mul_sub]
      rw [lintegral_congr_ae h1]
      refine (lintegral_abs_stickLaw_le_sqrt hs q (hg.sub hbm) hd hd0).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt hgb) t
  have e2 := norm_charFun_ratio_sub_le hs q hc hb0 t
  rw [charFun_gammaRow_eq_exponent hs q hc hb0 t] at e2
  have e3 := (norm_exp_sub_exp_le (re_meanExponent_nonpos hs q hbi t)
    (re_meanExponent_nonpos hs q hi t)).trans (le_of_eq (norm_sub_rev _ _))
  have e4 := e3.trans (norm_meanExponent_sub_le hs q hi hbi t hε hgb)
  have hw : ∫ y, b (c y) ^ 2 ∂q ≤ (1 + ε) * v + (ε + ε ^ 2) := by
    have h1 (y : E) : b (c y) ^ 2 ≤ (1 + ε) * g y ^ 2 + (1 + ε⁻¹) * (g y - b (c y)) ^ 2 := by
      have h2 : 0 ≤ ε⁻¹ * (ε * g y + (g y - b (c y))) ^ 2 := by positivity
      have h3 : ε⁻¹ * (ε * g y + (g y - b (c y))) ^ 2 =
          ε * g y ^ 2 + 2 * g y * (g y - b (c y)) + ε⁻¹ * (g y - b (c y)) ^ 2 := by
        field_simp
        ring
      nlinarith
    have h2 : ∫ y, b (c y) ^ 2 ∂q ≤
        ∫ y, ((1 + ε) * g y ^ 2 + (1 + ε⁻¹) * (g y - b (c y)) ^ 2) ∂q :=
      integral_mono hbi.integrable_sq
        ((hi.integrable_sq.const_mul (1 + ε)).add (hd.integrable_sq.const_mul (1 + ε⁻¹))) h1
    refine h2.trans ?_
    rw [integral_add (hi.integrable_sq.const_mul _) (hd.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hgb (by positivity)).trans (le_of_eq ?_))
    field_simp
    ring
  have e2' : |t| * √((∫ y, b (c y) ^ 2 ∂q) / s) ≤
      |t| * √(((1 + ε) * v + (ε + ε ^ 2)) / s) := by gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Complex.exp (meanExponent s q (fun y => b (c y)) t)) _).trans (add_le_add ?_ e4)
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
      √s * ∫ y, b (c y) ∂(p : Measure E)) t) _).trans (add_le_add e1 (e2.trans e2'))

omit [IsProbabilityMeasure q] in


theorem norm_meanExponent_add_le (hg : Measurable g) (hi : MemLp g 2 q) (t : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ‖meanExponent s q g t - ((-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) : ℝ) : ℂ)‖ ≤
      |t| ^ 3 * δ * ∫ y, g y ^ 2 ∂q + t ^ 2 * tailSquare (δ * √s) q g := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hA : MeasurableSet {y | δ * √s < ‖g y‖} := measurableSet_lt measurable_const hg.norm
  let k : E → ℝ := {y | δ * √s < ‖g y‖}.indicator fun y => ‖g y‖ ^ 2
  have hk : Integrable k q := by
    have h1 : Integrable (fun y => ‖g y‖ ^ 2) q := hi.integrable_norm_pow two_ne_zero
    exact h1.indicator hA
  have h1 (y : E) : ‖gammaExponent (t * ((√s)⁻¹ * g y)) -
      (((t * ((√s)⁻¹ * g y)) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        s⁻¹ * (|t| ^ 3 * δ * g y ^ 2 + t ^ 2 * k y) := by
    set u := t * ((√s)⁻¹ * g y) with hu
    have h2 : u ^ 2 = s⁻¹ * (t ^ 2 * g y ^ 2) := by
      rw [hu, sq_scaled hs]
      ring
    have h3 : |u| = |t| * ((√s)⁻¹ * |g y|) := by
      rw [hu, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs')]
    refine (norm_gammaExponent_sub_sq_le u).trans ?_
    by_cases hy : δ * √s < ‖g y‖
    · have h4 : k y = g y ^ 2 := by
        refine (indicator_of_mem (s := {y | δ * √s < ‖g y‖}) hy _).trans ?_
        rw [Real.norm_eq_abs, sq_abs]
      have h5 : min (u ^ 2) |u| * |u| ≤ u ^ 2 := by
        rw [← sq_abs u, pow_two |u|]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      refine h5.trans ?_
      rw [h2, h4]
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have h4 : k y = 0 := indicator_of_notMem (s := {y | δ * √s < ‖g y‖}) hy _
      have h5 : min (u ^ 2) |u| * |u| ≤ u ^ 2 * |u| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      have h6 : |u| ≤ |t| * δ := by
        rw [h3]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        rw [inv_mul_le_iff₀ hs', mul_comm]
        exact le_of_not_gt hy
      refine h5.trans ((mul_le_mul_of_nonneg_left h6 (sq_nonneg u)).trans (le_of_eq ?_))
      rw [h2, h4, ← sq_abs t]
      ring
  have h2 : Integrable (fun y => s⁻¹ * (|t| ^ 3 * δ * g y ^ 2 + t ^ 2 * k y)) q :=
    ((hi.integrable_sq.const_mul _).add (hk.const_mul _)).const_mul _
  have h3 := norm_integral_le_of_norm_le h2 (ae_of_all q h1)
  have h4 : Integrable (fun y => (((t * ((√s)⁻¹ * g y)) ^ 2 / 2 : ℝ) : ℂ)) q := by
    simp only [sq_scaled hs]
    exact ((hi.integrable_sq.const_mul _).div_const 2).ofReal
  rw [integral_const_mul, integral_add (hi.integrable_sq.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_gammaExponent hs q hi t) h4, integral_complex_ofReal] at h3
  have h5 : ∫ y, (t * ((√s)⁻¹ * g y)) ^ 2 / 2 ∂q = s⁻¹ * (t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) := by
    simp only [sq_scaled hs]
    rw [integral_div, integral_const_mul]
    ring
  have h6 : meanExponent s q g t - ((-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) : ℝ) : ℂ) =
      -(s * (∫ y, gammaExponent (t * ((√s)⁻¹ * g y)) ∂q -
        ((s⁻¹ * (t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) : ℝ) : ℂ))) := by
    have h7 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [meanExponent]
    push_cast
    field_simp
    ring
  rw [h5] at h3
  rw [h6, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
    tailSquare_eq_indicator hg.stronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left h3 hs.le).trans (le_of_eq ?_)
  rw [mul_inv_cancel_left₀ hs.ne']

omit [IsProbabilityMeasure q] in
 
theorem tail_le_meanExponent (hg : Measurable g) (hi : MemLp g 2 q) {δ : ℝ} (hδ : 0 < δ) :
    tailConstant δ * tailSquare (δ * √s) q g ≤
      ∫ y, g y ^ 2 ∂q + 2 * (meanExponent s q g 1).re := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hA : MeasurableSet {y | δ * √s < ‖g y‖} := measurableSet_lt measurable_const hg.norm
  have hl : Integrable (fun y => Real.log (1 + 1 ^ 2 * s⁻¹ * g y ^ 2)) q := by
    have hm : Measurable fun y => Real.log (1 + 1 ^ 2 * s⁻¹ * g y ^ 2) :=
      Real.measurable_log.comp (by fun_prop)
    refine (hi.integrable_sq.const_mul s⁻¹).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have h1 : 0 ≤ s⁻¹ * g y ^ 2 := by positivity
    rw [one_pow, one_mul, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s⁻¹ * g y ^ 2)
    linarith
  rw [re_meanExponent hs q hi, tailSquare_eq_indicator hg.stronglyMeasurable,
    ← integral_const_mul]
  have h1 : ∫ y, g y ^ 2 ∂q + 2 * -(s / 2 * ∫ y, Real.log (1 + 1 ^ 2 * s⁻¹ * g y ^ 2) ∂q) =
      ∫ y, (g y ^ 2 - s * Real.log (1 + 1 ^ 2 * s⁻¹ * g y ^ 2)) ∂q := by
    rw [integral_sub hi.integrable_sq (hl.const_mul s), integral_const_mul]
    ring
  rw [h1]
  have h2 : Integrable (fun y => {y | δ * √s < ‖g y‖}.indicator (fun y => ‖g y‖ ^ 2) y) q := by
    have h3 : Integrable (fun y => ‖g y‖ ^ 2) q := hi.integrable_norm_pow two_ne_zero
    exact h3.indicator hA
  refine integral_mono (h2.const_mul _) (hi.integrable_sq.sub (hl.const_mul s)) fun y => ?_
  beta_reduce
  have h3 : 0 ≤ s⁻¹ * g y ^ 2 := by positivity
  rw [one_pow, one_mul]
  by_cases hy : δ * √s < ‖g y‖
  · rw [indicator_of_mem (s := {y | δ * √s < ‖g y‖}) hy, Real.norm_eq_abs, sq_abs]
    have h4 : δ ^ 2 ≤ s⁻¹ * g y ^ 2 := by
      have h5 : (δ * √s) ^ 2 ≤ g y ^ 2 := by
        rw [← sq_abs (g y)]
        exact pow_le_pow_left₀ (by positivity) hy.le 2
      rw [mul_pow, Real.sq_sqrt hs.le] at h5
      rw [le_inv_mul_iff₀ hs]
      linarith
    have h5 := mul_le_mul_of_nonneg_left (tailConstant_mul_le h4) hs.le
    have h6 : s * (tailConstant δ * (s⁻¹ * g y ^ 2)) = tailConstant δ * g y ^ 2 := by
      field_simp
    have h7 : s * (s⁻¹ * g y ^ 2 - Real.log (1 + s⁻¹ * g y ^ 2)) =
        g y ^ 2 - s * Real.log (1 + s⁻¹ * g y ^ 2) := by
      field_simp
    rwa [h6, h7] at h5
  · rw [indicator_of_notMem (s := {y | δ * √s < ‖g y‖}) hy, mul_zero, sub_nonneg]
    have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s⁻¹ * g y ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h4 hs.le
    refine h5.trans (le_of_eq ?_)
    field_simp
    ring

end Law

end CovarianceLoss.TraceClass
