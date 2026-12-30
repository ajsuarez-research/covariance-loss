import CovarianceLoss.Dirichlet.GammaZero
import Mathlib.Probability.Moments.ComplexMGF












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet (gammaMeasure0)
open scoped ENNReal NNReal Topology

theorem integral_gammaMeasure_one {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ x, g x ∂(gammaMeasure a 1) =
      (Real.Gamma a)⁻¹ * ∫ x in Ioi 0, x ^ (a - 1) * Real.exp (-x) * g x := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ x : ℝ, (gammaPDF a 1 x).toReal • g x = (Ioi (0 : ℝ)).indicator
      (fun x => (Real.Gamma a)⁻¹ * (x ^ (a - 1) * Real.exp (-x) * g x)) x := by
    filter_upwards [h0] with x hx
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos x), smul_eq_mul]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [gammaPDFReal, ite_eq_right (not_le.2 h), zero_mul,
        indicator_of_notMem (notMem_Ioi.2 h.le)]
    · rw [gammaPDFReal, ite_eq_left h.le, indicator_of_mem (mem_Ioi.2 h), Real.one_rpow, one_mul]
      ring
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), integral_congr_ae h1,
    integral_indicator measurableSet_Ioi, integral_const_mul]

theorem Gamma_add_nat_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a + n ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h, ih, ascPochhammer_succ_eval]
    ring

 
theorem integral_pow_gammaMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x, x ^ n ∂(gammaMeasure a 1) = (ascPochhammer ℝ n).eval a := by
  have h1 : ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-x) * x ^ n =
      ∫ x in Ioi (0 : ℝ), x ^ (a + n - 1) * Real.exp (-(1 * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [show a + n - 1 = a - 1 + n by ring, Real.rpow_add hx, Real.rpow_natCast, one_mul]
    ring
  rw [integral_gammaMeasure_one ha, h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity)
    one_pos, div_one, Real.one_rpow, one_mul, Gamma_add_nat_eq ha]
  have := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

theorem integral_pow_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∫ x, x ^ n ∂(gammaMeasure0 a 1) = (ascPochhammer ℝ n).eval a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl, integral_dirac]
    cases n with
    | zero => simp
    | succ n => simp [ascPochhammer_ne_zero_eval_zero]
  · rw [gammaMeasure0, ite_eq_right h.ne', integral_pow_gammaMeasure h]

 
theorem mgf_gammaMeasure_one {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    mgf id (gammaMeasure a 1) t = (1 / (1 - t)) ^ a := by
  have h1 : ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-x) * Real.exp (t * x) =
      ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-((1 - t) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [mgf]
  simp only [id_eq]
  rw [integral_gammaMeasure_one ha, h1, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (sub_pos.2 ht)]
  have := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

theorem Iio_subset_integrableExpSet_gammaMeasure {a : ℝ} (ha : 0 < a) :
    Iio 1 ⊆ integrableExpSet id (gammaMeasure a 1) := by
  intro t ht
  have h1 := mgf_gammaMeasure_one ha (mem_Iio.1 ht)
  by_contra h2
  have h3 : mgf id (gammaMeasure a 1) t = 0 := integral_undef h2
  have h4 : 0 < (1 / (1 - t)) ^ a := Real.rpow_pos_of_pos (one_div_pos.2 (sub_pos.2 ht)) a
  rw [← h1, h3] at h4
  exact lt_irrefl _ h4

theorem complexMGF_gammaMeasure {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < 1) :
    complexMGF id (gammaMeasure a 1) z = Complex.exp (-a * Complex.log (1 - z)) := by
  set U : Set ℂ := {z | z.re < 1} with hU
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have h1 : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure a 1)) U := by
    refine analyticOnNhd_complexMGF.mono fun w hw => ?_
    exact interior_maximal (Iio_subset_integrableExpSet_gammaMeasure ha) isOpen_Iio hw
  have h2 : AnalyticOnNhd ℂ (fun z => Complex.exp (-a * Complex.log (1 - z))) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hUo
    have h3 : 1 - w ∈ Complex.slitPlane := by
      refine Or.inl ?_
      rw [Complex.sub_re, Complex.one_re]
      exact sub_pos.2 hw
    exact ((((differentiableAt_const 1).sub differentiableAt_id).clog h3).const_mul
      _).cexp.differentiableWithinAt
  have hconn : IsPreconnected U :=
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have h4 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), complexMGF id (gammaMeasure a 1) w =
      Complex.exp (-a * Complex.log (1 - w)) := by
    have h5 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 hx
    refine h5.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x hx
    have h6 : 0 < 1 - x := sub_pos.2 hx
    rw [complexMGF_ofReal, mgf_gammaMeasure_one ha hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log h6.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      one_div, Real.rpow_def_of_pos (inv_pos.2 h6), Real.log_inv]
    congr 2
    ring
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hconn
    (by rw [hU, mem_ofPred_eq, Complex.zero_re]; exact one_pos) h4 hz

 
theorem charFun_gammaMeasure {a : ℝ} (ha : 0 < a) (t : ℝ) :
    charFun (gammaMeasure a 1) t = Complex.exp (-a * Complex.log (1 - t * Complex.I)) := by
  rw [← complexMGF_id_mul_I, complexMGF_gammaMeasure ha (by simp)]

theorem charFun_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    charFun (gammaMeasure0 a 1) t = Complex.exp (-a * Complex.log (1 - t * Complex.I)) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl, charFun_dirac]
    simp
  · rw [gammaMeasure0, ite_eq_right h.ne', charFun_gammaMeasure h]

end CovarianceLoss.GaussianInterval
