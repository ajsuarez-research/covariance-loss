import CovarianceLoss.Intervention.CellDrift
import Mathlib.Probability.Moments.Covariance















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

section Conditional

variable {E : Type*} [MeasurableSpace E] {Q P : Measure E} [IsProbabilityMeasure Q]
  [IsProbabilityMeasure P] {ψ : E → ℝ} {A : Set E} {δ : ℝ}

omit [IsProbabilityMeasure Q] in
theorem integrable_exp_of_withDensity (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) :
    Integrable (fun y => Real.exp (ψ y)) Q := by
  refine ⟨(Real.measurable_exp.comp hψ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP]
  exact measure_lt_top _ _

omit [IsProbabilityMeasure Q] in
theorem integrable_exp_cond (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hQA : Q A ≠ 0) :
    Integrable (fun y => Real.exp (ψ y)) Q[|A] :=
  (integrable_exp_of_withDensity hψ hP).restrict.smul_measure (ENNReal.inv_ne_top.2 hQA)

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
 
theorem integral_exp_cond (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A) :
    ∫ y, Real.exp (ψ y) ∂Q[|A] = P.real A / Q.real A := by
  have h1 : ∫ y in A, Real.exp (ψ y) ∂Q = P.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun y => Real.exp (ψ y))
      (ae_of_all _ fun y => (Real.exp_pos _).le)
      (Real.measurable_exp.comp hψ).aestronglyMeasurable, Measure.real, hP, withDensity_apply _ hA]
  rw [ProbabilityTheory.cond, integral_smul_measure, h1, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]
  rfl

theorem integral_exp_cond_pos (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hQA : Q A ≠ 0) :
    0 < ∫ y, Real.exp (ψ y) ∂Q[|A] := by
  have := cond_isProbabilityMeasure hQA
  exact integral_exp_pos (integrable_exp_cond hψ hP hQA)

 
theorem cond_eq_withDensity (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A)
    (hQA : Q A ≠ 0) :
    P[|A] = Q[|A].withDensity fun y =>
      ENNReal.ofReal (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂Q[|A]) := by
  have hρ := integral_exp_cond_pos hψ hP hQA
  have hm : Measurable fun y => ENNReal.ofReal (Real.exp (ψ y)) :=
    (Real.measurable_exp.comp hψ).ennreal_ofReal
  have hq : 0 < Q.real A := ENNReal.toReal_pos hQA (measure_ne_top _ _)
  have hp : 0 < P.real A := by
    rw [integral_exp_cond hψ hP hA] at hρ
    exact (div_pos_iff_of_pos_right hq).1 hρ
  have h1 : (fun y => ENNReal.ofReal (Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂Q[|A])) =
      (Q A * (P A)⁻¹) • fun y => ENNReal.ofReal (Real.exp (ψ y)) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hρ.le),
      integral_exp_cond hψ hP hA, inv_div, ENNReal.ofReal_div_of_pos hp,
      ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _),
      div_eq_mul_inv]
  have h2 : P.restrict A = (Q.restrict A).withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)) := by
    rw [hP, restrict_withDensity hA]
  rw [h1, withDensity_smul _ hm, ProbabilityTheory.cond, ProbabilityTheory.cond, h2,
    withDensity_smul_measure, smul_smul, mul_comm (Q A), mul_assoc,
    ENNReal.mul_inv_cancel hQA (measure_ne_top _ _), mul_one]

 
theorem half_tvDist_cond_eq (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A)
    (hQA : Q A ≠ 0) :
    tvDist P[|A] Q[|A] / 2 =
      ∫ y, max (1 - Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂Q[|A]) 0 ∂Q[|A] := by
  have := cond_isProbabilityMeasure hQA
  have hρ := integral_exp_cond_pos hψ hP hQA
  set ρ := ∫ z, Real.exp (ψ z) ∂Q[|A] with hρdef
  have hi : Integrable (fun y => Real.exp (ψ y) / ρ) Q[|A] :=
    (integrable_exp_cond hψ hP hQA).div_const ρ
  have hi1 : Integrable (fun y => 1 - Real.exp (ψ y) / ρ) Q[|A] := (integrable_const _).sub hi
  have hi2 : Integrable (fun y => max (1 - Real.exp (ψ y) / ρ) 0) Q[|A] :=
    hi1.sup (integrable_zero _ _ _)
  have h0 : ∫ y, (1 - Real.exp (ψ y) / ρ) ∂Q[|A] = 0 := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_div, ← hρdef, div_self hρ.ne', sub_self]
  have h1 := tvDist_withDensity_self_eq_integral (μ := Q[|A])
    (f := fun y => ENNReal.ofReal (Real.exp (ψ y) / ρ)) ?_
  · rw [cond_eq_withDensity hψ hP hA hQA, h1]
    have h2 (y : E) : |1 - (ENNReal.ofReal (Real.exp (ψ y) / ρ)).toReal| =
        2 * max (1 - Real.exp (ψ y) / ρ) 0 - (1 - Real.exp (ψ y) / ρ) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hρ.le)]
      rcases le_total 0 (1 - Real.exp (ψ y) / ρ) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
    simp only [h2]
    rw [integral_sub (hi2.const_mul 2) hi1, h0, integral_const_mul]
    ring
  · refine ⟨((Real.measurable_exp.comp hψ).div_const ρ).ennreal_ofReal.aestronglyMeasurable, ?_⟩
    have h3 := hi.2
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y => div_nonneg (Real.exp_pos _).le hρ.le)] at h3
    simpa [HasFiniteIntegral] using h3

 
theorem exp_neg_le_ratio (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A)
    (hQA : Q A ≠ 0) (hδ : ∀ y ∈ A, ∀ z ∈ A, |ψ z - ψ y| ≤ δ) {y : E} (hy : y ∈ A) :
    Real.exp (-δ) ≤ Real.exp (ψ y) / ∫ z, Real.exp (ψ z) ∂Q[|A] := by
  have := cond_isProbabilityMeasure hQA
  rw [le_div_iff₀ (integral_exp_cond_pos hψ hP hQA), ← integral_const_mul]
  have h1 : ∫ z, Real.exp (-δ) * Real.exp (ψ z) ∂Q[|A] ≤ ∫ _, Real.exp (ψ y) ∂Q[|A] := by
    refine integral_mono_ae ((integrable_exp_cond hψ hP hQA).const_mul _) (integrable_const _) ?_
    filter_upwards [ae_cond_mem hA] with z hz
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hδ y hy z hz)).2])
  simpa using h1



theorem half_tvDist_cond_le (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A)
    (hQA : Q A ≠ 0) (hδ : ∀ y ∈ A, ∀ z ∈ A, |ψ z - ψ y| ≤ δ) :
    tvDist P[|A] Q[|A] / 2 ≤ 1 - Real.exp (-δ) := by
  have := cond_isProbabilityMeasure hQA
  have hδ0 : 0 ≤ δ := by
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hQA
    exact (abs_nonneg _).trans (hδ y hy y hy)
  have h0 : 0 ≤ 1 - Real.exp (-δ) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hδ0)
    linarith
  rw [half_tvDist_cond_eq hψ hP hA hQA]
  refine (integral_mono_of_nonneg (g := fun _ => 1 - Real.exp (-δ))
    (ae_of_all _ fun y => le_max_right _ _) (integrable_const _) ?_).trans_eq (by simp)
  filter_upwards [ae_cond_mem hA] with y hy
  exact max_le (by linarith [exp_neg_le_ratio hψ hP hA hQA hδ hy]) h0

theorem one_sub_exp_neg_le (δ : ℝ) : 1 - Real.exp (-δ) ≤ δ := by
  linarith [Real.add_one_le_exp (-δ)]



theorem integral_cond_sub_eq_covariance (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hA : MeasurableSet A)
    (hQA : Q A ≠ 0) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∫ y, f y ∂P[|A] = (∫ y, f y * Real.exp (ψ y) ∂Q[|A]) / ∫ y, Real.exp (ψ y) ∂Q[|A] ∧
      ∫ y, f y ∂Q[|A] - ∫ y, f y ∂P[|A] =
        -cov[f, fun y => Real.exp (ψ y); Q[|A]] / ∫ y, Real.exp (ψ y) ∂Q[|A] := by
  have := cond_isProbabilityMeasure hQA
  have hρ := integral_exp_cond_pos hψ hP hQA
  have hr := integrable_exp_cond hψ hP hQA
  set ρ := ∫ z, Real.exp (ψ z) ∂Q[|A] with hρdef
  have hfi : Integrable f Q[|A] := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hfr : Integrable (fun y => f y * Real.exp (ψ y)) Q[|A] :=
    hr.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hB)
  have h1 : ∫ y, f y ∂P[|A] = (∫ y, f y * Real.exp (ψ y) ∂Q[|A]) / ρ := by
    have hm : Measurable fun y => ENNReal.ofReal (Real.exp (ψ y) / ρ) :=
      ((Real.measurable_exp.comp hψ).div_const ρ).ennreal_ofReal
    rw [cond_eq_withDensity hψ hP hA hQA, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hρ.le), smul_eq_mul]
    ring
  refine ⟨h1, ?_⟩
  have h2 : cov[f, fun y => Real.exp (ψ y); Q[|A]] =
      ∫ y, f y * Real.exp (ψ y) ∂Q[|A] - (∫ y, f y ∂Q[|A]) * ρ := by
    have h3 (y : E) : (f y - ∫ z, f z ∂Q[|A]) * (Real.exp (ψ y) - ρ) =
        f y * Real.exp (ψ y) - f y * ρ - (∫ z, f z ∂Q[|A]) * (Real.exp (ψ y) - ρ) := by ring
    have hi1 : Integrable (fun y => f y * ρ) Q[|A] := hfi.mul_const ρ
    have hi2 : Integrable (fun y => f y * Real.exp (ψ y) - f y * ρ) Q[|A] := hfr.sub hi1
    have hi3 : Integrable (fun y => (∫ z, f z ∂Q[|A]) * (Real.exp (ψ y) - ρ)) Q[|A] :=
      (hr.sub (integrable_const ρ)).const_mul _
    rw [covariance]
    simp only [← hρdef, h3]
    rw [integral_sub hi2 hi3, integral_sub hfr hi1, integral_mul_const, integral_const_mul,
      integral_sub hr (integrable_const ρ), integral_const, probReal_univ, one_smul, ← hρdef,
      sub_self, mul_zero, sub_zero]
  rw [h1, h2, neg_sub, sub_div, mul_div_cancel_right₀ _ hρ.ne']

end Conditional

section Oscillation

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Φ : E → H} {A : Set E} {c : ℝ}

omit [MeasurableSpace E] in


theorem exists_abs_sub_le_half {f : E → ℝ} (hA : A.Nonempty)
    (hc : ∀ y ∈ A, ∀ z ∈ A, f z - f y ≤ c) : ∃ m, ∀ y ∈ A, |f y - m| ≤ c / 2 := by
  have hne : (f '' A).Nonempty := hA.image f
  obtain ⟨y₀, hy₀⟩ := hA
  have hb : BddAbove (f '' A) := ⟨f y₀ + c, by
    rintro _ ⟨z, hz, rfl⟩
    linarith [hc y₀ hy₀ z hz]⟩
  have hb' : BddBelow (f '' A) := ⟨f y₀ - c, by
    rintro _ ⟨z, hz, rfl⟩
    linarith [hc z hz y₀ hy₀]⟩
  have h1 : sSup (f '' A) - c ≤ sInf (f '' A) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have h2 : sSup (f '' A) ≤ f y + c := by
      refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      linarith [hc y hy z hz]
    linarith
  refine ⟨(sSup (f '' A) + sInf (f '' A)) / 2, fun y hy => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [csInf_le hb' (Set.mem_image_of_mem f hy)]
  · linarith [le_csSup hb (Set.mem_image_of_mem f hy)]



theorem norm_integral_sub_le_oscillation (hΦ : StronglyMeasurable Φ) (hA : MeasurableSet A)
    (hμ : ∀ᵐ y ∂μ, y ∈ A) (hν : ∀ᵐ y ∂ν, y ∈ A) (hc : ∀ y ∈ A, ∀ z ∈ A, ‖Φ z - Φ y‖ ≤ c) :
    ‖∫ y, Φ y ∂μ - ∫ y, Φ y ∂ν‖ ≤ c * (tvDist μ ν / 2) := by
  obtain ⟨y₀, hy₀⟩ := hμ.exists
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc y₀ hy₀ y₀ hy₀)
  have hi {p : Measure E} [IsProbabilityMeasure p] (hp : ∀ᵐ y ∂p, y ∈ A) : Integrable Φ p := by
    refine Integrable.of_bound hΦ.aestronglyMeasurable (‖Φ y₀‖ + c) (hp.mono fun y hy => ?_)
    calc ‖Φ y‖ = ‖Φ y₀ + (Φ y - Φ y₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Φ y₀‖ + ‖Φ y - Φ y₀‖ := norm_add_le _ _
      _ ≤ ‖Φ y₀‖ + c := by linarith [hc y₀ hy₀ y hy]
  set D := ∫ y, Φ y ∂μ - ∫ y, Φ y ∂ν with hD
  rcases eq_or_ne D 0 with h0 | h0
  · rw [h0, norm_zero]
    exact mul_nonneg hc0 (div_nonneg tvDist_nonneg zero_le_two)
  have hD0 : 0 < ‖D‖ := norm_pos_iff.2 h0
  set u : H := ‖D‖⁻¹ • D with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm h0
  have hf : StronglyMeasurable fun y => ⟪u, Φ y⟫ := stronglyMeasurable_const.inner hΦ
  obtain ⟨m, hm⟩ := exists_abs_sub_le_half (f := fun y => ⟪u, Φ y⟫) ⟨y₀, hy₀⟩ (c := c)
    fun y hy z hz => by
      rw [← inner_sub_right]
      refine (real_inner_le_norm _ _).trans ?_
      rw [hu1, one_mul]
      exact hc y hy z hz
  set g : E → ℝ := A.indicator fun y => ⟪u, Φ y⟫ - m with hg
  have hgm : StronglyMeasurable g := (hf.sub stronglyMeasurable_const).indicator hA
  have hgb (y : E) : ‖g y‖ ≤ c / 2 := by
    by_cases hy : y ∈ A
    · rw [hg, Set.indicator_of_mem hy]
      exact hm y hy
    · rw [hg, Set.indicator_of_notMem hy, norm_zero]
      linarith
  have hgi {p : Measure E} [IsProbabilityMeasure p] (hp : ∀ᵐ y ∂p, y ∈ A) :
      ∫ y, g y ∂p = ⟪u, ∫ y, Φ y ∂p⟫ - m := by
    have h1 : ∫ y, g y ∂p = ∫ y, (⟪u, Φ y⟫ - m) ∂p := integral_congr_ae (hp.mono fun y hy => by
      rw [hg, Set.indicator_of_mem hy])
    have h2 : Integrable (fun y => ⟪u, Φ y⟫) p := (hi hp).const_inner u
    have h3 : ∫ y, ⟪u, Φ y⟫ ∂p = ⟪u, ∫ y, Φ y ∂p⟫ := integral_inner (hi hp) u
    rw [h1, integral_sub h2 (integrable_const m), h3, integral_const, probReal_univ, one_smul]
  have h2 := norm_integral_sub_le_tvDist (P := μ) (Q := ν) hgm hgb
  rw [hgi hμ, hgi hν, sub_sub_sub_cancel_right, ← inner_sub_right, ← hD, hu, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hD0.ne', norm_norm] at h2
  linarith

end Oscillation

end CovarianceLoss.Intervention
