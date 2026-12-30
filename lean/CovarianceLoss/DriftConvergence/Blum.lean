import CovarianceLoss.DriftConvergence.ConditionalLaw
import CovarianceLoss.PersistentCoverage.AlmostSupermartingale
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.LocalExtr.Rolle



























namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {a : ℝ}



noncomputable def taylorTerm (f : E → ℝ) (a : ℝ) (x y : E) : ℝ :=
  2 / a ^ 2 * (f (x + a • y) - f x - a * fderiv ℝ f x y)

theorem apply_add_smul (ha : a ≠ 0) (x y : E) :
    f (x + a • y) = f x + a * fderiv ℝ f x y + a ^ 2 / 2 * taylorTerm f a x y := by
  rw [taylorTerm]
  field_simp
  ring

 
theorem exists_taylorTerm_eq (hf : ContDiff ℝ 2 f) (ha : a ≠ 0) (x y : E) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      taylorTerm f a x y = fderiv ℝ (fderiv ℝ f) (x + (t * a) • y) y y := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ => x + (t * a) • y) (a • y) t := by
    have h1 := (((hasDerivAt_id t).mul_const a).smul_const y).const_add x
    simpa using h1
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + (t * a) • y))
      (fderiv ℝ f (x + (t * a) • y) (a • y)) t :=
    ((hf.differentiable two_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hl t)
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + (t * a) • y) (a • y))
      (fderiv ℝ (fderiv ℝ f) (x + (t * a) • y) (a • y) (a • y)) t := by
    have h3 := ((hf1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hl t)
    have h4 := h3.clm_apply (hasDerivAt_const t (a • y))
    simpa using h4
  set C : ℝ := f (x + a • y) - f x - a * fderiv ℝ f x y with hC
  have h5 (t : ℝ) : HasDerivAt
      (fun t : ℝ => f (x + (t * a) • y) - f x - t * (a * fderiv ℝ f x y) - C * t ^ 2)
      (fderiv ℝ f (x + (t * a) • y) (a • y) - a * fderiv ℝ f x y - C * (2 * t)) t := by
    have h6 := (((h1 t).sub_const (f x)).sub ((hasDerivAt_id t).mul_const
      (a * fderiv ℝ f x y))).sub ((hasDerivAt_pow 2 t).const_mul C)
    exact h6.congr_deriv (by simp)
  obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero one_pos
    (continuous_iff_continuousAt.2 fun t => (h5 t).continuousAt).continuousOn
    (by simp [hC]) fun t _ => h5 t
  have h7 (t : ℝ) : HasDerivAt
      (fun t : ℝ => fderiv ℝ f (x + (t * a) • y) (a • y) - a * fderiv ℝ f x y - C * (2 * t))
      (fderiv ℝ (fderiv ℝ f) (x + (t * a) • y) (a • y) (a • y) - C * 2) t := by
    have h8 := ((h2 t).sub_const (a * fderiv ℝ f x y)).sub
      (((hasDerivAt_id t).const_mul 2).const_mul C)
    exact h8.congr_deriv (by simp)
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero hs.1
    (continuous_iff_continuousAt.2 fun t => (h7 t).continuousAt).continuousOn
    (by rw [hs0]; simp) fun t _ => h7 t
  refine ⟨t, ⟨ht.1, ht.2.trans hs.2⟩, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at ht0
  rw [taylorTerm, ← hC]
  generalize fderiv ℝ (fderiv ℝ f) (x + (t * a) • y) y y = D at ht0 ⊢
  field_simp
  linarith

end Taylor

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

 
noncomputable def lyapunovDrift (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (meanResponse κ x)

 
theorem integral_apply_add_smul {q : Measure E} [IsProbabilityMeasure q] {f : E → ℝ} {a : ℝ}
    (ha : a ≠ 0) {x : E} (hY : Integrable (fun y => y) q) (hT : Integrable (taylorTerm f a x) q) :
    Integrable (fun y => f (x + a • y)) q ∧
      ∫ y, f (x + a • y) ∂q =
        f x + a * fderiv ℝ f x (∫ y, y ∂q) + a ^ 2 / 2 * ∫ y, taylorTerm f a x y ∂q := by
  have h1 : Integrable (fun y => a * fderiv ℝ f x y) q :=
    ((fderiv ℝ f x).integrable_comp hY).const_mul a
  have h2 : Integrable (fun y => f x + a * fderiv ℝ f x y) q := (integrable_const _).add h1
  have h3 : Integrable (fun y => a ^ 2 / 2 * taylorTerm f a x y) q := hT.const_mul _
  simp only [apply_add_smul ha]
  refine ⟨h2.add h3, ?_⟩
  rw [integral_add h2 h3, integral_add (integrable_const _) h1, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, (fderiv ℝ f x).integral_comp_comm hY]

variable [BorelSpace E] [SecondCountableTopology E]
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

omit [CompleteSpace E] in
theorem measurable_clm_apply {D : E → E →L[ℝ] ℝ} (hD : Continuous D) {M : E → E}
    (hM : Measurable M) : Measurable fun x => D x (M x) := by
  have h1 : Continuous fun p : E × E => D p.1 p.2 :=
    (hD.comp continuous_fst).clm_apply continuous_snd
  exact h1.measurable.comp (g := fun p : E × E => D p.1 p.2) (measurable_id.prodMk hM)

omit [CompleteSpace E] in
theorem measurable_lyapunovDrift (κ : Kernel E E) [IsSFiniteKernel κ] {f : E → ℝ}
    (hf : Continuous (fderiv ℝ f)) : Measurable (lyapunovDrift κ f) :=
  measurable_clm_apply hf (measurable_meanResponse κ)



theorem ae_tendsto_of_blum [IsFiniteMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ]
    (hY : ∀ x, Integrable (fun y => y) (κ x)) (h0 : meanResponse κ 0 = 0)
    {g : ℕ → ℝ} (hg : ∀ n, 0 < g n) (hdiv : ¬ Summable g) (hsq : Summable fun n => g n ^ 2)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (h2 : ∀ x, 0 ≤ f x)
    (h3 : ∀ ε > 0, ∃ δ > 0, ∀ x, ε ≤ ‖x‖ → lyapunovDrift κ f x ≤ -δ)
    (h4 : ∀ ε > 0, ∃ δ > 0, ∀ x, ε ≤ ‖x‖ → δ ≤ |f x - f 0|)
    {V : ℝ} (h5 : ∀ n x, Integrable (taylorTerm f (g n) x) (κ x) ∧
      ∫ y, taylorTerm f (g n) x y ∂(κ x) ≤ V)
    {x y : ℕ → Ω → E} (hx : ∀ n, Measurable (x n)) (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hrec : ∀ n, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω + g n • y n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 0) := by
  have hU (p : E) : lyapunovDrift κ f p ≤ 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [lyapunovDrift, h0, map_zero]
    · obtain ⟨δ, hδ, h⟩ := h3 ‖p‖ (norm_pos_iff.2 hp)
      linarith [h p le_rfl]
  have hUm := measurable_lyapunovDrift κ (hf.continuous_fderiv two_ne_zero)
  have hS := isAlmostSupermartingale_of_kernel (hx := hx) hy
    (T := fun n p => p.1 + g n • p.2) (fun n => by fun_prop) hrec
    (f := fun p => (f p).toNNReal) hf.continuous.measurable.real_toNNReal
    (β := fun _ _ => 0) (ξ := fun n _ => (g n ^ 2 / 2 * max V 0).toNNReal)
    (ζ := fun n p => (g n * -lyapunovDrift κ f p).toNNReal)
    (fun n => measurable_const) (fun n => measurable_const)
    (fun n => (hUm.neg.const_mul (g n)).real_toNNReal)
    fun n p => by
      obtain ⟨h6, h7⟩ := integral_apply_add_smul (hg n).ne' (hY p) (h5 n p).1
      have h8 : ∫⁻ q, ((f (p + g n • q)).toNNReal : ℝ≥0∞) ∂(κ p) =
          ENNReal.ofReal (∫ q, f (p + g n • q) ∂(κ p)) :=
        (ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ fun q => h2 _)).symm
      have h9 : 0 ≤ g n * -lyapunovDrift κ f p := mul_nonneg (hg n).le (neg_nonneg.2 (hU p))
      have h10 : 0 ≤ ∫ q, f (p + g n • q) ∂(κ p) := integral_nonneg fun q => h2 _
      have h11 := mul_le_mul_of_nonneg_left ((h5 n p).2.trans (le_max_left V 0))
        (by positivity : 0 ≤ g n ^ 2 / 2)
      rw [h8, ENNReal.ofReal, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← Real.toNNReal_add h10 h9,
        ← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg h10 h9), h7]
      push_cast
      rw [Real.coe_toNNReal _ (h2 p), Real.coe_toNNReal _ (by positivity), lyapunovDrift,
        meanResponse]
      linarith
  filter_upwards [hS.ae_tendsto] with ω h6
  have hs : Summable fun n => g n ^ 2 / 2 * max V 0 := (hsq.div_const 2).mul_right _
  obtain ⟨⟨l, hl⟩, h7⟩ := h6 summable_zero hs.toNNReal
  have h8 : Tendsto (fun n => f (x n ω)) atTop (𝓝 (l : ℝ)) :=
    (NNReal.tendsto_coe.2 hl).congr fun n => Real.coe_toNNReal _ (h2 _)
  have h9 : Summable fun n => g n * -lyapunovDrift κ f (x n ω) :=
    (NNReal.summable_coe.2 h7).congr fun n =>
      Real.coe_toNNReal _ (mul_nonneg (hg n).le (neg_nonneg.2 (hU _)))
  have h10 (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, ‖x n ω‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := h3 ε hε
    intro hev
    refine PersistentCoverage.not_eventually_le_of_summable_mul (fun n => (hg n).le) hdiv hδ h9 ?_
    filter_upwards [hev] with n hn
    linarith [h _ (not_lt.1 hn)]
  have h11 : (l : ℝ) = f 0 := by
    by_contra hne
    have h12 : 0 < |(l : ℝ) - f 0| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨ε, hε, h13⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt _ h12
    obtain ⟨n, h14, h15⟩ := ((h10 ε hε).and_eventually (Metric.tendsto_nhds.1 h8 _ h12)).exists
    have h16 := h13 (by rwa [dist_zero_right] : dist (x n ω) 0 < ε)
    have h17 := dist_triangle_left (l : ℝ) (f 0) (f (x n ω))
    rw [Real.dist_eq (l : ℝ) (f 0)] at h17
    linarith
  rw [h11] at h8
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := h4 ε hε
  filter_upwards [Metric.tendsto_nhds.1 h8 δ hδ] with n hn
  rw [Real.dist_eq] at hn
  rw [dist_zero_right]
  exact lt_of_not_ge fun hge => (h _ hge).not_gt hn

end Convergence

end CovarianceLoss.DriftConvergence
