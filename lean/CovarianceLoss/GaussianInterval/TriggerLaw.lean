import CovarianceLoss.GaussianInterval.ExitConvergence
import CovarianceLoss.GaussianInterval.RootMixture
import CovarianceLoss.GaussianInterval.TriggerClock
import CovarianceLoss.GaussianInterval.UrnLimit
import CovarianceLoss.StickLaw
import StatLean.MultipleTesting.ForMathlib.GaussianMoments












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u



noncomputable def triggerLaw (κ η : ℝ) (v : ℝ≥0) : Measure ℝ :=
  rootMixture (betaMeasure κ η) (gaussianReal 0 v)

section Gaussian

variable (v : ℝ≥0)

theorem map_sqrt_mul_gaussianReal :
    (gaussianReal 0 1).map (fun x => √v * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt v.coe_nonneg]

 
theorem lintegral_pow_four_gaussianReal :
    ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(gaussianReal 0 v) = ENNReal.ofReal (3 * v ^ 2) := by
  have h1 : ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(gaussianReal 0 1) = ENNReal.ofReal 3 := by
    rw [← StatLean.MultipleTesting.integral_pow_four_stdGaussian,
      ofReal_integral_eq_lintegral_ofReal]
    · have h2 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
      refine h2.congr (ae_of_all _ fun y => ?_)
      simp only [id, Real.norm_eq_abs]
      rw [Even.pow_abs (by decide)]
    · exact ae_of_all _ fun y => by positivity
  rw [← map_sqrt_mul_gaussianReal v, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 (y : ℝ) : ENNReal.ofReal ((√v * y) ^ 4) =
      ENNReal.ofReal ((v : ℝ) ^ 2) * ENNReal.ofReal (y ^ 4) := by
    have h3 : (√(v : ℝ)) ^ 4 = (v : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
    rw [mul_pow, h3, ENNReal.ofReal_mul (by positivity)]
  simp only [h2]
  rw [lintegral_const_mul _ (by fun_prop), h1, ← ENNReal.ofReal_mul (by positivity), mul_comm]

end Gaussian

section Law

variable {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) (v : ℝ≥0)

theorem ae_betaMeasure_nonneg (κ η : ℝ) : ∀ᵐ u ∂(betaMeasure κ η), (0 : ℝ) ≤ u :=
  (Dirichlet.beta_open_interval κ η).mono fun _ hu => hu.1.le

include hκ hη

theorem lintegral_pow_betaMeasure (m : ℕ) :
    ∫⁻ u, ENNReal.ofReal (u ^ m) ∂(betaMeasure κ η) =
      ENNReal.ofReal ((ascPochhammer ℝ m).eval κ / (ascPochhammer ℝ m).eval (κ + η)) := by
  have := isProbabilityMeasureBeta hκ hη
  rw [← integral_pow_betaMeasure hκ hη m, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound (by fun_prop) 1
      ((Dirichlet.beta_open_interval κ η).mono fun u hu => ?_)
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos hu.1]
    exact pow_le_one₀ hu.1.le hu.2.le
  · filter_upwards [ae_betaMeasure_nonneg κ η] with u hu
    exact pow_nonneg hu m

theorem isProbabilityMeasure_triggerLaw : IsProbabilityMeasure (triggerLaw κ η v) := by
  have := isProbabilityMeasureBeta hκ hη
  exact isProbabilityMeasure_rootMixture _ _

 
theorem integral_sin_triggerLaw (θ φ : ℝ) :
    ∫ z, Real.sin (θ * z + φ) ∂(triggerLaw κ η v) =
      (∫ u, Real.exp (-(θ ^ 2 / 2 * v * (1 - u))) ∂(betaMeasure η κ)) * Real.sin φ := by
  have := isProbabilityMeasureBeta hκ hη
  rw [triggerLaw, integral_sin_rootMixture (ae_betaMeasure_nonneg κ η),
    ← map_one_sub_betaMeasure η κ, integral_map (by fun_prop) (by fun_prop)]

 
theorem lintegral_sq_triggerLaw :
    ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(triggerLaw κ η v) = ENNReal.ofReal (v * (κ / (κ + η))) := by
  have h1 := lintegral_even_pow_rootMixture (gaussianReal 0 v) (ae_betaMeasure_nonneg κ η) 1
  rw [lintegral_pow_betaMeasure hκ hη, mul_one, lintegral_sq_gaussianReal, ascPochhammer_one,
    Polynomial.eval_X, Polynomial.eval_X, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), mul_comm] at h1
  exact h1

 
theorem integral_sq_triggerLaw : ∫ z, z ^ 2 ∂(triggerLaw κ η v) = v * (κ / (κ + η)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg z) (by fun_prop),
    lintegral_sq_triggerLaw hκ hη, ENNReal.toReal_ofReal (by positivity)]

 
theorem lintegral_pow_four_triggerLaw :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂(triggerLaw κ η v) =
      ENNReal.ofReal (3 * v ^ 2 * (κ * (κ + 1) / ((κ + η) * (κ + η + 1)))) := by
  have h1 := lintegral_even_pow_rootMixture (gaussianReal 0 v) (ae_betaMeasure_nonneg κ η) 2
  have h2 (x : ℝ) : (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  rw [lintegral_pow_betaMeasure hκ hη, show 2 * 2 = 4 from rfl, lintegral_pow_four_gaussianReal,
    h2, h2, ← ENNReal.ofReal_mul (by positivity), mul_comm] at h1
  exact h1

 
theorem integral_pow_four_triggerLaw : ∫ z, z ^ 4 ∂(triggerLaw κ η v) =
    3 * v ^ 2 * (κ * (κ + 1) / ((κ + η) * (κ + η + 1))) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity) (by fun_prop),
    lintegral_pow_four_triggerLaw hκ hη, ENNReal.toReal_ofReal (by positivity)]

omit hκ hη in
 
theorem nullSingletonClass_triggerLaw (hv : v ≠ 0) : NullSingletonClass (triggerLaw κ η v) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  exact nullSingletonClass_rootMixture _
    ((Dirichlet.beta_open_interval κ η).mono fun _ hu => hu.1)

end Law

section Errors

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {δ : ι → ℝ} {a : ℝ}

 
theorem tendsto_triggerBound (ha : 0 < a) (θ v B : ℝ) (r : ℕ) (hN : Tendsto N l atTop)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => HarmonicRule.triggerBound a θ v B (δ i) r (N i) + r ^ 2 / (a + N i)) l
      (𝓝 0) := by
  have h1 (C : ℝ) : Tendsto (fun i => C / (a + N i)) l (𝓝 0) :=
    (tendsto_const_div_add_nat (a := a) C).comp hN
  have h2 (C : ℝ) : Tendsto (fun i => C * (√(N i : ℝ) / (a + N i))) l (𝓝 0) :=
    (tendsto_const_mul_sqrt_div ha C).comp hN
  have h3 : Tendsto (fun i => 5 * B ^ 2 / √(a + N i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hN)))
  have h := (((hδ.add h3).const_mul (θ ^ 2 / 2)).add
    (((((h1 (a + r + 1)).const_mul (B ^ 2)).const_mul (θ ^ 2 / 2)).add
      (h1 ((θ ^ 2 / 2 * v) ^ 2))).add (h2 (32 * B ^ 3 * |θ| ^ 3)) |>.add
        (h2 (2 * r * B * |θ|)))).add (h1 ((r : ℝ) ^ 2))
  simpa only [HarmonicRule.triggerBound, triggerError, mul_zero, add_zero] using h

end Errors

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {f : E → ℝ} {B : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E}
  [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ} {l : Filter (Σ n, Fin n → E)} {i : ℕ}
  {v : ℝ≥0}

 
theorem tendsto_integral_clock_pow (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hη : 0 < a * Q₀.real A) (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)
    (hv : Tendsto (fun p : Σ n, Fin n → E => Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2]) l
      (𝓝 v)) (θ φ : ℝ) (r : ℕ) :
    Tendsto (fun p : Σ n, Fin n → E => ∫ ω, terminalClock A k a p.2 ω ^ r *
        (Real.exp (-(θ ^ 2 / 2 * v * terminalClock A k a p.2 ω)) *
          Real.sin (θ * (√p.1 * (pathTerminal ((triggerRule Q₀ ha hA k).future p.1) f p.2 ω -
            (triggerRule Q₀ ha hA k).predictiveMean f p.1 p.2)) + φ))
        ∂(continuation ((triggerRule Q₀ ha hA k).future p.1) p.2)) l
      (𝓝 ((∫ u, u ^ r ∂(betaMeasure (a * Q₀.real A + i) (k - i))) *
        (Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ))) := by
  have hki : (0 : ℝ) < k - i := by
    have h : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  have hηi : 0 < a * Q₀.real A + i := by positivity
  have hδ : Tendsto (fun p : Σ n, Fin n → E =>
      |Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2] - v|) l (𝓝 0) := by
    have h2 := (hv.sub_const (v : ℝ)).abs
    rwa [sub_self, abs_zero] at h2
  rw [integral_pow_betaMeasure hηi hki, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun p => dist_nonneg) ?_
    (tendsto_triggerBound ha θ v B r hN hδ)
  filter_upwards [hi] with p hp
  have h2 := abs_integral_terminalClock_sub_le Q₀ ha hA hf hB hη θ φ v.coe_nonneg r
    (hp.trans_lt hik)
  have h3 : a * Q₀.real A + i + (k - i) = a * Q₀.real A + k := by ring
  rw [Real.dist_eq, h3]
  rw [hp] at h2
  exact h2




theorem tendsto_integral_clock_sin (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hη : 0 < a * Q₀.real A) (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)
    (hv : Tendsto (fun p : Σ n, Fin n → E => Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2]) l
      (𝓝 v)) (θ φ : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun p : Σ n, Fin n → E => ∫ ω, ψ (terminalClock A k a p.2 ω) *
        Real.sin (θ * (√p.1 * (pathTerminal ((triggerRule Q₀ ha hA k).future p.1) f p.2 ω -
          (triggerRule Q₀ ha hA k).predictiveMean f p.1 p.2)) + φ)
        ∂(continuation ((triggerRule Q₀ ha hA k).future p.1) p.2)) l
      (𝓝 ((∫ u, ψ u * Real.exp (-(θ ^ 2 / 2 * v * (1 - u)))
        ∂(betaMeasure (a * Q₀.real A + i) (k - i))) * Real.sin φ)) := by
  have hki : (0 : ℝ) < k - i := by
    have h : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  have hηi : 0 < a * Q₀.real A + i := by positivity
  have := isProbabilityMeasureBeta hηi hki
  exact tendsto_integral_mul_of_tilted_moments (l := l) (Ω := fun _ => ℕ → E)
    (U := fun p => terminalClock A k a p.2)
    (D := fun p ω => Real.sin (θ * (√p.1 * (pathTerminal ((triggerRule Q₀ ha hA k).future p.1) f
      p.2 ω - (triggerRule Q₀ ha hA k).predictiveMean f p.1 p.2)) + φ))
    (fun p => measurable_terminalClock hA ha p.2)
    (fun p => Real.measurable_sin.comp ((((((measurable_pathTerminal_right _ hf p.2).sub_const
      _).const_mul _).const_mul θ).add_const φ)))
    (hi.mono fun p hp ω => terminalClock_mem ha (hp.trans_lt hik) ω)
    (fun p ω => Real.abs_sin_le_one _)
    ((Dirichlet.beta_open_interval _ _).mono fun u hu => ⟨hu.1.le, hu.2.le⟩)
    (Real.abs_sin_le_one φ) (by positivity)
    (tendsto_integral_clock_pow Q₀ ha hA hf hB hη hN hik hi hv θ φ) hψ



theorem tendsto_centredErrorLaw_triggerRule [l.IsCountablyGenerated] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hη : 0 < a * Q₀.real A)
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)
    (hv : Tendsto (fun p : Σ n, Fin n → E => Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2]) l
      (𝓝 v))
    [hmk : ∀ n, IsMarkovKernel ((triggerRule Q₀ ha hA k).terminalLaw f n)]
    [IsProbabilityMeasure (triggerLaw (k - i) (a * Q₀.real A + i) v)] :
    Tendsto (fun p : Σ n, Fin n → E => (centredErrorLaw
        ((triggerRule Q₀ ha hA k).terminalLaw f) p.1 p.2).toProbabilityMeasure) l
      (𝓝 (triggerLaw (k - i) (a * Q₀.real A + i) v).toProbabilityMeasure) := by
  have hki : (0 : ℝ) < k - i := by
    have h : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  refine tendsto_of_tendsto_sin fun θ φ => ?_
  have h1 := tendsto_integral_clock_sin Q₀ ha hA hf hB hη hN hik hi hv θ φ
    (ψ := fun _ => 1) continuous_const
  simp only [one_mul] at h1
  have h2 : ∫ x, Real.sin (θ * x + φ) ∂((triggerLaw (k - i) (a * Q₀.real A + i)
      v).toProbabilityMeasure : Measure ℝ) = _ :=
    integral_sin_triggerLaw hki (by positivity) v θ φ
  rw [h2]
  refine h1.congr fun p => ?_
  have h3 : ((centredErrorLaw ((triggerRule Q₀ ha hA k).terminalLaw f) p.1
      p.2).toProbabilityMeasure : Measure ℝ) =
        centredErrorLaw ((triggerRule Q₀ ha hA k).terminalLaw f) p.1 p.2 := rfl
  rw [h3, centredErrorLaw, integral_map (by fun_prop) (by fun_prop),
    integral_terminalLaw _ ha hf hB, terminalLaw_apply _ hf,
    integral_map (measurable_pathTerminal_right _ hf p.2).aemeasurable (by fun_prop)]
  rfl

 
theorem tendsto_centredErrorLaw_triggerRule' [l.IsCountablyGenerated] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hη : 0 < a * Q₀.real A) {κ η : ℝ} (hκ' : κ = k - i)
    (hη' : η = a * Q₀.real A + i)
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)
    (hv : Tendsto (fun p : Σ n, Fin n → E => Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2]) l
      (𝓝 v))
    [∀ n, IsMarkovKernel ((triggerRule Q₀ ha hA k).terminalLaw f n)]
    [IsProbabilityMeasure (triggerLaw κ η v)] :
    Tendsto (fun p : Σ n, Fin n → E => (centredErrorLaw
        ((triggerRule Q₀ ha hA k).terminalLaw f) p.1 p.2).toProbabilityMeasure) l
      (𝓝 (triggerLaw κ η v).toProbabilityMeasure) := by
  subst hκ' hη'
  exact tendsto_centredErrorLaw_triggerRule Q₀ ha hA hf hB hη hN hik hi hv



theorem tendsto_wassersteinTwo_triggerRule [l.IsCountablyGenerated] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hη : 0 < a * Q₀.real A)
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)
    (hv : Tendsto (fun p : Σ n, Fin n → E => Var[f; (triggerRule Q₀ ha hA k).opinion p.1 p.2]) l
      (𝓝 v)) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo
        (centredErrorLaw ((triggerRule Q₀ ha hA k).terminalLaw f) p.1 p.2)
        (triggerLaw (k - i) (a * Q₀.real A + i) v)) l (𝓝 0) := by
  have hki : (0 : ℝ) < k - i := by
    have h : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  have hηi : 0 < a * Q₀.real A + i := by positivity
  have := isProbabilityMeasure_triggerLaw hki hηi v
  have hmk : ∀ n, IsMarkovKernel ((triggerRule Q₀ ha hA k).terminalLaw f n) :=
    (triggerRule Q₀ ha hA k).isMarkovKernel_terminalLaw hf
  refine tendsto_wassersteinTwo_centredErrorLaw (fourth_moment_le_of_terminalBounds
    ((triggerRule Q₀ ha hA k).terminalBounds ha hf hB))
    (C := (3 * v ^ 2 * ((k - i) * (k - i + 1) / ((k - i + (a * Q₀.real A + i)) *
      (k - i + (a * Q₀.real A + i) + 1)))).toNNReal) ?_
    (tendsto_centredErrorLaw_triggerRule Q₀ ha hA hf hB hη hN hik hi hv)
  exact (lintegral_pow_four_triggerLaw hki hηi v).le

end HarmonicRule

end CovarianceLoss.GaussianInterval
