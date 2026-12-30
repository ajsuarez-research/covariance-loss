import CovarianceLoss.ContinuationLimit.StepVariance
import CovarianceLoss.ContinuationLimit.VectorPath
import CovarianceLoss.FeatureLaws
import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.IntegrableContinuation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Steps

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History X E k × E) E} [∀ k, IsMarkovKernel (r k)] {s B : ℝ} {f : E → ℝ}

 
theorem pathVariance_eq (hq : HarmonicSteps q r s) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (h : X) (k : ℕ) (y : ℕ → E) :
    pathMean q (fun x => f x ^ 2) h k y - pathMean q f h k y ^ 2 - pathStepLoss q r f h k y =
      Var[fun x => ∫ z, f z ∂(r k (withStart h k y, x)); q k (withStart h k y)] := by
  obtain ⟨h1, -, h2, -⟩ := invariant_variance (hq.invariant k (withStart h k y))
    (memLp_two_of_abs_le hf hB)
  have h3 : kernelLoss (q k (withStart h k y)) ((r k).sectR (withStart h k y)) f =
      pathStepLoss q r f h k y :=
    integral_congr_ae (ae_of_all _ fun x =>
      featureVariance_eq_variance (memLp_two_of_abs_le hf hB))
  have h4 : featureVariance (q k (withStart h k y)) f =
      pathMean q (fun x => f x ^ 2) h k y - pathMean q f h k y ^ 2 := by
    simp only [featureVariance, Real.norm_eq_abs, sq_abs, pathMean]
  rw [← h3, h2, ← h4, sub_sub_cancel, featureVariance_eq_variance h1]
  rfl

end Steps

section GaussianError



theorem tendsto_gaussianError_of_ratio {s : ℕ → ℝ} {m : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) * (s j + 1)⁻¹) atTop (𝓝 1)) (t B η : ℝ) :
    Tendsto (fun j => HarmonicPath.gaussianError t B (s j) 0 η (m j)) atTop
      (𝓝 (Real.exp (t ^ 2 / 2 * B ^ 2) * (t ^ 2 / 2 * η))) := by
  have h1 : Tendsto (fun j => (√(s j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)
  have hc : Continuous fun p : ℝ × ℝ => Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (2 * B * p.1) + t ^ 4 * (2 * B * p.1) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (5 * B ^ 2 * p.1 + 2 * 0 + (B ^ 2 * (1 - p.2) + η))) := by
    fun_prop
  have h2 := (hc.tendsto (0, 1)).comp (h1.prodMk_nhds hr)
  have h3 : Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (2 * B * 0) + t ^ 4 * (2 * B * 0) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (5 * B ^ 2 * 0 + 2 * 0 + (B ^ 2 * (1 - 1) + η))) =
      Real.exp (t ^ 2 / 2 * B ^ 2) * (t ^ 2 / 2 * η) := by ring
  rw [← h3]
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply, HarmonicPath.gaussianError, div_eq_mul_inv]

end GaussianError

section Rule

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

 
noncomputable def smoothedVariance (R : HarmonicRule E a) (f : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  Var[fun y => ∫ z, f z ∂(R.smoothing n (x, y)); R.opinion n x]

theorem smoothedVariance_mem (R : HarmonicRule E a) {f : E → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    0 ≤ smoothedVariance R f n x ∧ smoothedVariance R f n x ≤ B ^ 2 := by
  refine ⟨variance_nonneg _ _, variance_le_sq_of_abs_le ?_ fun y => abs_integral_le_of_abs_le hB⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := R.smoothing n)).measurable.comp
    measurable_prodMk_left

variable [StandardBorelSpace E] [Nonempty E]





theorem integral_abs_smoothedVariance_sub_le (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {Ψ : E → G} (hΨ : StronglyMeasurable Ψ) {C : ℝ}
    (hC : ∀ y, ‖Ψ y‖ ≤ C) {ψ : G} {δ ε v : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (hvB : v ≤ B ^ 2) (n : ℕ) (x : Fin n → E) (hx : ‖∫ z, Ψ z ∂R.opinion n x - ψ‖ ≤ δ / 2) (k : ℕ)
    (hloc : ∀ z : Fin (n + k) → E, ‖∫ w, Ψ w ∂R.opinion (n + k) z - ψ‖ ≤ δ →
      |smoothedVariance R f (n + k) z - v| ≤ ε) :
    ∫ y, |smoothedVariance R f (n + k) (Fin.append x (samplePrefix k y)) - v|
        ∂(continuation (R.future n) x) ≤ ε + B ^ 2 * (16 * C ^ 2 / (a + n) / δ ^ 2) := by
  have hs : 0 < a + n := by positivity
  obtain ⟨A, hA⟩ : ∃ A : Set (ℕ → E), A = {y | δ / 2 ≤
    ‖pathVector (R.future n) Ψ x k y - ∫ z, Ψ z ∂(R.future n 0 (start x))‖} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact measurableSet_le measurable_const
      (((stronglyMeasurable_pathVector hΨ x k).mono ((futureFiltration E x).le k)).sub
        stronglyMeasurable_const).norm.measurable
  have h1 (y : ℕ → E) : |smoothedVariance R f (n + k) (Fin.append x (samplePrefix k y)) - v| ≤
      ε + A.indicator (fun _ => B ^ 2) y := by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      obtain ⟨h2, h3⟩ := smoothedVariance_mem R hf hB (n + k) (Fin.append x (samplePrefix k y))
      rw [abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hy, add_zero]
      refine hloc _ ?_
      rw [hA, Set.mem_ofPred_eq, not_le, R.future_zero] at hy
      have h2 := norm_add_le (pathVector (R.future n) Ψ x k y - ∫ z, Ψ z ∂R.opinion n x)
        (∫ z, Ψ z ∂R.opinion n x - ψ)
      rw [sub_add_sub_cancel] at h2
      have h3 : pathVector (R.future n) Ψ x k y =
          ∫ w, Ψ w ∂R.opinion (n + k) (Fin.append x (samplePrefix k y)) := rfl
      rw [h3] at h2 hy
      linarith
  have hi : Integrable (A.indicator fun _ => B ^ 2) (continuation (R.future n) x) :=
    (integrable_const _).indicator hAm
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_const ε).add hi) (ae_of_all _ h1)).trans ?_
  have h2 := integral_add (integrable_const (μ := continuation (R.future n) x) ε) hi
  rw [integral_indicator hAm, setIntegral_const, integral_const, probReal_univ, one_smul,
    smul_eq_mul] at h2
  refine h2.le.trans (add_le_add le_rfl ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
  rw [hA]
  refine (measureReal_le_norm_pathVector_sub (R.harmonicSteps n) hs hΨ hC x k
    (half_pos hδ)).trans (le_of_eq ?_)
  rw [div_pow]
  field_simp
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Φ : E → F} {B : ℝ}

 
noncomputable def errorLaw (R : HarmonicRule E a) (Φ : E → F) (m n : ℕ) (x : Fin n → E) :
    Measure F :=
  (continuation (R.future n) x).map fun y =>
    √m • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology F] in
theorem measurable_scaledError (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ) (m n : ℕ)
    (x : Fin n → E) :
    Measurable fun y => √m • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x) :=
  ((R.stronglyMeasurable_terminalFeature hΦ n x).measurable.sub_const _).const_smul _

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology F] in
theorem isProbabilityMeasure_errorLaw (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ) (m n : ℕ)
    (x : Fin n → E) : IsProbabilityMeasure (errorLaw R Φ m n x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledError R hΦ m n x).aemeasurable).2
    inferInstance

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology F] in
 
theorem errorLaw_self (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw Φ n x : Measure F) = errorLaw R Φ n n x := by
  have := isProbabilityMeasure_errorLaw R hΦ n n x
  exact Measure.coe_toProbabilityMeasure _




theorem norm_charFun_errorLaw_sub_le (R : HarmonicRule E a) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {m n : ℕ} (hm : (m : ℝ) ≤ a + n) (x : Fin n → E) (t : F) {v η : ℝ}
    (hv : 0 ≤ v) (hvB : v ≤ (‖t‖ * B) ^ 2)
    (hη : ∀ k, ∫ y, |smoothedVariance R (fun z => ⟪t, Φ z⟫) (n + k)
      (Fin.append x (samplePrefix k y)) - v| ∂(continuation (R.future n) x) ≤ η) :
    ‖charFun (errorLaw R Φ m n x) t - (Real.exp (-(v / 2)) : ℂ)‖ ≤
      HarmonicPath.gaussianError 1 (‖t‖ * B) (a + n) 0 η m := by
  have hs : 0 < a + n := by positivity
  have hf : Measurable fun z => ⟪t, Φ z⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hfB := abs_inner_le_of_norm_le hB t
  have hi (p : Measure E) [IsProbabilityMeasure p] : Integrable Φ p := integrable_of_norm_le hΦ hB p
  have hp := (R.harmonicSteps n).harmonicPath hs.le hf hfB x
  have hlim : ∀ᵐ y ∂(continuation (R.future n) x),
      Tendsto (fun k => pathMean (R.future n) (fun z => ⟪t, Φ z⟫) x k y) atTop
        (𝓝 ⟪t, R.terminalFeature Φ n x y⟫) := by
    filter_upwards [R.tendsto_terminalFeature ha n x hΦ (hi _)] with y hy
    refine ((tendsto_const_nhds (x := t)).inner hy).congr fun k => ?_
    exact (integral_inner (hi _) t).symm
  have h1 := norm_integral_cexp_terminal_sub_le hp hs hlim hm hv hvB (η := η) (fun k => by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) (hη k)
    simp only
    rw [pathVariance_eq (R.harmonicSteps n) hf hfB x k y]
    rfl) 1
  rw [one_pow, one_div, inv_mul_eq_div] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 2
  rw [errorLaw, charFun_apply, integral_map (measurable_scaledError R hΦ m n x).aemeasurable
    (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [real_inner_smul_left, real_inner_comm, inner_sub_right, R.future_zero, one_mul,
    integral_inner (hi _) t]

 
theorem lintegral_errorLaw_pow_four_le (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {m n : ℕ} (hm : (m : ℝ) ≤ a + n)
    (x : Fin n → E) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(errorLaw R Φ m n x) ≤ ((64 * B ^ 4).toNNReal : ℝ≥0) := by
  have hs : 0 < a + n := by positivity
  have hlim : ∀ᵐ y ∂(continuation (R.future n) x),
      Tendsto (fun k => pathVector (R.future n) Φ x k y - ∫ z, Φ z ∂(R.future n 0 (start x))) atTop
        (𝓝 (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)) := by
    filter_upwards [R.tendsto_terminalFeature ha n x hΦ (integrable_of_norm_le hΦ hB _)] with y hy
    rw [R.future_zero]
    exact hy.sub_const _
  have h0 := boundedMartingale_pathVector (R.harmonicSteps n) hs.le hΦ hB x
  have h1 := h0.lintegral_limit_pow_four_le hlim (A := 4 * B ^ 2 / (a + n))
    (HarmonicPath.sum_mean_bound_le hs)
  have hg : Measurable fun z : F => ENNReal.ofReal (‖z‖ ^ 4) :=
    (measurable_norm.pow_const 4).ennreal_ofReal
  rw [errorLaw, lintegral_map hg (measurable_scaledError R hΦ m n x)]
  have h2 (y : ℕ → E) : ENNReal.ofReal
      (‖√(m : ℝ) • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 4) =
        ENNReal.ofReal ((m : ℝ) ^ 2) *
          ENNReal.ofReal (‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 4) := by
    have h3 : √(m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, h3]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (m : ℝ) ^ 2 ≤ (a + n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
  calc (m : ℝ) ^ 2 * (4 * (4 * B ^ 2 / (a + n)) ^ 2)
      = (m : ℝ) ^ 2 / (a + n) ^ 2 * (64 * B ^ 4) := by
        rw [div_pow]
        ring
    _ ≤ 1 * (64 * B ^ 4) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 h5) (by positivity)
    _ = 64 * B ^ 4 := one_mul _

end Rule

end CovarianceLoss.ContinuationLimit
