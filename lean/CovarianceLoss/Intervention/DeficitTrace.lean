import CovarianceLoss.Intervention.FutureLoss
import CovarianceLoss.ZeroLossLaw













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

section CauchySchwarz

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]

 
theorem integral_norm_mul_norm_le {Y W : Ω → H} (hY : MemLp Y 2 μ) (hW : MemLp W 2 μ) :
    ∫ ω, ‖Y ω‖ * ‖W ω‖ ∂μ ≤ √(∫ ω, ‖Y ω‖ ^ 2 ∂μ) * √(∫ ω, ‖W ω‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa using hY) (by simpa using hW)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

end CauchySchwarz

section Deficit

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {u : ℝ}

 
theorem featureVariance_smul_add (hΦ : MemLp Φ 2 q) (t : ℝ) (c : H) :
    featureVariance q (fun x => t • Φ x + c) = t ^ 2 * featureVariance q Φ := by
  have hi := hΦ.integrable one_le_two
  have h1 : MemLp (fun x => t • Φ x + c) 2 q := (hΦ.const_smul t).add (memLp_const c)
  have h2 : Integrable (fun x => t • Φ x) q := hi.smul t
  rw [featureVariance_eq h1, featureVariance_eq hΦ, integral_add h2 (integrable_const c),
    integral_smul, integral_const, probReal_univ, one_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

 
theorem integral_refresh (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    {K : Kernel E E}
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y + ENNReal.ofReal u • q) (x : E) :
    ∫ y, Φ y ∂K x = (1 - u) • Φ x + u • ∫ y, Φ y ∂q := by
  have h2 : Integrable Φ (Measure.dirac x) := integrable_dirac' hsm eNorm_lt_top
  rw [hK x, integral_add_measure (h2.smul_measure ENNReal.ofReal_ne_top)
    ((hΦ.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hsm, ENNReal.toReal_ofReal (sub_nonneg.2 h1),
    ENNReal.toReal_ofReal h0]

 
theorem kernelLoss_refresh (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) {K : Kernel E E} [IsMarkovKernel K]
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y + ENNReal.ofReal u • q) :
    kernelLoss q K Φ = (2 * u - u ^ 2) * featureVariance q Φ := by
  have hM : Kernel.const E q ∘ₘ q = q := by simp
  have hKq : K ∘ₘ q = q := comp_eq_of_mixture (Kernel.const E q) h0 h1 hM hK
  rw [(invariant_variance hKq hΦ).2.2.1]
  simp only [integral_refresh hsm hΦ h0 h1 hK, featureVariance_smul_add hΦ]
  ring

section Operator

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem featureCovariance_smul_add (hΦ : MemLp Φ 2 q) (t : ℝ) (c : H) :
    featureCovariance q (fun x => t • Φ x + c) = t ^ 2 • featureCovariance q Φ := by
  have h1 : MemLp (fun x => t • Φ x + c) 2 q := (hΦ.const_smul t).add (memLp_const c)
  have hd (v : H) : ⟪featureCovariance q (fun x => t • Φ x + c) v, v⟫ =
      t ^ 2 * ⟪featureCovariance q Φ v, v⟫ := by
    rw [featureCovariance_diagonal h1, featureCovariance_diagonal hΦ,
      ← featureVariance_smul_add (hΦ.const_inner (𝕜 := ℝ) v) t ⟪v, c⟫]
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [smul_apply, real_inner_smul_left, real_polarize _ (featureCovariance_positive q _) v w,
    real_polarize _ (featureCovariance_positive q Φ) v w, hd, hd, hd]
  ring



theorem kernelDeficit_refresh (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) {K : Kernel E E} [IsMarkovKernel K]
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y + ENNReal.ofReal u • q) :
    kernelDeficit q K Φ = (2 * u - u ^ 2) • featureCovariance q Φ := by
  rw [kernelDeficit]
  simp only [integral_refresh hsm hΦ h0 h1 hK, featureCovariance_smul_add hΦ]
  module

end Operator

 
theorem norm_sq_sub_norm_step_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ} (h0 : 0 ≤ u) (Y Z : H) :
    ‖Y‖ ^ 2 - ‖Y + u • (Z - Y)‖ ^ 2 ≤ 2 * u * (‖Y‖ * ‖Z - Y‖) := by
  have h1 := abs_le.1 (abs_real_inner_le_norm Y (Z - Y))
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h1.1 h0, sq_nonneg (‖u‖ * ‖Z - Y‖)]




theorem kernelLoss_mixture_chain (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) {M K : Kernel E E} [IsMarkovKernel M] [IsMarkovKernel K] (hM : M ∘ₘ q = q)
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y + ENNReal.ofReal u • M y) :
    let Y := fun x => Φ x - ∫ y, Φ y ∂q
    let Z := fun x => (∫ y, Φ y ∂M x) - ∫ y, Φ y ∂q
    ∫ x, ‖Y x‖ ^ 2 ∂q = featureVariance q Φ ∧
    ∫ x, ‖Z x‖ ^ 2 ∂q ≤ ∫ x, ‖Y x‖ ^ 2 ∂q ∧
    kernelLoss q K Φ = ∫ x, ‖Y x‖ ^ 2 ∂q - ∫ x, ‖Y x + u • (Z x - Y x)‖ ^ 2 ∂q ∧
    kernelLoss q K Φ ≤ 2 * u * (√(∫ x, ‖Y x‖ ^ 2 ∂q) * √(∫ x, ‖Z x - Y x‖ ^ 2 ∂q)) ∧
    2 * u * (√(∫ x, ‖Y x‖ ^ 2 ∂q) * √(∫ x, ‖Z x - Y x‖ ^ 2 ∂q)) ≤ 4 * u * featureVariance q Φ ∧
    ∀ B, (∀ x, ‖Φ x‖ ≤ B) → 4 * u * featureVariance q Φ ≤ 4 * B ^ 2 * u := by
  intro Y Z
  have hKq : K ∘ₘ q = q := comp_eq_of_mixture M h0 h1 hM hK
  have hi1 := hΦ.integrable one_le_two
  obtain ⟨hT, -, hT1, -, -⟩ := invariant_variance hKq hΦ
  obtain ⟨hS, -, hS1, hS2, -⟩ := invariant_variance hM hΦ
  have hT0 : ∫ x, ∫ y, Φ y ∂K x ∂q = ∫ y, Φ y ∂q := invariant_average hKq hi1
  have hS0 : ∫ x, ∫ y, Φ y ∂M x ∂q = ∫ y, Φ y ∂q := invariant_average hM hi1
  have hi : ∀ᵐ x ∂q, Integrable Φ (M x) :=
    Measure.ae_integrable_of_integrable_comp (by rwa [hM])
  have hY2 : MemLp Y 2 q := hΦ.sub (memLp_const _)
  have hZ2 : MemLp Z 2 q := hS.sub (memLp_const _)
  have hW2 : MemLp (fun x => Z x - Y x) 2 q := hZ2.sub hY2
  have hTS : ∀ᵐ x ∂q, (∫ y, Φ y ∂K x) - ∫ y, Φ y ∂q = Y x + u • (Z x - Y x) := by
    filter_upwards [hi] with x hx
    have h2 : Integrable Φ (Measure.dirac x) := integrable_dirac' hsm eNorm_lt_top
    rw [hK x, integral_add_measure (h2.smul_measure ENNReal.ofReal_ne_top)
      (hx.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hsm, ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]
    simp only [Y, Z]
    module
  have hYW2 : MemLp (fun x => Y x + u • (Z x - Y x)) 2 q := hY2.add (hW2.const_smul u)
  have hVY : ∫ x, ‖Y x‖ ^ 2 ∂q = featureVariance q Φ := (featureVariance_eq hΦ).symm
  have hVZ : ∫ x, ‖Z x‖ ^ 2 ∂q = featureVariance q (fun x => ∫ y, Φ y ∂M x) := by
    rw [featureVariance_eq hS, hS0]
  have hVW : featureVariance q (fun x => ∫ y, Φ y ∂K x) = ∫ x, ‖Y x + u • (Z x - Y x)‖ ^ 2 ∂q := by
    rw [featureVariance_eq hT, hT0]
    exact integral_congr_ae (hTS.mono fun x hx => congrArg (fun z => ‖z‖ ^ 2) hx)
  have hZY : ∫ x, ‖Z x‖ ^ 2 ∂q ≤ ∫ x, ‖Y x‖ ^ 2 ∂q := by
    rw [hVY, hVZ]
    linarith
  have hV0 : 0 ≤ ∫ x, ‖Y x‖ ^ 2 ∂q := integral_nonneg fun _ => sq_nonneg _
  have hloss : kernelLoss q K Φ = ∫ x, ‖Y x‖ ^ 2 ∂q - ∫ x, ‖Y x + u • (Z x - Y x)‖ ^ 2 ∂q := by
    rw [hT1, hVY, hVW]
  have hYi := hY2.norm.integrable_sq
  have hZi := hZ2.norm.integrable_sq
  have hYWi := hYW2.norm.integrable_sq
  refine ⟨hVY, hZY, hloss, ?_, ?_, fun B hB => ?_⟩
  · rw [hloss, ← integral_sub hYi hYWi]
    refine (integral_mono (hYi.sub hYWi) ((hY2.norm.integrable_mul hW2.norm).const_mul (2 * u))
      fun x => norm_sq_sub_norm_step_sq_le h0 (Y x) (Z x)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le hY2 hW2) (by positivity)
  · have h2 : ∫ x, ‖Z x - Y x‖ ^ 2 ∂q ≤ 4 * ∫ x, ‖Y x‖ ^ 2 ∂q := by
      have h3 : ∫ x, ‖Z x - Y x‖ ^ 2 ∂q ≤ ∫ x, (2 * ‖Z x‖ ^ 2 + 2 * ‖Y x‖ ^ 2) ∂q := by
        refine integral_mono hW2.norm.integrable_sq ((hZi.const_mul 2).add (hYi.const_mul 2))
          fun x => ?_
        have h4 := norm_sub_le (Z x) (Y x)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        nlinarith [sq_nonneg (‖Z x‖ - ‖Y x‖)]
      rw [integral_add (hZi.const_mul 2) (hYi.const_mul 2), integral_const_mul,
        integral_const_mul] at h3
      linarith
    have h3 : √(∫ x, ‖Z x - Y x‖ ^ 2 ∂q) ≤ 2 * √(∫ x, ‖Y x‖ ^ 2 ∂q) := by
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
    have h4 := Real.mul_self_sqrt hV0
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (∫ x, ‖Y x‖ ^ 2 ∂q))
    rw [← hVY]
    nlinarith [mul_le_mul_of_nonneg_left h5 h0]
  · nlinarith [mul_le_mul_of_nonneg_left (featureVariance_le hB q) h0]

end Deficit

section Ceiling

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Ψ : E → H}

open CovarianceLoss.JointPath CovarianceLoss.Dirichlet in



theorem integral_sq_terminalFeature_sub_le (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΨ : StronglyMeasurable Ψ) (hi : MemLp Ψ 2 (R.opinion n x)) :
    ∫ y, ‖R.terminalFeature Ψ n x y - ∫ z, Ψ z ∂(R.opinion n x)‖ ^ 2
        ∂(continuation (R.future n) x) ≤
      (∫ y, ‖Ψ y - ∫ z, Ψ z ∂(R.opinion n x)‖ ^ 2 ∂(R.opinion n x)) / (a + n + 1) := by
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Ψ y ∂M ω
  let c := ∫ y, Ψ y ∂R.opinion n x
  have hb := R.jointLaw_initial_beta ha n x
  have hiM : MemLp Ψ 2 (M ∘ₘ μ) := by
    rw [mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hb)]
    exact hi
  have hV : MemLp V 2 μ := memLp_feature_mean hiM
  have h1 : (continuation (R.future n) x).map (R.terminalFeature Ψ n x) =
      μ.map μ[V | ⨆ k, ℱ k] := by
    simpa only [Function.id_comp] using
      R.terminalFeature_map ha n x hΨ hi (F := id) measurable_id
  have h2 : (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) = featureVariance (R.opinion n x) Ψ / (a + n + 1) :=
    variance_of_beta (by positivity) hb hΨ hi
  have hU : MemLp μ[V | ⨆ k, ℱ k] 2 μ := hV.condExp (by norm_num)
  have hg : AEStronglyMeasurable (fun z : H => ‖z - c‖ ^ 2) (μ.map μ[V | ⨆ k, ℱ k]) :=
    (show Measurable fun z : H => ‖z - c‖ ^ 2 by fun_prop).aestronglyMeasurable
  have h3 : ∫ y, ‖R.terminalFeature Ψ n x y - c‖ ^ 2 ∂(continuation (R.future n) x) =
      ∫ ω, ‖(μ[V | ⨆ k, ℱ k]) ω - c‖ ^ 2 ∂μ := by
    rw [← integral_map hU.aestronglyMeasurable.aemeasurable hg, ← h1, integral_map
      (R.stronglyMeasurable_terminalFeature hΨ n x).measurable.aemeasurable (by rwa [h1])]
  have h4 := orthogonality_cost (iSup_le ℱ.le) hV (U := μ[V | ⨆ k, ℱ k]) EventuallyEq.rfl c
  have h5 : 0 ≤ ∫ ω, ‖V ω - (μ[V | ⨆ k, ℱ k]) ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [h3, ← featureVariance_eq hi, ← h2]
  linarith

end Ceiling

end CovarianceLoss.Intervention
