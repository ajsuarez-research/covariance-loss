import CovarianceLoss.IntegrableContinuation
import CovarianceLoss.Intervention.CovarianceConsistency
import CovarianceLoss.TransportRegion.FeatureCovarianceForm
import Mathlib.Algebra.QuadraticDiscriminant
































open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Positive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem apply_eq_zero_of_inner_eq_zero {T : H →L[ℝ] H} (hT : T.IsPositive) {g : H}
    (h : ⟪T g, g⟫ = 0) : T g = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  have hsym : ⟪T v, g⟫ = ⟪T g, v⟫ := (hT.1 v g).trans (real_inner_comm _ _)
  have hq : ∀ t : ℝ, 0 ≤ ⟪T v, v⟫ * (t * t) + 2 * ⟪T g, v⟫ * t + 0 := by
    intro t
    have e : ⟪T (g + t • v), g + t • v⟫ =
        ⟪T v, v⟫ * (t * t) + 2 * ⟪T g, v⟫ * t + ⟪T g, g⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [hsym]
      ring
    have h0 := hT.inner_nonneg_left (g + t • v)
    rwa [e, h] at h0
  have h2 : ⟪T g, v⟫ ^ 2 ≤ 0 := by
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    linarith
  exact (pow_eq_zero_iff (two_ne_zero)).1 (le_antisymm h2 (sq_nonneg _))



theorem inner_apply_eq_zero_of_comp_eq_zero {A C : H →L[ℝ] H} (hA : A.IsPositive)
    (h : A ∘L C = 0) (v : H) : ⟪C (A v), A v⟫ = 0 := by
  have h1 : A (C (A v)) = 0 := congrArg (fun T : H →L[ℝ] H ↦ T (A v)) h
  have hs : ⟪A v, C (A v)⟫ = ⟪v, A (C (A v))⟫ := hA.1 v _
  rw [real_inner_comm, hs, h1, inner_zero_right]

end Positive

section Variance

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {q : Measure E} [IsProbabilityMeasure q] {Ψ : E → H}

 
theorem variance_inner_eq (hΨ : MemLp Ψ 2 q) (g : H) :
    Var[fun z ↦ ⟪g, Ψ z⟫; q] = ⟪featureCovariance q Ψ g, g⟫ := by
  have hint : Integrable Ψ q := hΨ.integrable (by norm_num)
  have hv := variance_eq_sub (hΨ.const_inner g)
  simp only [Pi.pow_apply] at hv
  have e1 : (∫ z, ⟪g, Ψ z⟫ ^ 2 ∂q) = ∫ z, ⟪Ψ z, g⟫ * ⟪Ψ z, g⟫ ∂q :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      change ⟪g, Ψ z⟫ ^ 2 = ⟪Ψ z, g⟫ * ⟪Ψ z, g⟫
      rw [← real_inner_comm g (Ψ z)]
      ring)
  have e2 : (∫ z, ⟪g, Ψ z⟫ ∂q) = ⟪∫ z, Ψ z ∂q, g⟫ := by
    rw [integral_inner hint g]
    exact real_inner_comm _ _
  rw [hv, e1, e2, Intervention.inner_featureCovariance hΨ]
  ring

end Variance

section KernelForm

variable {Z E H : Type*} [MeasurableSpace Z] [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}



theorem measurable_inner_featureCovariance (κ : Kernel Z E) [IsMarkovKernel κ]
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (g : H) :
    Measurable fun p ↦ ⟪featureCovariance (κ p) Φ g, g⟫ := by
  have hK (p : Z) : MemLp Φ 2 (κ p) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have e : (fun p ↦ ⟪featureCovariance (κ p) Φ g, g⟫) = fun p ↦
      (∫ z, ⟪Φ z, g⟫ * ⟪Φ z, g⟫ ∂κ p) - ⟪∫ z, Φ z ∂κ p, g⟫ * ⟪∫ z, Φ z ∂κ p, g⟫ := by
    funext p
    rw [Intervention.inner_featureCovariance (hK p)]
  rw [e]
  have h1 : StronglyMeasurable fun z ↦ ⟪Φ z, g⟫ * ⟪Φ z, g⟫ :=
    (hΦ.inner stronglyMeasurable_const).mul (hΦ.inner stronglyMeasurable_const)
  have h2 : Measurable fun p ↦ ∫ z, Φ z ∂κ p := (hΦ.integral_kernel (κ := κ)).measurable
  exact (h1.integral_kernel (κ := κ)).measurable.sub
    ((h2.inner measurable_const).mul (h2.inner measurable_const))

end KernelForm

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha in


theorem ae_norm_terminalFeature_le (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ y ∂continuation (R.future n) x, ‖R.terminalFeature Φ n x y‖ ≤ B := by
  have hint : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ hint] with y hy
  refine le_of_tendsto hy.norm (Eventually.of_forall fun k ↦ ?_)
  have h := norm_integral_le_of_norm_le_const
    (μ := R.future n k (withStart x k y)) (ae_of_all _ hb)
  simpa using h

include ha in


theorem pathTerminal_inner_ae_eq (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (g : H) :
    pathTerminal (R.future n) (fun y ↦ ⟪g, Φ y⟫) x =ᵐ[continuation (R.future n) x]
      fun y ↦ ⟪g, R.terminalFeature Φ n x y⟫ := by
  have hint : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hf : Measurable fun y ↦ ⟪g, Φ y⟫ := measurable_const.inner hΦ.measurable
  have hB : ∀ y, |⟪g, Φ y⟫| ≤ ‖g‖ * B := fun y ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))
  filter_upwards [(R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x,
    R.tendsto_terminalFeature ha n x hΦ hint] with y hy hy'
  have h3 : Tendsto (fun k ↦ ⟪g, ∫ z, Φ z ∂R.future n k (withStart x k y)⟫) atTop
      (𝓝 ⟪g, R.terminalFeature Φ n x y⟫) := tendsto_const_nhds.inner hy'
  refine tendsto_nhds_unique hy (h3.congr fun k ↦ ?_)
  exact (integral_inner (Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)) g).symm

include ha in


theorem futureLoss_inner (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (g : H) :
    R.futureLoss (fun y ↦ ⟪g, Φ y⟫) n x =
      n * ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) g, g⟫ := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hΘ : MemLp (R.terminalFeature Φ n x) 2 (continuation (R.future n) x) :=
    MemLp.of_bound (R.stronglyMeasurable_terminalFeature hΦ n x).aestronglyMeasurable B
      (ae_norm_terminalFeature_le R ha n x hΦ hb)
  have hf : Measurable fun y ↦ ⟪g, Φ y⟫ := measurable_const.inner hΦ.measurable
  have hB : ∀ y, |⟪g, Φ y⟫| ≤ ‖g‖ * B := fun y ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))
  have hvar := (R.terminalBounds ha hf hB n x).variance_identity
  have hT := measurable_pathTerminal_right (R.future n) hf x
  have h1 : ∫ y, (√n * (y - ∫ z, z ∂R.terminalLaw (fun y ↦ ⟪g, Φ y⟫) n x)) ^ 2
      ∂R.terminalLaw (fun y ↦ ⟪g, Φ y⟫) n x =
      n * Var[id; R.terminalLaw (fun y ↦ ⟪g, Φ y⟫) n x] := by
    rw [variance_eq_integral measurable_id.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [id_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h2 : Var[id; R.terminalLaw (fun y ↦ ⟪g, Φ y⟫) n x] =
      ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) g, g⟫ := by
    rw [R.terminalLaw_apply hf, variance_id_map hT.aemeasurable,
      variance_congr (pathTerminal_inner_ae_eq R ha n x hΦ hb g), variance_inner_eq hΘ g]
  have h3 : Var[fun y ↦ ⟪g, Φ y⟫; R.opinion n x] =
      ⟪featureCovariance (R.opinion n x) Φ g, g⟫ := variance_inner_eq hi g
  rw [h1, h2, h3] at hvar
  have key : ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) g, g⟫ =
      (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x) Φ g, g⟫ -
        ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) g, g⟫ := by
    change ⟪(a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ g -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) g, g⟫ = _
    rw [inner_sub_left, real_inner_smul_left]
  rw [key]
  have hloss : R.futureLoss (fun y ↦ ⟪g, Φ y⟫) n x =
      n / (a + n + 1) * ⟪featureCovariance (R.opinion n x) Φ g, g⟫ -
        n * ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) g, g⟫ := by
    linarith
  rw [hloss]
  ring




theorem integral_pathStepLoss_eq_zero (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (g : H) (k : ℕ)
    (h : ∀ᵐ ω ∂R.jointLaw ha n x,
      ⟪featureCovariance (R.futureSmoothing n k (history k ω, draw k ω)) Φ g, g⟫ = 0) :
    ∫ y, pathStepLoss (R.future n) (R.futureSmoothing n) (fun y ↦ ⟪g, Φ y⟫) x k y
      ∂continuation (R.future n) x = 0 := by
  let G : History (Fin n → E) E k × E → ℝ := fun p ↦
    Var[fun y ↦ ⟪g, Φ y⟫; R.futureSmoothing n k p]
  have hK (p : History (Fin n → E) E k × E) : MemLp Φ 2 (R.futureSmoothing n k p) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hGe (p : History (Fin n → E) E k × E) :
      G p = ⟪featureCovariance (R.futureSmoothing n k p) Φ g, g⟫ := variance_inner_eq (hK p) g
  have hG : Measurable G := by
    have e : G = fun p ↦ ⟪featureCovariance (R.futureSmoothing n k p) Φ g, g⟫ := funext hGe
    rw [e]
    exact measurable_inner_featureCovariance (R.futureSmoothing n k) hΦ hb g
  have hP : ∀ᵐ ω ∂R.jointLaw ha n x,
      G (withStart x k (observations ω), observations ω k) = 0 := by
    filter_upwards [h, R.history_eq_withStart ha n x] with ω hω hh
    rw [← hh k]
    exact (hGe _).trans hω
  have hc : ∀ᵐ y ∂continuation (R.future n) x, G (withStart x k y, y k) = 0 := by
    rw [← R.jointLaw_observations ha n x]
    exact (ae_map_iff measurable_observations.aemeasurable (measurableSet_eq_fun
      (hG.comp ((measurable_withStart x k).prodMk (measurable_pi_apply k))) measurable_const)).2 hP
  have hd := continuation_draw (R.future n) x k
  have hp : ∀ᵐ p ∂((continuation (R.future n) x).map (withStart x k) ⊗ₘ R.future n k),
      G p = 0 := by
    rw [← hd.map_eq]
    exact (ae_map_iff ((measurable_withStart x k).prodMk (measurable_pi_apply k)).aemeasurable
      (measurableSet_eq_fun hG measurable_const)).2 hc
  have hz := ae_of_ae_map (measurable_withStart x k).aemeasurable
    (Measure.ae_ae_of_ae_compProd hp)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with y hy
  change ∫ y', G (withStart x k y, y') ∂R.future n k (withStart x k y) = 0
  exact integral_eq_zero_of_ae hy





theorem comp_residual_eq_zero_of_forms (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hform : ∀ k (h : H), ∀ᵐ ω ∂R.jointLaw ha n x,
      ⟪featureCovariance (R.futureSmoothing n k (history k ω, draw k ω)) Φ
        (featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h),
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h⟫ = 0) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hD' : (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) =
      featureCovariance (R.jointLaw ha n x)
        (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) := by
    have hV := memLp_centeredInitial R ha n x hi
    have hU := memLp_centeredTerminal R ha n x hi
    have hW : MemLp (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) 2
        (R.jointLaw ha n x) := hV.sub hU
    have h₀ : (∫ ω, (centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω)
        ∂R.jointLaw ha n x) = 0 := by
      rw [integral_sub (hV.integrable (by norm_num)) (hU.integrable (by norm_num)),
        integral_centeredInitial R ha n x hi, integral_centeredTerminal R ha n x hi, sub_zero]
    rw [← residual_covariance R ha n x hΦ hi,
      covarianceOperator_map_eq_featureCovariance hW h₀]
  obtain ⟨A, hA⟩ : ∃ A : H →L[ℝ] H,
      A = featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : H →L[ℝ] H,
      D = (a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ - A := ⟨_, rfl⟩
  have hApos : A.IsPositive := hA ▸ featureCovariance_positive _ _
  have hDpos : D.IsPositive := by
    rw [hD, hA, hD']
    exact featureCovariance_positive _ _
  simp only [← hA] at hform ⊢
  rw [← hD]
  have hDA (h : H) : D (A h) = 0 := by
    refine apply_eq_zero_of_inner_eq_zero hDpos ?_
    have hz (k : ℕ) : ∫ y, pathStepLoss (R.future n) (R.futureSmoothing n)
        (fun y ↦ ⟪A h, Φ y⟫) x k y ∂continuation (R.future n) x = 0 :=
      integral_pathStepLoss_eq_zero R ha n x hΦ hb (A h) k (hform k h)
    have hloss : R.futureLoss (fun y ↦ ⟪A h, Φ y⟫) n x = 0 := by
      unfold HarmonicRule.futureLoss pathLoss
      simp only [hz, zero_div, tsum_zero, mul_zero]
    have hq := futureLoss_inner R ha n x hΦ hb (A h)
    rw [hloss, ← hA, ← hD] at hq
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact (mul_eq_zero.1 hq.symm).resolve_left hn'
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  have hs1 : ⟪A (D u), v⟫ = ⟪D u, A v⟫ := hApos.1 (D u) v
  have hs2 : ⟪D u, A v⟫ = ⟪u, D (A v)⟫ := hDpos.1 u (A v)
  change ⟪A (D u), v⟫ = ⟪(0 : H), v⟫
  rw [hs1, hs2, hDA v, inner_zero_right, inner_zero_left]




theorem comp_residual_eq_zero_of_steps (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hstep : ∀ k, ∀ᵐ ω ∂R.jointLaw ha n x,
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        featureCovariance (R.futureSmoothing n k (history k ω, draw k ω)) Φ = 0) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  refine comp_residual_eq_zero_of_forms R ha n hn x hΦ hb fun k h ↦ ?_
  filter_upwards [hstep k] with ω hω
  exact inner_apply_eq_zero_of_comp_eq_zero (featureCovariance_positive _ _) hω h

end Rule

end CovarianceLoss.TransportRegion
