import CovarianceLoss.CovarianceTail
import CovarianceLoss.TraceClass.Space


















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention CovarianceLoss.GaussianInterval
open Operator
open scoped Topology ENNReal RealInnerProductSpace

universe u

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {q : Measure E} {Φ Ψ : E → H}

section Coefficients

 
noncomputable def coeff (x y : H) : Operator H →L[ℝ] ℝ :=
  (innerSL ℝ y).comp ((ContinuousLinearMap.apply ℝ H x).comp toCLML)

theorem coeff_apply (x y : H) (A : Operator H) : coeff x y A = ⟪(A : H →L[ℝ] H) x, y⟫ :=
  real_inner_comm _ _

variable [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Operator H}



theorem inner_integral (hD : Integrable D μ) (x y : H) :
    ⟪((∫ ω, D ω ∂μ : Operator H) : H →L[ℝ] H) x, y⟫ = ∫ ω, ⟪(D ω : H →L[ℝ] H) x, y⟫ ∂μ := by
  rw [← coeff_apply, ← (coeff x y).integral_comp_comm hD]
  simp only [coeff_apply]

 
theorem trace_integral (hD : Integrable D μ) :
    trace (∫ ω, D ω ∂μ) = ∫ ω, trace (D ω) ∂μ :=
  (trace.integral_comp_comm hD).symm

 
theorem integral_isPositive (hD : Integrable D μ)
    (h : ∀ᵐ ω ∂μ, (D ω : H →L[ℝ] H).IsPositive) :
    ((∫ ω, D ω ∂μ : Operator H) : H →L[ℝ] H).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · refine (inner_integral hD x y).trans (Eq.trans (integral_congr_ae ?_)
      ((real_inner_comm _ _).trans (inner_integral hD y x)).symm)
    filter_upwards [h] with ω hω
    exact (hω.1 x y).trans (real_inner_comm _ _)
  · refine (integral_nonneg_of_ae ?_).trans_eq (inner_integral hD x x).symm
    filter_upwards [h] with ω hω
    exact hω.inner_nonneg_left x

omit [CompleteSpace H] in
 
theorem hasSum_isPositive {ι : Type*} {D : ι → Operator H} {A : Operator H} (h : HasSum D A)
    (hD : ∀ i, (D i : H →L[ℝ] H).IsPositive) : (A : H →L[ℝ] H).IsPositive := by
  have h1 : ∀ x y, HasSum (fun i => ⟪(D i : H →L[ℝ] H) x, y⟫) ⟪(A : H →L[ℝ] H) x, y⟫ :=
    fun x y => by
      rw [← coeff_apply]
      exact ((coeff x y).hasSum h).congr_fun fun i => (coeff_apply x y (D i)).symm
  refine ⟨fun x y => ?_, fun x => (h1 x x).nonneg fun i => (hD i).inner_nonneg_left x⟩
  refine (h1 x y).unique ?_
  rw [real_inner_comm]
  exact (h1 y x).congr_fun fun i => ((hD i).1 x y).trans (real_inner_comm _ _)

 
theorem norm_integral_of_isPositive (hD : Integrable D μ)
    (h : ∀ᵐ ω ∂μ, (D ω : H →L[ℝ] H).IsPositive) : ‖∫ ω, D ω ∂μ‖ = ∫ ω, ‖D ω‖ ∂μ := by
  rw [norm_eq_trace (integral_isPositive hD h), trace_integral hD]
  exact integral_congr_ae (h.mono fun ω hω => (norm_eq_trace hω).symm)

end Coefficients

section Tensor

theorem continuous_tensor_self : Continuous fun z : H => tensor z z :=
  tensor.continuous.clm_apply continuous_id

theorem integrable_tensor (hΦ : MemLp Φ 2 q) (hΨ : MemLp Ψ 2 q) :
    Integrable (fun y => tensor (Φ y) (Ψ y)) q := by
  refine (hΦ.norm.integrable_mul hΨ.norm).mono'
    (tensor.aestronglyMeasurable_comp₂ hΦ.aestronglyMeasurable hΨ.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_tensor]
  rfl

 
theorem tendsto_integral_norm_tensor_sub {X : ℕ → E → H} {Y : E → H} (hX : ∀ k, MemLp (X k) 2 q)
    (hY : MemLp Y 2 q) (h : Tendsto (fun k => ∫ y, ‖X k y - Y y‖ ^ 2 ∂q) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, ‖tensor (X k y) (X k y) - tensor (Y y) (Y y)‖ ∂q) atTop (𝓝 0) := by
  refine (rankOne_integral_tendsto hX hY h).congr fun k => integral_congr_ae (ae_of_all _ ?_)
  intro y
  beta_reduce
  rw [norm_def, map_sub]
  rfl

variable [CompleteSpace H]

omit [CompleteSpace H] in
 
theorem tendsto_integral_tensor {X : ℕ → E → H} {Y : E → H} (hX : ∀ k, MemLp (X k) 2 q)
    (hY : MemLp Y 2 q) (h : Tendsto (fun k => ∫ y, ‖X k y - Y y‖ ^ 2 ∂q) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, tensor (X k y) (X k y) ∂q) atTop
      (𝓝 (∫ y, tensor (Y y) (Y y) ∂q)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_integral_norm_tensor_sub hX hY h))
  rw [← integral_sub (integrable_tensor (hX k) (hX k)) (integrable_tensor hY hY)]
  exact norm_integral_le_integral_norm _

theorem integral_tensor_left (hΦ : Integrable Φ q) (v : H) :
    ∫ y, tensor (Φ y) v ∂q = tensor (∫ y, Φ y ∂q) v :=
  (tensor.flip v).integral_comp_comm hΦ

theorem integral_tensor_right (hΦ : Integrable Φ q) (v : H) :
    ∫ y, tensor v (Φ y) ∂q = tensor v (∫ y, Φ y ∂q) :=
  (tensor v).integral_comp_comm hΦ

end Tensor



noncomputable def covariance (q : Measure E) (Φ : E → H) : Operator H :=
  ∫ y, tensor (Φ y) (Φ y) ∂q - tensor (∫ y, Φ y ∂q) (∫ y, Φ y ∂q)

 
theorem stronglyMeasurable_covariance {X : Type*} [MeasurableSpace X] (κ : Kernel X E)
    [IsSFiniteKernel κ] (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable fun x => covariance (κ x) Φ :=
  ((continuous_tensor_self.comp_stronglyMeasurable hΦ).integral_kernel (κ := κ)).sub
    (continuous_tensor_self.comp_stronglyMeasurable (hΦ.integral_kernel (κ := κ)))

section Covariance

variable [CompleteSpace H] [IsProbabilityMeasure q]

 
theorem integral_tensor_sub (hi : MemLp Φ 2 q) (c : H) :
    ∫ y, tensor (Φ y - c) (Φ y - c) ∂q =
      covariance q Φ + tensor (∫ y, Φ y ∂q - c) (∫ y, Φ y ∂q - c) := by
  have h1 := hi.integrable one_le_two
  have h2 := integrable_tensor hi hi
  have h3 : Integrable (fun y => tensor (Φ y) c) q := (tensor.flip c).integrable_comp h1
  have h4 : Integrable (fun y => tensor c (Φ y)) q := (tensor c).integrable_comp h1
  have h5 : ∀ y, tensor (Φ y - c) (Φ y - c) =
      tensor (Φ y) (Φ y) - tensor (Φ y) c - tensor c (Φ y) + tensor c c := fun y => by
    simp only [map_sub, sub_apply]
    abel
  have h6 : Integrable (fun y => tensor (Φ y) (Φ y) - tensor (Φ y) c) q := h2.sub h3
  have h7 : Integrable (fun y => tensor (Φ y) (Φ y) - tensor (Φ y) c - tensor c (Φ y)) q :=
    h6.sub h4
  simp only [h5]
  rw [integral_add h7 (integrable_const _), integral_sub h6 h4,
    integral_sub h2 h3, integral_tensor_left h1, integral_tensor_right h1, integral_const,
    probReal_univ, one_smul, covariance]
  simp only [map_sub, sub_apply]
  abel

 
theorem covariance_eq_integral (hi : MemLp Φ 2 q) :
    covariance q Φ = ∫ y, tensor (Φ y - ∫ z, Φ z ∂q) (Φ y - ∫ z, Φ z ∂q) ∂q := by
  rw [integral_tensor_sub hi, sub_self, map_zero, add_zero]

omit [IsProbabilityMeasure q] in
 
theorem trace_covariance (hi : MemLp Φ 2 q) : trace (covariance q Φ) = featureVariance q Φ := by
  rw [covariance, map_sub, trace_integral (integrable_tensor hi hi), trace_tensor, featureVariance,
    real_inner_self_eq_norm_sq]
  simp only [trace_tensor, real_inner_self_eq_norm_sq]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem coe_covariance (hi : MemLp Φ 2 q) :
    (covariance q Φ : H →L[ℝ] H) = featureCovariance q Φ := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_featureCovariance hi, covariance, map_sub, sub_apply, inner_sub_left,
    inner_integral (integrable_tensor hi hi)]
  simp only [tensor_apply, real_inner_smul_left]

theorem covariance_isPositive (hi : MemLp Φ 2 q) :
    (covariance q Φ : H →L[ℝ] H).IsPositive := by
  rw [coe_covariance hi]
  exact featureCovariance_positive q Φ

 
theorem norm_covariance (hi : MemLp Φ 2 q) : ‖covariance q Φ‖ = featureVariance q Φ := by
  rw [norm_eq_trace (covariance_isPositive hi), trace_covariance hi]

 
theorem norm_covariance_le (hi : MemLp Φ 2 q) : ‖covariance q Φ‖ ≤ ∫ y, ‖Φ y‖ ^ 2 ∂q := by
  rw [norm_covariance hi]
  exact sub_le_self _ (sq_nonneg _)

 
theorem norm_covariance_le_sq (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ‖covariance q Φ‖ ≤ B ^ 2 := by
  refine (norm_covariance_le (memLp_two_of_norm_le hΦ hB q)).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const (B ^ 2))
    (ae_of_all _ fun y => pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

 
theorem eNorm_covariance_sub {p : Measure E} [IsProbabilityMeasure p] (hi : MemLp Φ 2 q)
    (hp : MemLp Φ 2 p) : ‖covariance q Φ - covariance p Φ‖ₑ =
      traceNorm (featureCovariance q Φ - featureCovariance p Φ) := by
  rw [eNorm_eq_traceNorm, map_sub, coe_covariance hi, coe_covariance hp]



theorem tendsto_covariance_iff {ι : Type*} {l : Filter ι} {Q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ i, MemLp Φ 2 (Q i)) (hi : MemLp Φ 2 q) :
    Tendsto (fun i => covariance (Q i) Φ) l (𝓝 (covariance q Φ)) ↔
      Tendsto (fun i => traceNorm (featureCovariance (Q i) Φ - featureCovariance q Φ)) l
        (𝓝 0) := by
  rw [tendsto_iff_traceNorm]
  refine Eq.to_iff (congrArg (fun f => Tendsto f l (𝓝 0)) (funext fun i => ?_))
  rw [coe_covariance (hQ i), coe_covariance hi]

end Covariance

section Deficit

variable [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in


theorem ae_memLp {κ : Kernel Ω E} [IsMarkovKernel κ] [SFinite μ] (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (κ ∘ₘ μ)) : ∀ᵐ ω ∂μ, MemLp Φ 2 (κ ω) := by
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi.norm.integrable_sq] with ω hω
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem integrable_covariance {κ : Kernel Ω E} [IsMarkovKernel κ] [SFinite μ]
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    Integrable (fun ω => covariance (κ ω) Φ) μ := by
  refine (integrable_feature_mean hi.norm.integrable_sq).mono'
    (stronglyMeasurable_covariance κ hΦ).aestronglyMeasurable ?_
  filter_upwards [ae_memLp hΦ hi] with ω hω
  exact norm_covariance_le hω

 
theorem norm_integral_covariance_le {κ : Kernel Ω E} [IsMarkovKernel κ] [SFinite μ]
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    ‖∫ ω, covariance (κ ω) Φ ∂μ‖ ≤ ∫ y, ‖Φ y‖ ^ 2 ∂(κ ∘ₘ μ) := by
  have h1 := setIntegral_feature_mean hi.norm.integrable_sq Set.univ
  rw [Measure.restrict_univ] at h1
  rw [← h1]
  exact norm_integral_le_of_norm_le (integrable_feature_mean hi.norm.integrable_sq)
    ((ae_memLp hΦ hi).mono fun ω hω => norm_covariance_le hω)



noncomputable def deficit (q : Measure E) (K : Kernel E E) (Φ : E → H) : Operator H :=
  ∫ x, covariance (K x) Φ ∂q

variable [IsProbabilityMeasure q] {K : Kernel E E} [IsMarkovKernel K]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem deficit_eq_sub (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    deficit q K Φ = covariance q Φ - covariance q fun x => ∫ y, Φ y ∂K x := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have h1 : Integrable (fun x => ∫ y, tensor (Φ y) (Φ y) ∂K x) q :=
    integrable_feature_mean (integrable_tensor hi' hi')
  have h2 := memLp_feature_mean hi'
  have h3 : ∫ x, ∫ y, tensor (Φ y) (Φ y) ∂K x ∂q = ∫ y, tensor (Φ y) (Φ y) ∂q := by
    have h4 := setIntegral_feature_mean (integrable_tensor hi' hi') Set.univ
    rwa [Measure.restrict_univ, hK] at h4
  have h4 : ∫ x, ∫ y, Φ y ∂K x ∂q = ∫ y, Φ y ∂q :=
    invariant_average hK (hi.integrable one_le_two)
  simp only [deficit, covariance]
  rw [integral_sub h1 (integrable_tensor h2 h2), h3, h4]
  abel

 
theorem coe_deficit (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    (deficit q K Φ : H →L[ℝ] H) = kernelDeficit q K Φ := by
  rw [deficit_eq_sub hK hi, map_sub, coe_covariance hi,
    coe_covariance (invariant_variance hK hi).1, kernelDeficit]

theorem deficit_isPositive (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    (deficit q K Φ : H →L[ℝ] H).IsPositive := by
  rw [coe_deficit hK hi]
  exact kernelDeficit_positive hK hi

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem trace_deficit (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    trace (deficit q K Φ) = kernelLoss q K Φ := by
  obtain ⟨h1, -, h2, -⟩ := invariant_variance hK hi
  rw [deficit_eq_sub hK hi, map_sub, trace_covariance hi, trace_covariance h1, h2]

 
theorem norm_deficit (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    ‖deficit q K Φ‖ = kernelLoss q K Φ := by
  rw [norm_eq_trace (deficit_isPositive hK hi), trace_deficit hK hi]

theorem norm_deficit_le (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    ‖deficit q K Φ‖ ≤ ∫ y, ‖Φ y‖ ^ 2 ∂q := by
  rw [norm_deficit hK hi]
  exact (invariant_variance hK hi).2.2.2.2.trans (sub_le_self _ (sq_nonneg _))

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem stronglyMeasurable_deficit {X : Type*} [MeasurableSpace X] (κ : Kernel X E)
    [IsSFiniteKernel κ] (r : Kernel (X × E) E) [IsSFiniteKernel r] (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable fun x => deficit (κ x) (r.sectR x) Φ :=
  (stronglyMeasurable_covariance r hΦ).integral_kernel_prod_right' (κ := κ)

 
theorem integrable_deficit [SFinite μ] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {r : Kernel (Ω × E) E} [IsMarkovKernel r] (h : ∀ᵐ ω ∂μ, r.sectR ω ∘ₘ κ ω = κ ω)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    Integrable (fun ω => deficit (κ ω) (r.sectR ω) Φ) μ := by
  refine (integrable_feature_mean hi.norm.integrable_sq).mono'
    (stronglyMeasurable_deficit κ r hΦ).aestronglyMeasurable ?_
  filter_upwards [ae_memLp hΦ hi, h] with ω h1 h2
  exact norm_deficit_le h2 h1

 
theorem norm_integral_deficit_le [SFinite μ] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {r : Kernel (Ω × E) E} [IsMarkovKernel r] (h : ∀ᵐ ω ∂μ, r.sectR ω ∘ₘ κ ω = κ ω)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    ‖∫ ω, deficit (κ ω) (r.sectR ω) Φ ∂μ‖ ≤ ∫ y, ‖Φ y‖ ^ 2 ∂(κ ∘ₘ μ) := by
  have h1 := setIntegral_feature_mean hi.norm.integrable_sq Set.univ
  rw [Measure.restrict_univ] at h1
  rw [← h1]
  refine norm_integral_le_of_norm_le (integrable_feature_mean hi.norm.integrable_sq) ?_
  filter_upwards [ae_memLp hΦ hi, h] with ω h1 h2
  exact norm_deficit_le h2 h1

 
theorem norm_integral_deficit [SFinite μ] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {r : Kernel (Ω × E) E} [IsMarkovKernel r] (h : ∀ᵐ ω ∂μ, r.sectR ω ∘ₘ κ ω = κ ω)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    ‖∫ ω, deficit (κ ω) (r.sectR ω) Φ ∂μ‖ = ∫ ω, kernelLoss (κ ω) (r.sectR ω) Φ ∂μ := by
  rw [norm_integral_of_isPositive (integrable_deficit h hΦ hi)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_memLp hΦ hi, h] with ω h1 h2
    exact norm_deficit h2 h1
  · filter_upwards [ae_memLp hΦ hi, h] with ω h1 h2
    exact deficit_isPositive h2 h1

 
theorem inner_integral_deficit [SFinite μ] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {r : Kernel (Ω × E) E} [IsMarkovKernel r] (h : ∀ᵐ ω ∂μ, r.sectR ω ∘ₘ κ ω = κ ω)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (κ ∘ₘ μ)) (x y : H) :
    ⟪((∫ ω, deficit (κ ω) (r.sectR ω) Φ ∂μ : Operator H) : H →L[ℝ] H) x, y⟫ =
      ∫ ω, ⟪kernelDeficit (κ ω) (r.sectR ω) Φ x, y⟫ ∂μ := by
  rw [inner_integral (integrable_deficit h hΦ hi)]
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp hΦ hi, h] with ω h1 h2
  rw [coe_deficit h2 h1]

end Deficit

end CovarianceLoss.TraceClass
