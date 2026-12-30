import CovarianceLoss.HarmonicProjection
import CovarianceLoss.TraceClass.Covariance














namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling
open Operator
open scoped Topology ENNReal RealInnerProductSpace

universe u

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}
  {K : Kernel E E} [IsMarkovKernel K] {g : ℝ} {q' : E → Measure E}

omit [CompleteSpace H] in
 
theorem integral_const_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} (hf : Integrable f q) (v : F) (g : ℝ) :
    ∫ y, (v + g • f y) ∂q = v + g • ∫ y, f y ∂q := by
  have h1 : Integrable (fun y => g • f y) q := hf.smul g
  rw [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul,
    integral_smul]

 
theorem covariance_add_smul (hi : MemLp Φ 2 q) (v : H) (g : ℝ) :
    covariance q (fun y => v + g • Φ y) = g ^ 2 • covariance q Φ := by
  have h1 : MemLp (fun y => v + g • Φ y) 2 q := (memLp_const v).add (hi.const_smul g)
  rw [covariance_eq_integral h1, covariance_eq_integral hi,
    integral_const_add_smul (hi.integrable one_le_two), ← integral_smul (g ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul, map_smul, smul_apply, smul_smul, pow_two]

section Potential



noncomputable def potential (t : ℝ) (c : H) (q : Measure E) (Φ : E → H) : Operator H :=
  tensor (∫ z, Φ z ∂q - c) (∫ z, Φ z ∂q - c) + t⁻¹ • covariance q Φ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [CompleteSpace H] in
theorem stronglyMeasurable_potential (κ : Kernel Ω E) [IsSFiniteKernel κ]
    (hΦ : StronglyMeasurable Φ) (t : ℝ) (c : H) :
    StronglyMeasurable fun ω => potential t c (κ ω) Φ := by
  have h1 : StronglyMeasurable fun ω => ∫ z, Φ z ∂κ ω - c :=
    (hΦ.integral_kernel (κ := κ)).sub stronglyMeasurable_const
  have h2 : StronglyMeasurable fun ω => t⁻¹ • covariance (κ ω) Φ :=
    (stronglyMeasurable_covariance κ hΦ).const_smul t⁻¹
  exact (continuous_tensor_self.comp_stronglyMeasurable h1).add h2

theorem integrable_potential [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [IsFiniteMeasure μ] {κ : Kernel Ω E} [IsMarkovKernel κ] (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (κ ∘ₘ μ)) (t : ℝ) (c : H) :
    Integrable (fun ω => potential t c (κ ω) Φ) μ := by
  have h1 : MemLp (fun ω => ∫ z, Φ z ∂κ ω - c) 2 μ := (memLp_feature_mean hi).sub (memLp_const c)
  have h2 : Integrable (fun ω => t⁻¹ • covariance (κ ω) Φ) μ :=
    (integrable_covariance hΦ hi).smul t⁻¹
  exact (integrable_tensor h1 h1).add h2

end Potential

section Step

omit [IsProbabilityMeasure q] in
 
theorem integral_mixture {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {p : Measure E} (hg : 0 ≤ g) (hg1 : g ≤ 1) (h1 : Integrable f q) (h2 : Integrable f p) :
    ∫ z, f z ∂(ENNReal.ofReal (1 - g) • q + ENNReal.ofReal g • p) =
      (1 - g) • ∫ z, f z ∂q + g • ∫ z, f z ∂p := by
  exact CovarianceLoss.HilbertCoupling.integral_mixture hg hg1 h1 h2

variable (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) (hg : 0 ≤ g)
  (hg1 : g ≤ 1) (hq : ∀ y, q' y = ENNReal.ofReal (1 - g) • q + ENNReal.ofReal g • K y)

include hK hΦ hi hg hg1 hq

omit [CompleteSpace H] in
 
theorem ae_mean_step : ∀ᵐ y ∂q,
    ∫ z, Φ z ∂q' y = (1 - g) • ∫ z, Φ z ∂q + g • ∫ z, Φ z ∂K y := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  filter_upwards [ae_memLp hΦ hi'] with y hy
  rw [hq, integral_mixture hg hg1 (hi.integrable one_le_two) (hy.integrable one_le_two)]

omit [CompleteSpace H] in
theorem ae_secondMoment_step : ∀ᵐ y ∂q,
    ∫ z, tensor (Φ z) (Φ z) ∂q' y =
      (1 - g) • ∫ z, tensor (Φ z) (Φ z) ∂q + g • ∫ z, tensor (Φ z) (Φ z) ∂K y := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  filter_upwards [ae_memLp hΦ hi'] with y hy
  rw [hq, integral_mixture hg hg1 (integrable_tensor hi hi) (integrable_tensor hy hy)]

 
theorem integral_secondMoment_step :
    ∫ y, ∫ z, tensor (Φ z) (Φ z) ∂q' y ∂q = ∫ z, tensor (Φ z) (Φ z) ∂q := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have h1 : Integrable (fun x => ∫ y, tensor (Φ y) (Φ y) ∂K x) q :=
    integrable_feature_mean (integrable_tensor hi' hi')
  have h2 : ∫ x, ∫ y, tensor (Φ y) (Φ y) ∂K x ∂q = ∫ y, tensor (Φ y) (Φ y) ∂q := by
    have h3 := setIntegral_feature_mean (integrable_tensor hi' hi') Set.univ
    rwa [Measure.restrict_univ, hK] at h3
  rw [integral_congr_ae (ae_secondMoment_step hK hΦ hi hg hg1 hq),
    integral_const_add_smul h1, h2, ← add_smul, sub_add_cancel, one_smul]

 
theorem integral_mean_step : ∫ y, ∫ z, Φ z ∂q' y ∂q = ∫ z, Φ z ∂q := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have h1 := memLp_feature_mean hi'
  rw [integral_congr_ae (ae_mean_step hK hΦ hi hg hg1 hq),
    integral_const_add_smul (h1.integrable one_le_two),
    invariant_average hK (hi.integrable one_le_two), ← add_smul, sub_add_cancel, one_smul]

theorem memLp_mean_step : MemLp (fun y => ∫ z, Φ z ∂q' y) 2 q := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  exact ((memLp_const _).add ((memLp_feature_mean hi').const_smul g)).ae_eq
    (EventuallyEq.symm (ae_mean_step hK hΦ hi hg hg1 hq))

 
theorem covariance_mean_step :
    covariance q (fun y => ∫ z, Φ z ∂q' y) = g ^ 2 • (covariance q Φ - deficit q K Φ) := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have h1 := ae_mean_step hK hΦ hi hg hg1 hq
  have h2 : covariance q (fun y => ∫ z, Φ z ∂q' y) =
      covariance q fun y => (1 - g) • ∫ z, Φ z ∂q + g • ∫ z, Φ z ∂K y := by
    rw [covariance, covariance, integral_congr_ae h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h1] with y hy
    rw [hy]
  rw [h2, covariance_add_smul (memLp_feature_mean hi'), deficit_eq_sub hK hi, sub_sub_cancel]

 
theorem integral_tensor_step (c : H) :
    ∫ y, tensor (∫ z, Φ z ∂q' y - c) (∫ z, Φ z ∂q' y - c) ∂q =
      tensor (∫ z, Φ z ∂q - c) (∫ z, Φ z ∂q - c) + g ^ 2 • (covariance q Φ - deficit q K Φ) := by
  rw [integral_tensor_sub (memLp_mean_step hK hΦ hi hg hg1 hq),
    integral_mean_step hK hΦ hi hg hg1 hq, covariance_mean_step hK hΦ hi hg hg1 hq, add_comm]

omit [CompleteSpace H] in
theorem integrable_secondMoment_step :
    Integrable (fun y => ∫ z, tensor (Φ z) (Φ z) ∂q' y) q := by
  have hi' : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  exact ((integrable_const _).add
    ((integrable_feature_mean (integrable_tensor hi' hi')).smul g)).congr
      (EventuallyEq.symm (ae_secondMoment_step hK hΦ hi hg hg1 hq))

theorem integrable_covariance_step : Integrable (fun y => covariance (q' y) Φ) q :=
  (integrable_secondMoment_step hK hΦ hi hg hg1 hq).sub
    (integrable_tensor (memLp_mean_step hK hΦ hi hg hg1 hq)
      (memLp_mean_step hK hΦ hi hg hg1 hq))



theorem integral_covariance_step :
    ∫ y, covariance (q' y) Φ ∂q = (1 - g ^ 2) • covariance q Φ + g ^ 2 • deficit q K Φ := by
  have h1 := integral_tensor_step hK hΦ hi hg hg1 hq 0
  simp only [sub_zero] at h1
  have h2 := memLp_mean_step hK hΦ hi hg hg1 hq
  have h3 : ∫ y, covariance (q' y) Φ ∂q = ∫ y, ∫ z, tensor (Φ z) (Φ z) ∂q' y ∂q -
      ∫ y, tensor (∫ z, Φ z ∂q' y) (∫ z, Φ z ∂q' y) ∂q :=
    integral_sub (integrable_secondMoment_step hK hΦ hi hg hg1 hq) (integrable_tensor h2 h2)
  rw [h3, h1, integral_secondMoment_step hK hΦ hi hg hg1 hq, ← sub_sub, ← covariance, smul_sub,
    sub_smul, one_smul]
  abel



theorem integral_potential_step {t : ℝ} (ht : 0 < t) (hgt : g = t⁻¹) (c : H) :
    ∫ y, potential (t + 1) c (q' y) Φ ∂q =
      potential t c q Φ - (t * (t + 1))⁻¹ • deficit q K Φ := by
  have h1 : MemLp (fun y => ∫ z, Φ z ∂q' y - c) 2 q :=
    (memLp_mean_step hK hΦ hi hg hg1 hq).sub (memLp_const c)
  have h4 : Integrable (fun y => (t + 1)⁻¹ • covariance (q' y) Φ) q :=
    (integrable_covariance_step hK hΦ hi hg hg1 hq).smul (t + 1)⁻¹
  simp only [potential]
  rw [integral_add (integrable_tensor h1 h1) h4, integral_smul,
    integral_tensor_step hK hΦ hi hg hg1 hq, integral_covariance_step hK hΦ hi hg hg1 hq, hgt]
  have ht1 : t + 1 ≠ 0 := by positivity
  have h2 : t⁻¹ ^ 2 + (t + 1)⁻¹ * (1 - t⁻¹ ^ 2) = t⁻¹ := by
    field_simp
    ring
  have h3 : (t * (t + 1))⁻¹ = t⁻¹ ^ 2 - (t + 1)⁻¹ * t⁻¹ ^ 2 := by
    field_simp
    ring
  have h5 : t⁻¹ • covariance q Φ =
      (t⁻¹ ^ 2 + (t + 1)⁻¹ * (1 - t⁻¹ ^ 2)) • covariance q Φ := by rw [h2]
  rw [h3, h5]
  module

end Step

end CovarianceLoss.TraceClass
