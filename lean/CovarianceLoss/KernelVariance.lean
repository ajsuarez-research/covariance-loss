import Mathlib.Probability.Kernel.CondDistrib
import CovarianceLoss.FeatureKernel
import CovarianceLoss.ForwardCost

open MeasureTheory ProbabilityTheory Filter Topology

namespace CovarianceLoss.HilbertCoupling

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

noncomputable def featureVariance (q : Measure E) (Φ : E → H) : ℝ :=
  (∫ x, ‖Φ x‖ ^ 2 ∂q) - ‖∫ x, Φ x ∂q‖ ^ 2

noncomputable def kernelLoss (q : Measure E) (K : Kernel E E) (Φ : E → H) : ℝ :=
  ∫ x, featureVariance (K x) Φ ∂q

theorem featureVariance_eq (hΦ : MemLp Φ 2 q) :
    featureVariance q Φ = ∫ x, ‖Φ x - (∫ y, Φ y ∂q)‖ ^ 2 ∂q := by
  have h : (fun _ ↦ ∫ y, Φ y ∂q) =ᵐ[q] q[Φ | ⊥] := by rw [condExp_bot]
  rw [orthogonality_cost bot_le hΦ h 0]
  simp [featureVariance]

omit [IsMarkovKernel K] [IsProbabilityMeasure q] [CompleteSpace H] in
theorem invariant_average (hK : K ∘ₘ q = q) (hΦ : Integrable Φ q) :
    (∫ x, ∫ y, Φ y ∂K x ∂q) = ∫ y, Φ y ∂q := by
  have h : Integrable Φ (K ∘ₘ q) := by rwa [hK]
  simpa only [Measure.restrict_univ, hK] using setIntegral_feature_mean h Set.univ

theorem invariant_variance (hK : K ∘ₘ q = q) (hΦ : MemLp Φ 2 q) :
    let T := fun x ↦ ∫ y, Φ y ∂K x
    MemLp T 2 q ∧ Integrable (fun x ↦ featureVariance (K x) Φ) q ∧
    kernelLoss q K Φ = featureVariance q Φ - featureVariance q T ∧
    0 ≤ kernelLoss q K Φ ∧ kernelLoss q K Φ ≤ featureVariance q Φ := by
  have hi : MemLp Φ 2 (K ∘ₘ q) := by rwa [hK]
  have ht := memLp_feature_mean hi
  have hr := integrable_feature_mean hi.norm.integrable_sq
  have he : kernelLoss q K Φ = featureVariance q Φ -
      featureVariance q (fun x ↦ ∫ y, Φ y ∂K x) := by
    unfold kernelLoss featureVariance
    rw [integral_sub hr ht.norm.integrable_sq,
      invariant_average hK hΦ.norm.integrable_sq, invariant_average hK (hΦ.integrable (by norm_num))]
    ring
  refine ⟨ht, hr.sub ht.norm.integrable_sq, he, integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [Measure.ae_integrable_of_integrable_comp (hi.integrable (by norm_num)),
      Measure.ae_integrable_of_integrable_comp hi.norm.integrable_sq] with x hx h₂
    rw [featureVariance_eq ((memLp_two_iff_integrable_sq_norm hx.1).2 h₂)]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [he, featureVariance_eq ht]
    exact sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)

theorem invariant_step_variance (hK : K ∘ₘ q = q) (hΦ : MemLp Φ 2 q) (t : ℝ) :
    (∫ x, ‖t⁻¹ • ((∫ y, Φ y ∂K x) - ∫ y, Φ y ∂q)‖ ^ 2 ∂q) =
      (featureVariance q Φ - kernelLoss q K Φ) / t ^ 2 := by
  obtain ⟨ht, _, he, _⟩ := invariant_variance hK hΦ
  rw [he, sub_sub_cancel, featureVariance_eq ht, invariant_average hK (hΦ.integrable (by norm_num))]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, integral_const_mul]
  rw [div_eq_inv_mul]

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [StandardBorelSpace E] [Nonempty E] {Q : Kernel Ω E} [IsMarkovKernel Q]

theorem conditional_step_variance (hm : m ≤ m₀)
    (R : Ω → Kernel E E) [∀ ω, IsMarkovKernel (R ω)] (t : ℝ) {Y : Ω → E} {Δ : Ω → H}
    (hQ : Measurable[m] (fun ω ↦ Q ω))
    (hR : Measurable[m.prod inferInstance] (fun z : Ω × E ↦ R z.1 z.2))
    (hY : AEMeasurable Y μ)
    (hlaw : ∀ᵐ ω ∂μ, @condDistrib Ω Ω E _ _ _ m₀ m Y id μ _ ω = Q ω)
    (hinv : ∀ᵐ ω ∂μ, R ω ∘ₘ Q ω = Q ω)
    (hΦ : StronglyMeasurable Φ) (h₂ : ∀ᵐ ω ∂μ, MemLp Φ 2 (Q ω))
    (hΔ : MemLp Δ 2 μ)
    (hstep : ∀ᵐ ω ∂μ, Δ ω = t⁻¹ • ((∫ y, Φ y ∂R ω (Y ω)) - ∫ y, Φ y ∂Q ω)) :
    μ[fun ω ↦ ‖Δ ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (featureVariance (Q ω) Φ - kernelLoss (Q ω) (R ω) Φ) / t ^ 2 := by
  let A := @Kernel.mk (Ω × E) E (m.prod inferInstance) _ (fun z ↦ R z.1 z.2) hR
  let g (z : Ω × E) := ‖t⁻¹ • ((∫ y, Φ y ∂A z) - ∫ y, Φ y ∂Q z.1)‖ ^ 2
  have hf : StronglyMeasurable[m.prod inferInstance] g := by
    have hu := hΦ.integral_kernel (κ := A)
    have hv : StronglyMeasurable[m.prod inferInstance] (fun z : Ω × E ↦ ∫ y, Φ y ∂Q z.1) :=
      (stronglyMeasurable_feature_mean hQ hΦ).comp_measurable measurable_fst
    exact ((hu.sub hv).const_smul t⁻¹).norm.pow 2
  have hg : (fun ω ↦ ‖Δ ω‖ ^ 2) =ᵐ[μ] (fun ω ↦ g (id ω, Y ω)) := by
    filter_upwards [hstep] with ω hω
    rw [hω]
    rfl
  have hid : @Measurable Ω Ω m₀ m id := fun _ hs ↦ hm _ hs
  have he := condExp_prod_ae_eq_integral_condDistrib hid hY hf (hΔ.norm.integrable_sq.congr hg)
  rw [MeasurableSpace.comap_id] at he
  refine (condExp_congr_ae hg).trans (he.trans ?_)
  filter_upwards [hlaw, hinv, h₂] with ω hl hi h
  simp only [id_eq, hl]
  exact invariant_step_variance hi h t


end CovarianceLoss.HilbertCoupling
