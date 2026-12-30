import CovarianceLoss.PersistentCoverage.TangentCoverage









namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct

universe u

 
theorem IsCenteredGaussian.map_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] [SecondCountableTopology H]
    {N : Measure H} {C : H →L[ℝ] H} (h : IsCenteredGaussian N C) (u : H) :
    N.map (innerSL ℝ u) = gaussianReal 0 ⟪u, C u⟫.toNNReal := by
  have := h.isGaussian
  rw [IsGaussian.map_eq_gaussianReal]
  congr 1
  · have h1 := ContinuousLinearMap.integral_comp_comm (innerSL ℝ u)
      (IsGaussian.integrable_id (μ := N))
    simp only [id_eq, h.mean_eq_zero, map_zero] at h1
    exact h1
  · have h1 := covarianceBilin_self (μ := N) IsGaussian.memLp_two_id u
    rw [h.covariance_eq, real_inner_comm] at h1
    rw [h1]
    rfl

variable {E : Type u} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
 
theorem inner_contrastVec (f : E → ℝ) (v : tangentSpace E) :
    ⟪contrastVec f, v⟫ = ∑ i, f i * (v : EuclideanSpace ℝ E) i := by
  rw [contrastVec, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Nontrivial E] (S : PersistentSmoother E)
  {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E) {p : openSimplex E} (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))

include hcont hA hq




theorem contrast_limits_tangent {V : tangentSpace E →L[ℝ] tangentSpace E}
    (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
      continuationOp S p) (f : E → ℝ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n * ∑ i, f i *
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) i -
          (p : EuclideanSpace ℝ E) i)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (gaussianReal 0 (contrastVariance V f).toNNReal) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => wassersteinTwo
        ((continuation ((S.rule ha q₀).future n) (samplePrefix n ω)).map fun y =>
          √n * ∑ i, f i * (terminalVec (S.rule ha q₀) n (samplePrefix n ω) y i -
            (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) i))
        (gaussianReal 0 (contrastVariance (continuationOp S p) f).toNNReal)) atTop (𝓝 0) := by
  obtain ⟨V', hV', ⟨N, hNp, hN, hNlim⟩, ⟨G, hG, hGlim⟩, -⟩ :=
    sampling_resampling_covariance S ha q₀ p hcont hA hq
  obtain rfl := (hV' V).1 hV
  constructor
  · have h1 := hNlim.continuous_comp (innerSL ℝ (contrastVec f)).continuous
    have h2 : (fun n : ℕ => innerSL ℝ (contrastVec f) ∘ samplingError S ha q₀ p n) =
        fun (n : ℕ) (ω : ℕ → E) => √n * ∑ i, f i *
          ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) i -
            (p : EuclideanSpace ℝ E) i) := by
      funext n ω
      rw [Function.comp_apply, samplingError, map_smul, innerSL_apply_apply, inner_contrastVec,
        smul_eq_mul]
      rfl
    rw [h2] at h1
    refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
    have h3 := h1.tendsto
    simp only [Function.comp_id, hN.map_inner] at h3
    simp only [Measure.map_id]
    exact h3
  · filter_upwards [hGlim] with ω hω
    have h1 := tendsto_wassersteinTwo_clm (innerSL ℝ (contrastVec f)) hω
    rw [hG.map_inner] at h1
    refine h1.congr fun n => ?_
    congr 1
    have h2 : Measurable fun y => √(n : ℝ) • (tangentSpace E).orthogonalProjectionOnto
        (terminalVec (S.rule ha q₀) n (samplePrefix n ω) y - S.state ha q₀ n (samplePrefix n ω)) :=
      (((tangentSpace E).orthogonalProjectionOnto).continuous.measurable.comp
        ((measurable_terminalVec (S.rule ha q₀) n _).sub_const _)).const_smul (√(n : ℝ))
    rw [continuationLaw, Measure.map_map (innerSL ℝ (contrastVec f)).continuous.measurable h2]
    refine Measure.map_congr ?_
    filter_upwards [ae_coe_projection_terminalVec S ha q₀ n (samplePrefix n ω)] with y hy
    rw [Function.comp_apply, map_smul, innerSL_apply_apply, inner_contrastVec, hy, smul_eq_mul]
    rfl

end CovarianceLoss.PersistentCoverage
