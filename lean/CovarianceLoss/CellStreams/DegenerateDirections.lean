import CovarianceLoss.CellStreams.StreamLimit















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse CovarianceLoss.HilbertCoupling
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {b c : ℝ}
  {P S₀ : Measure E} [IsProbabilityMeasure P] {Φ : E → H} {B : ℝ}

 
noncomputable def degenerateProjection (P : Measure E) [IsProbabilityMeasure P] (Φ : E → H) :
    H →L[ℝ] H :=
  (LinearMap.range (featureCovariance P Φ : H →ₗ[ℝ] H))ᗮ.starProjection

omit [SecondCountableTopology H] in
 
theorem inner_degenerateProjection (u : H) :
    ⟪featureCovariance P Φ (degenerateProjection P Φ u), degenerateProjection P Φ u⟫ = 0 :=
  (Submodule.mem_orthogonal _ _).1 (Submodule.starProjection_apply_mem _ u) _
    (LinearMap.mem_range_self (featureCovariance P Φ : H →ₗ[ℝ] H) _)

 
theorem featureVariance_orthogonal (hi : MemLp Φ 2 P) :
    featureVariance P (fun y => degenerateProjection P Φ (Φ y)) = 0 := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal e.orthonormal
  refine (featureVariance_trace e ((degenerateProjection P Φ).comp_memLp' hi)).unique
    (hasSum_zero.congr_fun fun i => ?_)
  have h1 (y : E) : ⟪e i, degenerateProjection P Φ (Φ y)⟫ = ⟪degenerateProjection P Φ (e i), Φ y⟫ :=
    (Submodule.inner_starProjection_left_eq_right _ _ _).symm
  simp only [Function.comp_apply, h1]
  rw [← featureCovariance_diagonal hi, inner_degenerateProjection]

variable [IsProbabilityMeasure S₀] (hb : 0 < b) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
  (hB : ∀ x, ‖Φ x‖ ≤ B)
include hb hc1 hΦ hB



theorem ae_orthogonal_localState (hc0 : 0 ≤ c) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P), ∀ m : ℕ,
      degenerateProjection P Φ (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P) =
        decay b c m • degenerateProjection P Φ (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P) := by
  have hi : MemLp Φ 2 P := memLp_two_of_norm_le hΦ hB P
  have h1 : ∀ᵐ y ∂P, degenerateProjection P Φ (Φ y - ∫ z, Φ z ∂P) = 0 := by
    have h2 := featureVariance_orthogonal (P := P) hi
    have h3 : MemLp (fun y => degenerateProjection P Φ (Φ y)) 2 P :=
      (degenerateProjection P Φ).comp_memLp' hi
    have h4 : ∫ y, degenerateProjection P Φ (Φ y) ∂P = degenerateProjection P Φ (∫ y, Φ y ∂P) :=
      (degenerateProjection P Φ).integral_comp_comm (hi.integrable one_le_two)
    rw [featureVariance_eq h3] at h2
    have h6 : Integrable (fun y => ‖degenerateProjection P Φ (Φ y) -
        ∫ y, degenerateProjection P Φ (Φ y) ∂P‖ ^ 2) P :=
      (h3.sub (memLp_const _)).norm.integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h6).1 h2] with y hy
    rw [map_sub, ← h4]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hy)
  have h5 (i : ℕ) : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P),
      degenerateProjection P Φ (Φ (y i) - ∫ z, Φ z ∂P) = 0 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h5] with y hy m
  rw [integral_localState_sub hb hc0 hc1 hΦ hB, map_add, map_smul, map_sum, Finset.sum_eq_zero,
    add_zero]
  intro i _
  rw [map_smul, hy i, smul_zero]



theorem ae_tendsto_orthogonal (hc : 1 / 2 < c) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun m : ℕ =>
      √(m : ℝ) • degenerateProjection P Φ (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)) atTop
        (𝓝 0) := by
  filter_upwards [ae_orthogonal_localState (S₀ := S₀) hb hc1 hΦ hB (one_half_pos.trans hc).le]
    with y hy
  have h1 := (tendsto_sqrt_mul_decay hb hc hc1).smul_const
    (degenerateProjection P Φ (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P))
  rw [zero_smul] at h1
  exact h1.congr fun m => by rw [hy m, smul_smul]

end CovarianceLoss.CellStreams
