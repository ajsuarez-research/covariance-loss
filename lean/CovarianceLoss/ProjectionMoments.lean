import CovarianceLoss.CompactApproximation
import CovarianceLoss.BasisVariance

open MeasureTheory Filter Topology InnerProductSpace Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {b : ι → H}

theorem projection_residual (hb : Orthonormal ℝ b) (s : Finset ι) (x : H) :
    ‖x - ∑ i ∈ s, ⟪b i, x⟫ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪b i, x⟫‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i ∈ s, ⟪b i, x⟫ • b i),
    hb.inner_sum (fun i ↦ ⟪b i, x⟫) (fun i ↦ ⟪b i, x⟫) s, inner_sum]
  simp only [real_inner_smul_right, real_inner_comm x, Real.norm_eq_abs, sq_abs, starRingEnd_apply,
    star_trivial, ← sq]
  ring

theorem compact_projection_range (hb : Orthonormal ℝ b) (s : Finset ι) (M : ℝ) :
    ∃ K : Set H, IsCompact K ∧ ∀ x : H, ‖x‖ ≤ M → (∑ i ∈ s, ⟪b i, x⟫ • b i) ∈ K := by
  let f := fun a : ι → ℝ ↦ ∑ i ∈ s, a i • b i
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨f '' Icc (fun _ ↦ -M) (fun _ ↦ M), isCompact_Icc.image hc, fun x hx ↦ ?_⟩
  have h (i : ι) : |⟪b i, x⟫| ≤ M := by
    simpa [hb.1 i] using (abs_real_inner_le_norm (b i) x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  exact ⟨fun i ↦ ⟪b i, x⟫, ⟨fun i ↦ (abs_le.mp (h i)).1, fun i ↦ (abs_le.mp (h i)).2⟩, rfl⟩

variable [MeasurableSpace H] {μ : Measure H}

theorem projection_integral (hb : Orthonormal ℝ b) (s : Finset ι) (hi : MemLp id 2 μ) :
    let f := fun x : H ↦ ‖x - ∑ i ∈ s, ⟪b i, x⟫ • b i‖ ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      (∫ x, ‖x‖ ^ 2 ∂μ) - ∑ i ∈ s, ∫ x, ‖⟪b i, x⟫‖ ^ 2 ∂μ := by
  have h (i : ι) (_ : i ∈ s) : Integrable (fun x : H ↦ ‖⟪b i, x⟫‖ ^ 2) μ :=
    (hi.const_inner (𝕜 := ℝ) (b i)).norm.integrable_sq
  have h0 : Integrable (fun x : H ↦ ‖x‖ ^ 2) μ := hi.norm.integrable_sq
  have ht := integrable_finsetSum s h
  simp only [projection_residual hb]
  exact ⟨h0.sub ht, (integral_sub h0 ht).trans (by rw [integral_finsetSum s h])⟩

omit [InnerProductSpace ℝ H] in
theorem measure_norm_ge_of_second [IsFiniteMeasure μ] {r δ : ℝ} (hr : 0 < r)
    {f : H → H} (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) μ)
    (he : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ r ^ 2 * δ) :
    μ {x | r ≤ ‖f x‖} ≤ ENNReal.ofReal δ := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hi (r ^ 2)
  have ht := le_of_mul_le_mul_left (hm.trans he) (sq_pos_of_pos hr)
  have h := ENNReal.ofReal_le_ofReal ht
  rw [ofReal_measureReal] at h
  exact (measure_mono (fun x hx ↦ pow_le_pow_left₀ hr.le hx 2)).trans h

end CovarianceLoss.HilbertCoupling
