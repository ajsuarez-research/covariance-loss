import CovarianceLoss.RegressionPrecision

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H}

theorem Updates.scaled_inverse [CompleteSpace H] (h : Updates V x)
    (h0 : (V 0).IsPositive) {A : H →L[ℝ] H} (ha : A * V 0 = 1)
    {C : H →L[ℝ] H} (hc : IsUnit C)
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i))
      atTop (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • V n) atTop (𝓝 (Ring.inverse C)) := by
  let F (n : ℕ) := (n : ℝ)⁻¹ • (A + ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i))
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hf : Tendsto F atTop (𝓝 C) := by
    simpa only [F, Pi.inv_apply, smul_add, zero_smul, zero_add] using (hi.smul_const A).add hx
  have ht : Tendsto (Ring.inverse ∘ F) atTop (𝓝 (Ring.inverse C)) :=
    (NormedRing.inverse_continuousAt hc.unit).tendsto.comp hf
  refine ht.congr' ?_
  filter_upwards [hf.eventually (Units.isOpen.mem_nhds hc), eventually_gt_atTop 0] with n hu hn
  have he : F n * ((n : ℝ) • V n) = 1 := by
    unfold F
    rw [smul_mul_assoc, mul_smul_comm, h.precision h0 ha,
      inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]
  change Ring.inverse (F n) = _
  calc
    _ = Ring.inverse (F n) * (F n * ((n : ℝ) • V n)) := by rw [he, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

theorem inverse_vanishes {L : H →L[ℝ] H}
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ) • V n) atTop (𝓝 L)) :
    Tendsto V atTop (𝓝 0) := by
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have ht := hi.smul hv
  rw [zero_smul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0) _

theorem gain_limit (hv : Tendsto V atTop (𝓝 0)) {B : ℝ} (hb : ∀ m, ‖x m‖ ≤ B) :
    Tendsto (fun m ↦ gain (V m) (x m)) atTop (𝓝 1) := by
  have hb0 := (norm_nonneg _).trans (hb 0)
  have h : Tendsto (fun m ↦ ⟪x m, V m (x m)⟫) atTop (𝓝 0) := by
    have ht := ((hv.norm.mul_const B).const_mul B)
    rw [norm_zero, zero_mul, mul_zero] at ht
    apply squeeze_zero_norm _ ht
    intro m
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb m)
      (((V m).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb m) (norm_nonneg _)))
      (norm_nonneg _) hb0)
  simpa [gain] using (h.const_add 1).inv₀ (by norm_num)

theorem form_limit {L : H →L[ℝ] H}
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ) • V n) atTop (𝓝 L)) (u : H) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ⟪u, V n u⟫) atTop (𝓝 ⟪u, L u⟫) := by
  have hf : Continuous (fun T : H →L[ℝ] H ↦ ⟪u, T u⟫) := by fun_prop
  refine (hf.continuousAt.tendsto.comp hv).congr fun n ↦ ?_
  exact real_inner_smul_right u (V n u) _

end CovarianceLoss.HilbertCoupling.FixedDesign
