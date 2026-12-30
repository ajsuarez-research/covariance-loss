import CovarianceLoss.RegressionDesign

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {D : ℝ}

noncomputable def varianceTail (V : ℕ → H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ)
    (n : ℕ) (u : H) : ℝ :=
  ∑' j : ℕ, ⟪u, weight (V (n + j)) (x (n + j)) (s (n + j))⟫ ^ 2

theorem Updates.drop_nonneg (h : Updates V x) (h0 : (V 0).IsPositive) (u : H) (j : ℕ) :
    0 ≤ ⟪u, V j u⟫ - ⟪u, V (j + 1) u⟫ := by
  rw [h.drop]
  exact mul_nonneg (gain_pos (h.positive h0 j) _).le (sq_nonneg _)

theorem Updates.hasSum_drop (h : Updates V x) (h0 : (V 0).IsPositive)
    (hv : Tendsto V atTop (𝓝 0)) (u : H) (n : ℕ) :
    HasSum (fun j : ℕ ↦ ⟪u, V (n + j) u⟫ - ⟪u, V (n + j + 1) u⟫) ⟪u, V n u⟫ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ h.drop_nonneg h0 u _) _]
  have hf : Continuous (fun T : H →L[ℝ] H ↦ ⟪u, T u⟫) := by fun_prop
  have ht := (hf.continuousAt.tendsto.comp
    (hv.comp (tendsto_atTop_mono (f := id) (fun j ↦ Nat.le_add_left j n) tendsto_id))).const_sub
    ⟪u, V n u⟫
  have he : (0 : H →L[ℝ] H) u = 0 := rfl
  rw [he, inner_zero_right, sub_zero] at ht
  refine ht.congr fun k ↦ ?_
  simp only [Function.comp_apply]
  simpa only [Nat.add_zero, ← Nat.add_assoc] using
    (Finset.sum_range_sub' (fun j ↦ ⟪u, V (n + j) u⟫) k).symm

theorem Updates.hasSum_tail (h : Updates V x) (h0 : (V 0).IsPositive)
    (hv : Tendsto V atTop (𝓝 0)) (hs : ∀ m, |s m| ≤ D) (u : H) (n : ℕ) :
    HasSum (fun j : ℕ ↦ ⟪u, weight (V (n + j)) (x (n + j)) (s (n + j))⟫ ^ 2)
      (varianceTail V x s n u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_
    ((h.hasSum_drop h0 hv u n).summable.mul_left (D ^ 2))
  intro j
  rw [h.weight_sq]
  apply mul_le_mul_of_nonneg_right _ (h.drop_nonneg h0 u _)
  exact (mul_le_of_le_one_right (sq_nonneg _) (gain_le_one (h.positive h0 _) _)).trans
    (sq_le_sq.mpr ((hs _).trans (le_abs_self _)))

theorem Updates.tail_error (h : Updates V x) (h0 : (V 0).IsPositive)
    (hv : Tendsto V atTop (𝓝 0)) (hs : ∀ m, |s m| ≤ D) (u : H) (n : ℕ)
    {c ε : ℝ} (he : ∀ m ≥ n, |s m ^ 2 * gain (V m) (x m) - c| ≤ ε) :
    |varianceTail V x s n u - c * ⟪u, V n u⟫| ≤ ε * ⟪u, V n u⟫ := by
  have hd := h.hasSum_drop h0 hv u n
  have ht := (h.hasSum_tail h0 hv hs u n).sub (hd.mul_left c)
  rw [← ht.tsum_eq, ← Real.norm_eq_abs, ← (hd.mul_left ε).tsum_eq]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum (fun j ↦ ?_) (hd.mul_left ε).summable)
  rw [Real.norm_eq_abs, h.weight_sq, ← sub_mul, abs_mul,
    abs_of_nonneg (h.drop_nonneg h0 u _)]
  exact mul_le_mul_of_nonneg_right (he _ (Nat.le_add_right _ _)) (h.drop_nonneg h0 u _)

end CovarianceLoss.HilbertCoupling.FixedDesign
