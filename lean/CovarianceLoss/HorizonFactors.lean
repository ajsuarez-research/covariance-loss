import CovarianceLoss.HorizonRescaling

open Filter Topology

namespace CovarianceLoss.GaussianInterval.HarmonicRule

variable {a : ℝ}

theorem horizon_exact_weight (ha : 0 < a) (n k : ℕ) (hk : 0 < k) :
    let θ := (k : ℝ) / (a + n + k)
    Real.sqrt ((a + n + k) / k) * θ = Real.sqrt θ ∧
      Real.sqrt θ ∈ Set.Ioo (0 : ℝ) 1 := by
  intro θ
  have h0 : 0 < θ := by unfold θ; positivity
  have h1 : θ < 1 := by
    unfold θ
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_left _ (by positivity)
  have he : (a + n + k) / k = θ⁻¹ := (inv_div _ _).symm
  refine ⟨?_, Real.sqrt_pos_of_pos h0, ?_⟩
  · rw [he, Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt h0.le]
  · simpa using Real.sqrt_lt_sqrt h0.le h1

theorem horizon_factor_ratio (ha : 0 < a) (n k : ℕ) (hk : 0 < k) :
    Real.sqrt ((a + n + k) / k) / Real.sqrt ((1 - (n : ℝ) / (n + k))⁻¹) =
      Real.sqrt (1 + a / (n + k)) := by
  rw [(horizon_factors ha n k hk).1, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

theorem horizon_proportional_factors (ha : 0 < a) {r : ℝ} (hr : 1 < r) {k : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r)) :
    (∀ᶠ n in atTop, 0 < k n) ∧
    Tendsto (fun n : ℕ ↦ (a + n + k n + 1) / k n) atTop (𝓝 (r / (r - 1))) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt ((a + n + k n) / k n) /
      Real.sqrt ((1 - (n : ℝ) / (n + k n))⁻¹)) atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 (r - 1)) := by
    refine (h.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
    rw [add_div, div_self (by positivity), add_sub_cancel_left]
  have hk : ∀ᶠ n in atTop, 0 < k n := by
    filter_upwards [hk'.eventually_const_lt (sub_pos.mpr hr)] with n he
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at he
  refine ⟨hk, ?_, ?_⟩
  · have ht := ((hn.const_div_atTop (a + 1)).add h).div hk' (by linarith)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hk] with n hpos hkn
    change ((a + 1) / n + ((n : ℝ) + k n) / n) / ((k n : ℝ) / n) = _
    field_simp
    ring
  · have hN : Tendsto (fun n : ℕ ↦ (n : ℝ) + k n) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right (Nat.cast_nonneg (k n))) hn
    have ht := (tendsto_const_nhds (x := (1 : ℝ)) |>.add (hN.const_div_atTop a)).sqrt
    rw [add_zero, Real.sqrt_one] at ht
    refine ht.congr' ?_
    filter_upwards [hk] with n hkn
    exact (horizon_factor_ratio ha n (k n) hkn).symm

end CovarianceLoss.GaussianInterval.HarmonicRule
