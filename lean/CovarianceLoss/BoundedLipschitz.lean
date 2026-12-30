import CovarianceLoss.TransportWeak

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]

noncomputable def boundedLipschitz (P Q : Measure H) : ℝ≥0∞ :=
  ⨆ (f : H → ℝ) (_ : ∀ x, |f x| ≤ 1) (_ : LipschitzWith 1 f),
    ENNReal.ofReal |(∫ x, f x ∂P) - ∫ x, f x ∂Q|

omit [BorelSpace H] in
theorem boundedLipschitz_test (P Q : Measure H) {f : H → ℝ} (hb : ∀ x, |f x| ≤ 1)
    (hf : LipschitzWith 1 f) :
    ENNReal.ofReal |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ boundedLipschitz P Q :=
  le_iSup_of_le f (le_iSup_of_le hb (le_iSup_of_le hf le_rfl))

theorem boundedLipschitz_le_wassersteinTwo (P Q : Measure H) :
    boundedLipschitz P Q ≤ wassersteinTwo P Q := by
  refine iSup_le fun f ↦ iSup_le fun hb ↦ iSup_le fun hf ↦ ?_
  have hc (x y : H) : dist (f x) (f y) ≤ 1 + 1 := by
    apply (dist_le_norm_add_norm _ _).trans
    simpa only [Real.norm_eq_abs] using add_le_add (hb x) (hb y)
  have h := lipschitz_test_transport (P := P) (Q := Q) f hc zero_lt_one hf
  simp only [NNReal.coe_one, one_pow, ENNReal.ofReal_one, one_mul] at h
  rw [wassersteinTwo, one_div, ← ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
    (ENNReal.ofReal _)]
  norm_num
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact h

theorem tendsto_weak_of_boundedLipschitz [Nonempty H] {P : ProbabilityMeasure H}
    {Q : ℕ → ProbabilityMeasure H}
    (ht : Tendsto (fun n ↦ boundedLipschitz (Q n : Measure H) (P : Measure H)) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 P) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hb⟩ ⟨L, hf⟩
  let z := Classical.choice ‹Nonempty H›
  let D := |C| + |f z| + L + 1
  have hd : 0 < D := by unfold D; positivity
  let g := fun x ↦ (D⁻¹ : ℝ) * f x
  have hg (x : H) : |g x| ≤ 1 := by
    have hx := (abs_sub_abs_le_abs_sub (f x) (f z)).trans
      ((Real.dist_eq _ _).symm.le.trans (hb x z))
    unfold g
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd]
    unfold D
    linarith [le_abs_self C, L.coe_nonneg]
  have hl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd]
    rw [← Real.dist_eq]
    exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (by unfold D; linarith [abs_nonneg C, abs_nonneg (f z)]) dist_nonneg)
  have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) (fun i ↦ boundedLipschitz_test (Q i : Measure H) (P : Measure H) hg hl)
  have hz : Tendsto (fun i ↦ ∫ x, g x ∂(Q i : Measure H)) atTop
      (𝓝 (∫ x, g x ∂(P : Measure H))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  simpa only [g, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] using
    hz.const_mul D

end CovarianceLoss.GaussianInterval
