import CovarianceLoss.SupremumTests

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

open scoped NNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

theorem log_variance (v : ℝ≥0) {t : ℝ} (ht : t ≠ 0) :
    -2 * Real.log ‖charFun (gaussianReal 0 v) t‖ / t ^ 2 = (v : ℝ) := by
  rw [charFun_gaussianReal, Complex.norm_exp, Real.log_exp]
  push_cast
  rw [mul_zero, zero_mul, zero_sub]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

theorem tendsto_centered {v : ℕ → ℝ≥0} {s : ℝ≥0}
    (hv : Tendsto (fun j ↦ (v j : ℝ)) atTop (𝓝 (s : ℝ))) (u : ℝ) :
    Tendsto (fun j ↦ charFun (gaussianReal 0 (v j)) u) atTop (𝓝 (charFun (gaussianReal 0 s) u)) := by
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  exact (((hv.ofReal.mul_const ((u : ℂ) ^ 2)).div_const 2).neg).cexp

theorem centered_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℕ → ℝ≥0}
    (h : ∀ t : ℝ, Tendsto (fun j ↦ charFun (gaussianReal 0 (v j)) t)
      atTop (𝓝 (charFun μ t))) :
    ∃ s : ℝ≥0, μ = gaussianReal 0 s := by
  have h₀ : charFun μ 0 ≠ 0 := by simp [charFun_zero]
  have he := (continuous_charFun.continuousAt.eventually_ne h₀).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht, hne⟩ := (eventually_mem_nhdsWithin.and he).exists
  let a := -2 * Real.log ‖charFun μ t‖ / t ^ 2
  have hv : Tendsto (fun j ↦ (v j : ℝ)) atTop (𝓝 a) := by
    have hl := (h t).norm.log (norm_ne_zero_iff.mpr hne)
    refine ((hl.const_mul (-2)).div_const (t ^ 2)).congr' (Eventually.of_forall ?_)
    intro j
    exact log_variance _ (ne_of_gt ht)
  have ha := ge_of_tendsto hv (Eventually.of_forall fun j ↦ (v j).val_nonneg)
  let s : ℝ≥0 := ⟨a, ha⟩
  refine ⟨s, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  refine tendsto_nhds_unique (h u) ?_
  exact tendsto_centered hv u

end CovarianceLoss.HilbertCoupling.QuantileProcess
