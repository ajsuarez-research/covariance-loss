import CovarianceLoss.GaussianInterval.BootstrapLimit
import CovarianceLoss.GaussianInterval.BrownianReflection








namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

 
noncomputable def truncated {G : ℝ → ℝ} (hG : Continuous G) (h0 : ∀ y, 0 ≤ G y) (N : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => min (G y) N) (by fun_prop) N fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h0 y) (Nat.cast_nonneg N))]
    exact min_le_right _ _

section Truncated

variable {G : ℝ → ℝ} (hG : Continuous G) (h0 : ∀ y, 0 ≤ G y)

theorem truncated_apply (N : ℕ) (y : ℝ) : truncated hG h0 N y = min (G y) N := rfl

theorem truncated_nonneg (N : ℕ) (y : ℝ) : 0 ≤ truncated hG h0 N y :=
  le_min (h0 y) (Nat.cast_nonneg N)

theorem monotone_truncated (y : ℝ) : Monotone fun N => ENNReal.ofReal (truncated hG h0 N y) :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))

theorem tendsto_truncated (y : ℝ) :
    Tendsto (fun N => ENNReal.ofReal (truncated hG h0 N y)) atTop (𝓝 (ENNReal.ofReal (G y))) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (G y)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [truncated_apply, min_eq_left (hN₀.trans (by exact_mod_cast hN))]

 
theorem tendsto_lintegral_truncated {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) :
    Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (truncated hG h0 N (f ω)) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (G (f ω)) ∂μ)) :=
  lintegral_tendsto_of_tendsto_of_monotone
    (fun N => (((truncated hG h0 N).continuous.measurable.comp hf).ennreal_ofReal).aemeasurable)
    (ae_of_all _ fun ω => monotone_truncated hG h0 (f ω))
    (ae_of_all _ fun ω => tendsto_truncated hG h0 (f ω))

end Truncated

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0}

 
theorem lintegral_stop_heat (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) (hT1 : ∀ ω, T ω ≤ 1) {G : ℝ → ℝ}
    (hG : Continuous G) (h0 : ∀ y, 0 ≤ G y) :
    ∫⁻ ω, ENNReal.ofReal (G (B 1 ω)) ∂P =
      ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (G (B (T ω) ω + y)) ∂(gaussianReal 0 (1 - T ω)) ∂P := by
  have hTm : Measurable T := measurable_of_isStoppingTime hT
  have hheat (N : ℕ) (ω : Ω) : ENNReal.ofReal (heat (1 - T ω) (truncated hG h0 N) (B (T ω) ω)) =
      ∫⁻ y, ENNReal.ofReal (truncated hG h0 N (B (T ω) ω + y)) ∂(gaussianReal 0 (1 - T ω)) := by
    rw [heat]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun y => truncated_nonneg hG h0 N _)
    exact Integrable.of_bound (((truncated hG h0 N).continuous.measurable.comp
      (measurable_const.add measurable_id)).aestronglyMeasurable) ‖truncated hG h0 N‖
        (ae_of_all _ fun y => (truncated hG h0 N).norm_coe_le_norm _)
  have h1 (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (truncated hG h0 N (B 1 ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (heat (1 - T ω) (truncated hG h0 N) (B (T ω) ω)) ∂P := by
    have h2 := hB.setIntegral_heat hT hT1 MeasurableSet.univ (truncated hG h0 N)
    simp only [Measure.restrict_univ] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal (hB.integrable_bcf _ 1)
      (ae_of_all _ fun ω => truncated_nonneg hG h0 N _), h2,
      ofReal_integral_eq_lintegral_ofReal (hB.integrable_heat_time _ hTm)
        (ae_of_all _ fun ω => integral_nonneg fun y => truncated_nonneg hG h0 N _)]
  refine tendsto_nhds_unique (tendsto_lintegral_truncated hG h0 P (hB.measurable 1)) ?_
  simp only [h1]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun N => ((hB.measurable_heat_time _ hTm).ennreal_ofReal).aemeasurable)
    (ae_of_all _ fun ω N M hNM => ?_) (ae_of_all _ fun ω => ?_)
  · beta_reduce
    rw [hheat, hheat]
    exact lintegral_mono fun y => monotone_truncated hG h0 _ hNM
  · simp only [hheat]
    exact tendsto_lintegral_truncated hG h0 _ (measurable_const.add measurable_id)

 
theorem lintegral_add_sq_gaussianReal (v : ℝ≥0) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((x + y) ^ 2) ∂(gaussianReal 0 v) = ENNReal.ofReal (x ^ 2 + v) := by
  have h1 := lintegral_sq_gaussianReal v
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun y => sq_nonneg y)).1
      (by rw [h1]; exact ENNReal.coe_ne_top)
  have h2 : ∫ y, y ^ 2 ∂(gaussianReal 0 v) = v := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg y) (by fun_prop), h1,
      ENNReal.coe_toReal]
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 v) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi).integrable one_le_two
  have h3 : ∫ y, y ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have h4 (y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
  have hi2 : Integrable (fun y : ℝ => x ^ 2 + 2 * x * y) (gaussianReal 0 v) :=
    (integrable_const _).add (hid.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal (by simp only [h4]; exact hi2.add hi)
    (ae_of_all _ fun y => sq_nonneg _)]
  simp only [h4]
  rw [integral_add hi2 hi, integral_add (integrable_const _) (hid.const_mul _), integral_const_mul,
    h2, h3, integral_const, probReal_univ, one_smul, mul_zero, add_zero]

 
theorem integral_sq_stop (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) (hT1 : ∀ ω, T ω ≤ 1) :
    Integrable (fun ω => B (T ω) ω ^ 2) P ∧
      ∫ ω, B (T ω) ω ^ 2 ∂P = ∫ ω, (T ω : ℝ) ∂P := by
  have := hB.isProbabilityMeasure
  have hTm : Measurable T := measurable_of_isStoppingTime hT
  have hU : Measurable fun ω => B (T ω) ω := by
    simpa only [add_zero] using hB.measurable_time hTm 0
  have hTi : Integrable (fun ω => (T ω : ℝ)) P :=
    Integrable.of_bound hTm.coe_nnreal_real.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast hT1 ω)
  have h1 := lintegral_stop_heat hB hT hT1 (G := fun y => y ^ 2) (by fun_prop) fun y => sq_nonneg y
  simp only [lintegral_add_sq_gaussianReal] at h1
  have h2 : ∫⁻ ω, ENNReal.ofReal (B 1 ω ^ 2) ∂P = 1 := by
    have h3 := (hB.isPreBrownian.hasLaw_eval 1).map_eq
    rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (y ^ 2)) (by fun_prop) (hB.measurable 1),
      h3, lintegral_sq_gaussianReal, ENNReal.coe_one]
  rw [h2] at h1
  have h0 (ω : Ω) : (0 : ℝ) ≤ B (T ω) ω ^ 2 + ((1 - T ω : ℝ≥0) : ℝ) := by positivity
  have hm : Measurable fun ω => B (T ω) ω ^ 2 + ((1 - T ω : ℝ≥0) : ℝ) :=
    (hU.pow_const 2).add (measurable_const.sub hTm).coe_nnreal_real
  have hi : Integrable (fun ω => B (T ω) ω ^ 2 + ((1 - T ω : ℝ≥0) : ℝ)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ h0)).1
      (by rw [← h1]; exact ENNReal.one_ne_top)
  have h4 : ∫ ω, (B (T ω) ω ^ 2 + ((1 - T ω : ℝ≥0) : ℝ)) ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, ← h1,
      ENNReal.toReal_one]
  have hc (ω : Ω) : ((1 - T ω : ℝ≥0) : ℝ) = 1 - T ω := NNReal.coe_sub (hT1 ω)
  simp only [hc] at hi h4
  have hi' : Integrable (fun ω => B (T ω) ω ^ 2) P := by
    refine (hi.sub ((integrable_const (1 : ℝ)).sub hTi)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hj : Integrable (fun ω => 1 - (T ω : ℝ)) P := (integrable_const _).sub hTi
  refine ⟨hi', ?_⟩
  rw [integral_add hi' hj, integral_sub (integrable_const _) hTi, integral_const, probReal_univ,
    one_smul] at h4
  linarith

end CovarianceLoss.SparseBarriers
