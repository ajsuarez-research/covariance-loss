import Probability.Gaussian
import CovarianceLoss.GaussianInterval.StoppedPath
import CovarianceLoss.Intervention.LevelIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
















open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology unitInterval

namespace CovarianceLoss.Intervention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℝ}



structure IsBridge (β : I → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess β P
  measurable : ∀ t, Measurable (β t)
  continuous : ∀ ω, Continuous fun t => β t ω
  integral_eq_zero : ∀ t, ∫ ω, β t ω ∂P = 0
  covariance_eq : ∀ s t : I, cov[β s, β t; P] = min (s : ℝ) t - s * t

theorem IsBridge.isProbabilityMeasure {β : I → Ω → ℝ} (h : IsBridge β P) :
    IsProbabilityMeasure P :=
  h.isGaussianProcess.isProbabilityMeasure

theorem IsBridge.memLp_two {β : I → Ω → ℝ} (h : IsBridge β P) (t : I) : MemLp (β t) 2 P :=
  (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

 
theorem isBridge_of_isNormalizedBrownian {B : ℝ≥0 → Ω → ℝ} (hB : IsNormalizedBrownian B P) :
    IsBridge (fun (t : I) ω => B (unitInterval.toNNReal t) ω - t * B 1 ω) P := by
  have hG := hB.isPreBrownian.isGaussianProcess
  have := hG.isProbabilityMeasure
  have hL (t : ℝ≥0) : MemLp (fun ω => B t ω) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have hc (c : ℝ) : MemLp (fun ω => c * B 1 ω) 2 P := (hL 1).const_mul c
  refine ⟨?_, fun t => ?_, fun ω => ?_, fun t => ?_, fun s t => ?_⟩
  · classical
    exact hG.of_isGaussianProcess fun t => ⟨{unitInterval.toNNReal t, 1},
      { toFun := fun x => x ⟨unitInterval.toNNReal t, by simp⟩ - t * x ⟨1, by simp⟩
        map_add' := fun x y => by
          simp only [Pi.add_apply]
          ring
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }, fun ω => rfl⟩
  · exact (hB.measurable _).sub ((hB.measurable 1).const_mul _)
  · exact ((hB.continuous ω).comp unitInterval.toNNReal_continuous).sub
      (continuous_subtypeVal.mul continuous_const)
  · rw [integral_sub ((hL _).integrable one_le_two) ((hc _).integrable one_le_two),
      integral_const_mul]
    have h1 (u : ℝ≥0) : ∫ ω, B u ω ∂P = 0 := hB.isPreBrownian.integral_eval u
    rw [h1, h1, mul_zero, sub_zero]
  · have hcov (u v : ℝ≥0) : cov[fun ω => B u ω, fun ω => B v ω; P] = min (u : ℝ) v := by
      rw [hB.isPreBrownian.covariance_fun_eval]
      exact NNReal.coe_min u v
    have h1 := covariance_fun_sub_left (hL (unitInterval.toNNReal s)) (hc s)
      ((hL (unitInterval.toNNReal t)).sub (hc t))
    have h2 := covariance_fun_sub_right (hL (unitInterval.toNNReal s))
      (hL (unitInterval.toNNReal t)) (hc t)
    have h3 := covariance_fun_sub_right (hc s) (hL (unitInterval.toNNReal t)) (hc t)
    refine h1.trans ?_
    refine (congrArg₂ (· - ·) h2 h3).trans ?_
    rw [covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
      covariance_const_mul_right, hcov, hcov, hcov, hcov, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, NNReal.coe_one, min_eq_left s.2.2, min_eq_right t.2.2, min_self]
    ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem indicator_Ici_eq (y : ℝ) :
    (fun x : ℝ => (Ici x).indicator (fun _ => (1 : ℝ)) y) = (Iic y).indicator fun _ => 1 := by
  funext x
  by_cases hx : x ≤ y
  · simp [hx]
  · simp [hx]

private theorem memLp_indicator_Ici (y : ℝ) :
    MemLp (fun x : ℝ => (Ici x).indicator (fun _ => (1 : ℝ)) y) 2 ν := by
  rw [indicator_Ici_eq]
  exact memLp_indicator_const 2 measurableSet_Iic.nullMeasurableSet 1
    (Or.inr (measure_ne_top ν _))

 
theorem covariance_indicator_Ici (y z : ℝ) :
    cov[fun x : ℝ => (Ici x).indicator (fun _ => (1 : ℝ)) y,
      fun x : ℝ => (Ici x).indicator (fun _ => (1 : ℝ)) z; ν] =
      min (level ν y : ℝ) (level ν z) - level ν y * level ν z := by
  have h1 (y : ℝ) : ∫ x, (Iic y).indicator (fun _ => (1 : ℝ)) x ∂ν = level ν y := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, coe_level]
  have h2 : (Iic y).indicator (fun _ => (1 : ℝ)) * (Iic z).indicator (fun _ => (1 : ℝ)) =
      (Iic (min y z)).indicator fun _ => 1 := by
    rw [← Iic_inter_Iic]
    exact inter_indicator_one.symm
  have h3 := covariance_eq_sub (μ := ν) (memLp_indicator_Ici y) (memLp_indicator_Ici z)
  rw [h3, indicator_Ici_eq, indicator_Ici_eq, h2, h1, h1, h1]
  congr 1
  rw [(monotone_level ν).map_min]
  exact Monotone.map_min fun _ _ h => h

variable {β : I → Ω → ℝ}

 
theorem hasGaussianLaw_endpointSum (hβ : IsBridge β P) (b : ℝ) (N : ℕ) :
    HasGaussianLaw (fun ω => endpointSum b N fun y => β (level ν y) ω) P := by
  have h1 := (hβ.isGaussianProcess.comp_right fun k : ℕ => level ν (endpoint b N k)).smul
    fun _ => 2 * b / N
  have h2 : HasGaussianLaw (fun ω => ∑ k ∈ Finset.range N,
      (2 * b / N) • β (level ν (endpoint b N k)) ω) P := h1.hasGaussianLaw_fun_sum
  exact h2

theorem integral_endpointSum (hβ : IsBridge β P) (b : ℝ) (N : ℕ) :
    ∫ ω, endpointSum b N (fun y => β (level ν y) ω) ∂P = 0 := by
  have := hβ.isProbabilityMeasure
  unfold endpointSum
  rw [integral_finsetSum _ fun k _ => ((hβ.memLp_two _).integrable one_le_two).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, hβ.integral_eq_zero, mul_zero]

 
theorem variance_endpointSum (hβ : IsBridge β P) (b : ℝ) (N : ℕ) :
    Var[fun ω => endpointSum b N fun y => β (level ν y) ω; P] =
      Var[fun x => endpointSum b N fun y => (Ici x).indicator (fun _ => (1 : ℝ)) y; ν] := by
  have := hβ.isProbabilityMeasure
  unfold endpointSum
  rw [variance_fun_sum' fun k _ => (hβ.memLp_two _).const_mul _,
    variance_fun_sum' fun k _ => (memLp_indicator_Ici _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_indicator_Ici]
  congr 2
  exact hβ.covariance_eq _ _

private theorem continuousWithinAt_indicator_Ici (x y : ℝ) :
    ContinuousWithinAt (fun z => (Ici x).indicator (fun _ => (1 : ℝ)) z) (Ici y) y := by
  by_cases h : x ≤ y
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun z hz => ?_) ?_
    · exact indicator_of_mem (mem_Ici.2 (h.trans hz)) _
    · exact indicator_of_mem (mem_Ici.2 h) _
  · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds (not_le.1 h)] with z hz
    exact (indicator_of_notMem (fun h' => absurd (mem_Ici.1 h') (not_le.2 hz)) _).symm

 
theorem tendsto_variance_endpointSum (hb : 0 ≤ b) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-b) b) :
    Tendsto (fun N => Var[fun x => endpointSum b N fun y =>
      (Ici x).indicator (fun _ => (1 : ℝ)) y; ν]) atTop (𝓝 Var[fun x => x; ν]) := by
  let T : ℕ → ℝ → ℝ := fun N x => endpointSum b N fun y => (Ici x).indicator (fun _ => (1 : ℝ)) y
  have hT1 (x y : ℝ) : |(Ici x).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    simp only [indicator]
    split_ifs <;> simp
  have hT2 (N : ℕ) (x : ℝ) : |T N x| ≤ 2 * b * 1 :=
    abs_endpointSum_le hb zero_le_one (hT1 x)
  have hT3 (N : ℕ) : Measurable (T N) := by
    refine Finset.measurable_sum _ fun k _ => Measurable.const_mul ?_ _
    rw [indicator_Ici_eq]
    exact measurable_const.indicator measurableSet_Iic
  have hT4 : ∀ᵐ x ∂ν, Tendsto (fun N => T N x) atTop (𝓝 (b - x)) := by
    filter_upwards [hν] with x hx
    have h1 := tendsto_endpointSum (φ := fun y => (Ici x).indicator (fun _ => (1 : ℝ)) y) hb
      (measurable_const.indicator measurableSet_Ici) (hT1 x)
      (continuousWithinAt_indicator_Ici x)
    rwa [integral_indicator_Ici hx] at h1
  have hT5 : Tendsto (fun N => ∫ x, T N x ∂ν) atTop (𝓝 (∫ x, (b - x) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2 * b * 1)
      (fun N => (hT3 N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ (hT2 N)) hT4
  have hT6 : Tendsto (fun N => ∫ x, T N x ^ 2 ∂ν) atTop (𝓝 (∫ x, (b - x) ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * b * 1) ^ 2)
      (fun N => ((hT3 N).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun x => ?_) (hT4.mono fun x hx => hx.pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT2 N x) 2
  have hL (N : ℕ) : MemLp (T N) 2 ν :=
    MemLp.of_bound (hT3 N).aestronglyMeasurable (2 * b * 1) (ae_of_all _ (hT2 N))
  have hL' : MemLp (fun x : ℝ => b - x) 2 ν :=
    MemLp.of_bound (measurable_const.sub measurable_id).aestronglyMeasurable (2 * b)
      (hν.mono fun x hx => abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have h7 : Var[fun x : ℝ => x; ν] = Var[fun x : ℝ => b - x; ν] :=
    (variance_const_sub (X := fun x : ℝ => x) measurable_id.aestronglyMeasurable b).symm
  have h8 : ∀ N, Var[T N; ν] = ∫ x, T N x ^ 2 ∂ν - (∫ x, T N x ∂ν) ^ 2 := fun N =>
    variance_eq_sub (hL N)
  have h9 : Var[fun x : ℝ => b - x; ν] = ∫ x, (b - x) ^ 2 ∂ν - (∫ x, (b - x) ∂ν) ^ 2 :=
    variance_eq_sub hL'
  rw [h7, h9]
  exact (hT6.sub (hT5.pow 2)).congr fun N => (h8 N).symm



theorem map_eq_gaussianReal_of_tendsto [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {S' : Ω → ℝ}
    {v : ℕ → ℝ} {v' : ℝ} (hS : ∀ N, Measurable (S N))
    (hS' : ∀ ω, Tendsto (fun N => S N ω) atTop (𝓝 (S' ω)))
    (hl : ∀ N, P.map (S N) = gaussianReal 0 (v N).toNNReal) (hv : Tendsto v atTop (𝓝 v')) :
    P.map S' = gaussianReal 0 v'.toNNReal := by
  have hm : Measurable S' := measurable_of_tendsto_metrizable hS (tendsto_pi_nhds.2 hS')
  exact Agreement.Probability.map_eq_gaussianReal_of_tendsto hS hm
    (ae_of_all _ hS') ((continuous_real_toNNReal.tendsto _).comp hv) hl

 
theorem IsBridge.tendsto_endpointSum (hβ : IsBridge β P) (hb : 0 ≤ b) (ω : Ω) :
    Tendsto (fun N => endpointSum b N fun y => β (level ν y) ω) atTop
      (𝓝 (∫ y in (-b)..b, β (level ν y) ω)) := by
  obtain ⟨C, hC⟩ := (isCompact_range (hβ.continuous ω)).isBounded.exists_norm_le
  exact Intervention.tendsto_endpointSum hb
    ((hβ.continuous ω).measurable.comp (measurable_level ν)) (fun y => hC _ (mem_range_self _))
    (continuousWithinAt_comp_level ν fun t => (hβ.continuous ω).continuousWithinAt)

theorem IsBridge.measurable_integral (hβ : IsBridge β P) (hb : 0 ≤ b) :
    Measurable fun ω => ∫ y in (-b)..b, β (level ν y) ω :=
  measurable_of_tendsto_metrizable
    (fun _ => Finset.measurable_sum _ fun _ _ => (hβ.measurable _).const_mul _)
    (tendsto_pi_nhds.2 fun ω => hβ.tendsto_endpointSum hb ω)



theorem map_integral_bridge (hβ : IsBridge β P) (hb : 0 ≤ b) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-b) b) :
    P.map (fun ω => ∫ y in (-b)..b, β (level ν y) ω) =
      gaussianReal 0 Var[fun x => x; ν].toNNReal := by
  have := hβ.isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun N ω => endpointSum b N fun y => β (level ν y) ω
  have hS2 (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun k _ => (hβ.measurable _).const_mul _
  have hS3 (N : ℕ) : P.map (S N) = gaussianReal 0 Var[S N; P].toNNReal := by
    have h := (hasGaussianLaw_endpointSum (ν := ν) hβ b N).map_eq_gaussianReal
    rwa [integral_endpointSum hβ b N] at h
  exact map_eq_gaussianReal_of_tendsto hS2 (fun ω => hβ.tendsto_endpointSum hb ω) hS3
    ((tendsto_variance_endpointSum hb hν).congr fun N => (variance_endpointSum hβ b N).symm)

end CovarianceLoss.Intervention
