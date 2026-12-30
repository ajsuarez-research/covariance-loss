import CovarianceLoss.GaussianInterval.FourthMoment
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import CovarianceLoss.RealL2









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
noncomputable def halfWidthSq (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawHalfWidth ν u ^ 2)

theorem halfWidthSq_le_second_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    halfWidthSq ν ≤ ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν :=
  lintegral_sq_lawHalfWidth_le ν

theorem eLpNorm_two_eq {f : ℝ → ℝ} (hf : Measurable f) :
    eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) =
      (∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (f p ^ 2)) ^ (1 / 2 : ℝ) := by
  exact CovarianceLoss.eLpNorm_two_eq_lintegral_sq hf.aestronglyMeasurable

theorem halfWidthSq_rpow (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    halfWidthSq ν ^ (1 / 2 : ℝ) =
      eLpNorm (fun u => lawHalfWidth ν u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [eLpNorm_two_eq (measurable_lawHalfWidth_right ν)]
  rfl

 
theorem lintegral_sq_lawHalfWidth_sub_le (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) ≤
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) := by
  have hG : Measurable fun p : ℝ => ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) :=
    (((measurable_lawQuantile_right ν).sub
      (measurable_lawQuantile_right ν')).pow_const 2).ennreal_ofReal
  have hm : Measurable fun u : ℝ =>
      ENNReal.ofReal ((lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) :=
    (((measurable_lawHalfWidth_right ν).sub
      (measurable_lawHalfWidth_right ν')).pow_const 2).ennreal_ofReal
  have hpt : ∀ u : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal ((lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) ≤
      ENNReal.ofReal ((lawQuantile ν ((1 + u) / 2) - lawQuantile ν' ((1 + u) / 2)) ^ 2) +
        ENNReal.ofReal ((lawQuantile ν ((1 - u) / 2) - lawQuantile ν' ((1 - u) / 2)) ^ 2) := by
    intro u
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      lawHalfWidth, lawHalfWidth]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((lawQuantile ν ((1 + u) / 2) - lawQuantile ν' ((1 + u) / 2)) +
      (lawQuantile ν ((1 - u) / 2) - lawQuantile ν' ((1 - u) / 2)))]
  have h2 : (2 : ℝ≥0∞) * ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) ≤
      2 * ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) := by
    rw [← lintegral_const_mul _ hm, ← lintegral_pairing hG]
    exact lintegral_mono hpt
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

theorem eLpNorm_lawHalfWidth_sub_le (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    eLpNorm (fun u => lawHalfWidth ν u - lawHalfWidth ν' u) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤ wassersteinTwo ν ν' := by
  have hm : Measurable fun u : ℝ => lawHalfWidth ν u - lawHalfWidth ν' u :=
    (measurable_lawHalfWidth_right ν).sub (measurable_lawHalfWidth_right ν')
  rw [wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile, eLpNorm_two_eq hm]
  exact ENNReal.rpow_le_rpow (lintegral_sq_lawHalfWidth_sub_le ν ν') (by norm_num)

theorem wassersteinTwo_comm (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] : wassersteinTwo ν ν' = wassersteinTwo ν' ν := by
  rw [wassersteinTwo_eq_eLpNorm, wassersteinTwo_eq_eLpNorm]
  exact eLpNorm_sub_comm (fun p => lawQuantile ν p) (fun p => lawQuantile ν' p) 2 _

theorem wassersteinTwo_triangle (ν₁ ν₂ ν₃ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    wassersteinTwo ν₁ ν₃ ≤ wassersteinTwo ν₁ ν₂ + wassersteinTwo ν₂ ν₃ := by
  rw [wassersteinTwo_eq_eLpNorm, wassersteinTwo_eq_eLpNorm, wassersteinTwo_eq_eLpNorm]
  have h := eLpNorm_add_le (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun p => lawQuantile ν₁ p - lawQuantile ν₂ p)
    (g := fun p => lawQuantile ν₂ p - lawQuantile ν₃ p) (by norm_num)
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext p
  simp

 
theorem halfWidthSq_rpow_le (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    halfWidthSq ν ^ (1 / 2 : ℝ) ≤ halfWidthSq ν' ^ (1 / 2 : ℝ) + wassersteinTwo ν ν' := by
  rw [halfWidthSq_rpow, halfWidthSq_rpow]
  have h := eLpNorm_add_le (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun u => lawHalfWidth ν' u) (g := fun u => lawHalfWidth ν u - lawHalfWidth ν' u)
    (by norm_num)
  refine (le_of_eq ?_).trans (h.trans (add_le_add le_rfl (eLpNorm_lawHalfWidth_sub_le ν ν')))
  congr 1
  funext p
  simp

section Ball

variable {K : ℝ≥0}

theorem lintegral_pow_four_lawQuantile_le (ν : fourthMomentBall K) :
    ∫⁻ p in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4) ≤ K := by
  rw [lintegral_comp_lawQuantile (F := fun x => ENNReal.ofReal (x ^ 4)) _ (by fun_prop)]
  exact ν.2

theorem tendsto_wassersteinTwo {νs : ℕ → fourthMomentBall K} {ν : fourthMomentBall K}
    (h : Tendsto νs atTop (𝓝 ν)) :
    Tendsto (fun n => wassersteinTwo ((νs n : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (νs n : ProbabilityMeasure ℝ)) atTop
      (𝓝 (ν : ProbabilityMeasure ℝ)) := (continuous_subtypeVal.tendsto ν).comp h
  have hd : ∀ n, Measurable fun p : ℝ =>
      lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p -
        lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p := fun n =>
    (measurable_lawQuantile_right _).sub (measurable_lawQuantile_right _)
  have h0 : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), Tendsto (fun n =>
      lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p -
        lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_lawQuantile hw] with p hp
    simpa using hp.sub_const (lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p)
  have h4 : ∀ n, ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal
      ((lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p -
        lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p) ^ 4) ≤ ((8 * K + 8 * K : ℝ≥0)) := by
    intro n
    have hm : ∀ ν' : fourthMomentBall K, Measurable fun p : ℝ => (8 : ℝ≥0∞) *
        ENNReal.ofReal (lawQuantile ((ν' : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4) := fun ν' =>
      ((measurable_lawQuantile_right _).pow_const 4).ennreal_ofReal.const_mul _
    have hm' : ∀ ν' : fourthMomentBall K, Measurable fun p : ℝ =>
        ENNReal.ofReal (lawQuantile ((ν' : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4) := fun ν' =>
      ((measurable_lawQuantile_right _).pow_const 4).ennreal_ofReal
    calc ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal
          ((lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p -
            lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p) ^ 4)
        ≤ ∫⁻ p in Ioo (0 : ℝ) 1,
            (8 * ENNReal.ofReal (lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4) +
              8 * ENNReal.ofReal (lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4)) := by
          refine lintegral_mono fun p => ?_
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set a := lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p
          set b := lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p
          nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b),
            sq_nonneg ((a + b) ^ 2), sq_nonneg (a * (a + b)), sq_nonneg (b * (a + b)),
            mul_nonneg (sq_nonneg (a + b)) (sq_nonneg (a - b))]
      _ = 8 * (∫⁻ p in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (lawQuantile ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4)) +
          8 * ∫⁻ p in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (lawQuantile ((ν : ProbabilityMeasure ℝ) : Measure ℝ) p ^ 4) := by
          rw [lintegral_add_left (hm (νs n)), lintegral_const_mul _ (hm' (νs n)),
            lintegral_const_mul _ (hm' ν)]
      _ ≤ 8 * K + 8 * K := by
          gcongr
          · exact lintegral_pow_four_lawQuantile_le (νs n)
          · exact lintegral_pow_four_lawQuantile_le ν
      _ = ((8 * K + 8 * K : ℝ≥0)) := by push_cast; rfl
  have hsq := tendsto_lintegral_sq_of_fourth_moment hd h0 h4
  have hr := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  refine hr.congr fun n => ?_
  rw [Function.comp_apply, wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile]

 
theorem continuous_halfWidthSq :
    Continuous fun ν : fourthMomentBall K =>
      halfWidthSq ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  refine continuous_iff_seqContinuous.mpr fun νs ν h => ?_
  have hW := tendsto_wassersteinTwo h
  have hroot : Tendsto (fun n =>
      halfWidthSq ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) ^ (1 / 2 : ℝ)) atTop
      (𝓝 (halfWidthSq ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ^ (1 / 2 : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => halfWidthSq ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ^ (1 / 2 : ℝ) -
        wassersteinTwo ((νs n : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ))
      (h := fun n => halfWidthSq ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ^ (1 / 2 : ℝ) +
        wassersteinTwo ((νs n : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) ?_ ?_ (fun n => ?_)
      fun n => halfWidthSq_rpow_le _ _
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hW (Or.inr (by simp))
    · simpa using tendsto_const_nhds.add hW
    · rw [tsub_le_iff_right, wassersteinTwo_comm]
      exact halfWidthSq_rpow_le _ _
  have h2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto
    (halfWidthSq ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ^ (1 / 2 : ℝ)) |>.comp hroot
  have hid : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hid] at h2
  exact h2.congr fun n => hid _

end Ball

end CovarianceLoss.GaussianInterval
