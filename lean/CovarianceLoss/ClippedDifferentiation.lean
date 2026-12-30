import CovarianceLoss.ClippedHeat
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {c w : ℝ}

theorem clip_deriv (hc : 0 ≤ c) {x : ℝ} (hl : x ≠ -c) (hr : x ≠ c) :
    HasDerivAt (clip c) ((Ioo (-c) c).indicator (fun _ => (1:ℝ)) x) x := by
  rcases lt_or_gt_of_ne hl with h | h
  · rw [indicator_of_notMem (show x ∉ Ioo (-c) c from fun hx => h.not_ge hx.1.le)]
    refine (hasDerivAt_const x (-c)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    exact max_eq_left ((min_le_left y c).trans hy.le)
  rcases lt_or_gt_of_ne hr with h' | h'
  · rw [indicator_of_mem (show x ∈ Ioo (-c) c from ⟨h,h'⟩)]
    refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with y hy hy'
    exact (congrArg (max (-c)) (min_eq_left hy'.le)).trans (max_eq_right hy.le)
  · rw [indicator_of_notMem (show x ∉ Ioo (-c) c from fun hx => h'.not_ge hx.2.le)]
    refine (hasDerivAt_const x c).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h'] with y hy
    exact (congrArg (max (-c)) (min_eq_right hy.le)).trans (max_eq_right (neg_le_self hc))

theorem clip_deriv_ae (hc : 0 ≤ c) (hw : 0 < w) (x : ℝ) :
    ∀ᵐ z ∂gaussianReal 0 1, HasDerivAt (fun y => clip c (y + √w * z))
      ({z : ℝ | |x + √w * z| < c}.indicator (fun _ => (1:ℝ)) z) x := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h (r : ℝ) : ∀ᵐ z ∂gaussianReal 0 1, x + √w * z ≠ r := by
    have hne : ∀ᵐ z ∂gaussianReal 0 1, z ≠ (r-x)/√w := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with z hz
    intro he
    apply hz
    rw [eq_div_iff (Real.sqrt_pos.mpr hw).ne']
    linarith
  filter_upwards [h (-c), h c] with z h₁ h₂
  have hd := (clip_deriv hc h₁ h₂).comp x ((hasDerivAt_id' x).add_const (√w * z))
  rw [mul_one] at hd
  refine hd.congr_deriv ?_
  simp only [indicator, mem_ofPred_eq, mem_Ioo, abs_lt]

theorem heat_deriv_integral (hc : 0 ≤ c) (hw : 0 < w) (x : ℝ) :
    HasDerivAt (heat c w) ((gaussianReal 0 1).real {z | |x + √w * z| < c}) x := by
  let F : ℝ → ℝ → ℝ := fun y z => clip c (y + √w * z)
  let S := {z : ℝ | |x + √w * z| < c}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hm (y : ℝ) : AEStronglyMeasurable (F y) (gaussianReal 0 1) :=
    ((lipschitz_clip c).continuous.comp (show Continuous (fun z : ℝ => y + √w * z) by
      fun_prop)).aestronglyMeasurable
  have hi : Integrable (F x) (gaussianReal 0 1) := Integrable.of_bound (hm x) c
    (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (abs_le.mpr (clip_mem hc _)))
  have hl (z : ℝ) : LipschitzWith 1 (fun y => F y z) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa only [F, dist_add_right] using
      (lipschitz_clip c).dist_le_mul (u + √w * z) (v + √w * z)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := gaussianReal 0 1) (F := F) (F' := S.indicator fun _ => (1:ℝ)) (bound := fun _ => 1)
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall hm) hi
    (measurable_const.indicator hs).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using (hl z).lipschitzOnWith (s := univ))
    (integrable_const _) (clip_deriv_ae hc hw x)).2
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y => heat_eq_integral hc hw y)

end CovarianceLoss.GaussianInterval.Clipped
