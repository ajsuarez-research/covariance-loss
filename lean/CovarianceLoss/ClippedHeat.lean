import CovarianceLoss.GaussianInterval.TerminalCall

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

noncomputable def clip (c x : ℝ) : ℝ := max (-c) (min x c)

noncomputable def heat (c w x : ℝ) : ℝ := callHeat w (x + c) - callHeat w (x - c) - c

noncomputable def slope (c w x : ℝ) : ℝ := stdCDF ((x + c) / √w) - stdCDF ((x - c) / √w)

noncomputable def curvature (c w x : ℝ) : ℝ :=
  heatDensity w (x + c) - heatDensity w (x - c)

variable {c w : ℝ}

theorem clip_eq_calls (hc : 0 ≤ c) (x : ℝ) :
    clip c x = max (x + c) 0 - max (x - c) 0 - c := by
  unfold clip
  rcases le_total x (-c) with h | h
  · rw [min_eq_left (by linarith : x ≤ c), max_eq_left h, max_eq_right (by linarith : x + c ≤ 0),
      max_eq_right (by linarith : x - c ≤ 0)]
    ring
  rw [max_eq_left (by linarith : 0 ≤ x + c)]
  rcases le_total x c with hx | hx
  · rw [min_eq_left hx, max_eq_right h, max_eq_right (sub_nonpos.mpr hx)]
    ring
  rw [min_eq_right hx, max_eq_right (by linarith : -c ≤ c), max_eq_left (sub_nonneg.mpr hx)]
  ring

theorem lipschitz_clip (c : ℝ) : LipschitzWith 1 (clip c) :=
  (LipschitzWith.id.min_const c).const_max (-c)

theorem clip_mem (hc : 0 ≤ c) (x : ℝ) : clip c x ∈ Icc (-c) c :=
  ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_right _ _)⟩

theorem heat_zero (c w : ℝ) : heat c w 0 = 0 := by
  simp only [heat, zero_add, zero_sub, ← callHeat_sub_eq_neg w c]
  ring

theorem slope_mem (hc : 0 ≤ c) (w x : ℝ) : slope c w x ∈ Icc 0 1 := by
  constructor
  · exact sub_nonneg.mpr (strictMono_stdCDF.monotone
      (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
  exact (sub_le_self _ (stdCDF_pos _).le).trans (stdCDF_lt_one _).le

theorem continuous_slope (c : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => slope c p.1 p.2) {p | 0 < p.1} := by
  have h : Continuous stdCDF := continuous_iff_continuousAt.mpr fun y => (hasDerivAt_stdCDF y).continuousAt
  unfold slope
  refine (h.comp_continuousOn ((continuous_snd.add continuous_const).continuousOn.div
    continuous_fst.sqrt.continuousOn ?_)).sub
    (h.comp_continuousOn ((continuous_snd.sub continuous_const).continuousOn.div
      continuous_fst.sqrt.continuousOn ?_))
  all_goals exact fun p hp => (Real.sqrt_pos.mpr hp).ne'

theorem hasDerivAt_heat (c : ℝ) (hw : 0 < w) (x : ℝ) :
    HasDerivAt (heat c w) (slope c w x) x := by
  have h := ((hasDerivAt_callHeat hw (x + c)).comp x ((hasDerivAt_id x).add_const c)).sub
    ((hasDerivAt_callHeat hw (x - c)).comp x ((hasDerivAt_id x).sub_const c))
  simp only [mul_one] at h
  exact h.sub_const c

theorem hasDerivAt_slope (c w x : ℝ) :
    HasDerivAt (slope c w) (curvature c w x) x := by
  have h := ((hasDerivAt_stdCDF_div w (x + c)).comp x ((hasDerivAt_id x).add_const c)).sub
    ((hasDerivAt_stdCDF_div w (x - c)).comp x ((hasDerivAt_id x).sub_const c))
  simp only [mul_one] at h
  exact h

theorem heat_equation (c : ℝ) (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => heat c v x) (curvature c w x / 2) w := by
  have h := ((hasDerivAt_callHeat_left hw (x + c)).sub
    (hasDerivAt_callHeat_left hw (x - c))).sub_const c
  rwa [curvature, sub_div]

theorem abs_curvature_le (c : ℝ) (hw : 0 < w) (x : ℝ) :
    |curvature c w x| ≤ 1 / √w := by
  unfold curvature
  exact abs_le.mpr ⟨by linarith [heatDensity_pos hw (x + c), heatDensity_le w (x - c)],
    by linarith [heatDensity_le w (x + c), heatDensity_pos hw (x - c)]⟩

theorem integrable_call (w y : ℝ) :
    Integrable (fun z : ℝ => max (y + √w * z) 0) (gaussianReal 0 1) :=
  ((integrable_const y).add (IsGaussian.integrable_id.const_mul √w)).pos_part

theorem integral_call (hw : 0 < w) (y : ℝ) :
    ∫ z, max (y + √w * z) 0 ∂gaussianReal 0 1 = callHeat w y := by
  have hs := Real.sqrt_pos.mpr hw
  have he (z : ℝ) : ENNReal.ofReal (max (y + √w * z) 0) =
      ENNReal.ofReal √w * ENNReal.ofReal (z - -(y / √w)) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (y + √w * z) from bot_le), ← ENNReal.ofReal_mul hs.le]
    congr 1
    field_simp
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => max (y + √w * z) 0)
    (ae_of_all _ fun z => le_max_right _ _)
    (integrable_call w y).aestronglyMeasurable]
  simp_rw [he]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_call_gaussianReal, neg_neg,
    ← ENNReal.ofReal_mul hs.le, ← callHeat_scale hs, Real.sq_sqrt hw.le, mul_one,
    mul_div_cancel₀ _ hs.ne', ENNReal.toReal_ofReal (callHeat_nonneg hw y)]

theorem heat_eq_integral (hc : 0 ≤ c) (hw : 0 < w) (x : ℝ) :
    heat c w x = ∫ z, clip c (x + √w * z) ∂gaussianReal 0 1 := by
  have h (z : ℝ) : clip c (x + √w * z) =
      max (x + c + √w * z) 0 - max (x - c + √w * z) 0 - c := by
    rw [clip_eq_calls hc, add_right_comm x _ c, show x + √w * z - c = x - c + √w * z by ring]
  simp_rw [h]
  rw [integral_sub (f := fun z => max (x + c + √w * z) 0 - max (x - c + √w * z) 0)
    ((integrable_call w (x + c)).sub (integrable_call w (x - c))) (integrable_const c),
    integral_sub (integrable_call w _) (integrable_call w _), integral_call hw,
    integral_call hw, integral_const, probReal_univ, one_smul]
  rfl

theorem callHeat_le_max_add (hw : 0 < w) (x : ℝ) : callHeat w x ≤ max x 0 + √w := by
  have h : stdPDF (x / √w) ≤ 1 := (div_le_div_iff_of_pos_right
    (Real.sqrt_pos.mpr hw)).mp (heatDensity_le w x)
  refine add_le_add ?_ (mul_le_of_le_one_right (Real.sqrt_nonneg _) h)
  rcases le_total x 0 with hx | hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (stdCDF_pos _).le).trans (le_max_right _ _)
  exact (mul_le_of_le_one_right hx (stdCDF_lt_one _).le).trans (le_max_left _ _)

theorem abs_heat_sub_clip (hc : 0 ≤ c) (hw : 0 < w) (x : ℝ) :
    |heat c w x - clip c x| ≤ √w := by
  rw [heat, clip_eq_calls hc]
  exact abs_le.mpr ⟨by linarith [max_le_callHeat hw (x + c), callHeat_le_max_add hw (x - c)],
    by linarith [callHeat_le_max_add hw (x + c), max_le_callHeat hw (x - c)]⟩

theorem slope_eq_probability (hc : 0 ≤ c) (hw : 0 < w) (x : ℝ) :
    slope c w x = (gaussianReal 0 1).real {z | |x + √w * z| < c} := by
  have hn : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hs := Real.sqrt_pos.mpr hw
  have he : {z | |x + √w * z| < c} = Ioo (-((x + c) / √w)) (-((x - c) / √w)) := by
    ext z
    simp only [mem_ofPred_eq, abs_lt, mem_Ioo, ← neg_div, div_lt_iff₀ hs, lt_div_iff₀ hs]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hle : -((x + c) / √w) ≤ -((x - c) / √w) :=
    neg_le_neg (div_le_div_of_nonneg_right (by linarith) hs.le)
  rw [he, measureReal_congr Ioo_ae_eq_Ioc, ← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]
  change slope c w x = stdCDF (-((x - c) / √w)) - stdCDF (-((x + c) / √w))
  rw [stdCDF_neg, stdCDF_neg, slope]
  ring

end CovarianceLoss.GaussianInterval.Clipped
