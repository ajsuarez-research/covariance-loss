import CovarianceLoss.GaussianInterval.EnvelopeSchedule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun












namespace CovarianceLoss.GaussianInterval

open Set Filter Finset MeasureTheory
open scoped Topology

section Concave

 
theorem refreshGain_le_tangent (u v : ℝ) :
    refreshGain v ≤ refreshGain u + 4 * max (1 - 2 * u) 0 * (v - u) := by
  have h1 : 1 - 2 * v ≤ max (1 - 2 * v) 0 := le_max_left _ _
  have h2 : 0 ≤ max (1 - 2 * u) 0 := le_max_right _ _
  have h3 : max (1 - 2 * u) 0 * (max (1 - 2 * u) 0 - (1 - 2 * u)) = 0 := by
    rcases le_total (1 - 2 * u) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_left h, sub_self, mul_zero]
  rw [refreshGain, refreshGain]
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h1), sq_nonneg (max (1 - 2 * u) 0 - max (1 - 2 * v) 0)]

 
theorem concaveOn_refreshGain : ConcaveOn ℝ Set.univ refreshGain := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ h => ?_⟩
  simp only [smul_eq_mul]
  set z := α * x + β * y with hz
  have h1 := mul_le_mul_of_nonneg_left (refreshGain_le_tangent z x) hα
  have h2 := mul_le_mul_of_nonneg_left (refreshGain_le_tangent z y) hβ
  have h3 : α * (x - z) + β * (y - z) = 0 := by linear_combination (-z) * h - hz
  have h4 : 4 * max (1 - 2 * z) 0 * (α * (x - z) + β * (y - z)) = 0 := by rw [h3, mul_zero]
  have h5 : (α + β) * refreshGain z = refreshGain z := by rw [h, one_mul]
  linarith

end Concave

section Expansion

 
theorem root_expansion {δ : ℝ} (h : 1 + δ ≠ 0) : 2 * (1 + δ) + ((1 + δ) ^ 2)⁻¹ =
    3 + 3 * δ ^ 2 - δ ^ 3 * (4 + 3 * δ) / (1 + δ) ^ 2 := by
  field_simp
  ring

 
theorem budget_expansion {ε : ℝ} (h : 1 - 2 * ε ≠ 0) :
    3 / (1 - 2 * ε) = 3 + 6 * ε + 12 * ε ^ 2 / (1 - 2 * ε) := by
  field_simp
  ring

 
theorem value_expansion {t : ℝ} (h : t ≠ 0) : (4 / t - 1 / t ^ 4) / 3 =
    1 - 2 * (t - 1) ^ 2 +
      (t - 1) ^ 3 * (6 * t ^ 3 + 6 * t ^ 2 + 3 * t + 1) / (3 * t ^ 4) := by
  field_simp
  ring

 
theorem tendsto_root_sub_one_sq_div {t : ℝ → ℝ} (ht : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
    1 < t ε ∧ (1 - 2 * ε) * (2 * t ε + (t ε ^ 2)⁻¹) = 3) :
    Tendsto (fun ε => (t ε - 1) ^ 2 / ε) (𝓝[>] 0) (𝓝 2) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
      (t ε - 1) ^ 2 / ε = 2 * (2 * t ε ^ 3 + 1) / (2 * t ε + 1) ∧ (t ε - 1) ^ 2 ≤ 38 * ε := by
    obtain ⟨h1, h2⟩ := ht ε ⟨hε.1, by linarith [hε.2]⟩
    have h0 : 0 < t ε := by linarith
    have h3 : (t ε - 1) ^ 2 * (2 * t ε + 1) = 2 * ε * (2 * t ε ^ 3 + 1) := by
      have h4 : (1 - 2 * ε) * (2 * t ε + (t ε ^ 2)⁻¹) * t ε ^ 2 =
          (1 - 2 * ε) * (2 * t ε ^ 3 + 1) := by field_simp
      rw [h2] at h4
      linarith
    have h5 : t ε ≤ 3 := by
      have h6 : 0 < (t ε ^ 2)⁻¹ := by positivity
      have h7 := mul_le_mul_of_nonneg_right (by linarith [hε.2] : 1 / 2 ≤ 1 - 2 * ε)
        (by positivity : 0 ≤ 2 * t ε + (t ε ^ 2)⁻¹)
      linarith
    refine ⟨?_, ?_⟩
    · rw [div_eq_div_iff hε.1.ne' (by positivity)]
      linarith
    · have h6 : 2 * t ε ^ 3 + 1 ≤ 19 * (2 * t ε + 1) := by nlinarith [mul_pos h0 h0]
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith [hε.1] : 0 ≤ 2 * ε)
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * t ε + 1)
      linarith
  have h1 : Tendsto (fun ε => (t ε - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => 38 * ε) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun ε : ℝ => 38 * ε) (𝓝 0) (𝓝 (38 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun ε => sq_nonneg _) ?_ h2
    filter_upwards [hev] with ε hε
    exact (hq hε).2
  have h3 : Tendsto t (𝓝[>] 0) (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h4 : Tendsto (fun ε => t ε - 1) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero_norm (fun ε => (Real.sqrt_sq_eq_abs _).ge) h2
    simpa using h4.add_const 1
  have hn : ContinuousAt (fun t : ℝ => 2 * (2 * t ^ 3 + 1)) 1 := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => 2 * t + 1) 1 := by fun_prop
  have h5 := (hn.div hd (by norm_num)).tendsto.comp h3
  norm_num at h5
  refine h5.congr' ?_
  filter_upwards [hev] with ε hε
  exact (hq hε).1.symm

end Expansion

section Comparison

variable {b t : ℝ} {v : ℝ → ℝ}

 
theorem integral_extremalProfile_eq (ht : 1 ≤ t) (h : b * (2 * t + (t ^ 2)⁻¹) = 3) {x : ℝ}
    (hx : t ≤ x) : ∫ z in (1 : ℝ)..x, extremalProfile b t z = (1 - b) / 2 * x := by
  have hc := continuous_extremalProfile (b := b) (t := t)
  have ht0 : 0 < t := by linarith
  have h2 : ∀ z ∈ Set.uIcc 1 t, HasDerivAt (fun z : ℝ => z / 2 - b * z ^ 3 / (6 * t ^ 2))
      (extremalProfile b t z) z := by
    intro z hz
    rw [Set.uIcc_of_le ht] at hz
    have h4 := ((hasDerivAt_id z).div_const 2).sub
      (((hasDerivAt_pow 3 z).const_mul b).div_const (6 * t ^ 2))
    refine HasDerivAt.congr_deriv (f := fun z : ℝ => z / 2 - b * z ^ 3 / (6 * t ^ 2)) h4 ?_
    rw [extremalProfile_of_le ht0 (by linarith [hz.1]) hz.2]
    push_cast
    field_simp
    ring
  have h3 : ∫ z in t..x, extremalProfile b t z = (x - t) * ((1 - b) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 - b) / 2) fun z hz => ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [Set.uIcc_of_le hx] at hz
    exact extremalProfile_of_ge ht0 hz.1
  have h5 : t / 2 - b * t ^ 3 / (6 * t ^ 2) - (1 / 2 - b * 1 ^ 3 / (6 * t ^ 2)) =
      (b * (2 * t + (t ^ 2)⁻¹) - 3) / 6 + (1 - b) / 2 * t := by
    field_simp
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h3,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (hc.intervalIntegrable _ _), h5, h]
  ring



theorem integral_div_sq_eq {f : ℝ → ℝ} (ht : 1 ≤ t) {R : ℝ} (hR : t ≤ R)
    (hf : IntervalIntegrable f volume 1 R) : ∫ x in t..R, f x / x ^ 2 =
      (∫ z in (1 : ℝ)..R, f z) / R ^ 2 - (∫ z in (1 : ℝ)..t, f z) / t ^ 2 +
        2 * ∫ x in t..R, (∫ z in (1 : ℝ)..x, f z) / x ^ 3 := by
  have h1R : 1 ≤ R := ht.trans hR
  have hsub : Set.uIcc t R ⊆ Set.uIcc 1 R := by
    rw [Set.uIcc_of_le hR, Set.uIcc_of_le h1R]
    exact Set.Icc_subset_Icc_left ht
  have hA := (hf.absolutelyContinuousOnInterval_intervalIntegral
    (c := 1) Set.left_mem_uIcc).mono hsub
  have hu : AbsolutelyContinuousOnInterval (fun x : ℝ => (x ^ 2)⁻¹) t R := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    refine (contDiffOn_id.pow 2).inv fun x hx => ?_
    rw [Set.uIcc_of_le hR] at hx
    have h0 : 0 < x := by linarith [hx.1]
    exact pow_ne_zero 2 h0.ne'
  have h2 := hu.integral_mul_deriv_eq_deriv_mul hA
  have h3 : ∫ x in t..R, f x / x ^ 2 =
      ∫ x in t..R, (x ^ 2)⁻¹ * deriv (fun x => ∫ z in (1 : ℝ)..x, f z) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxt
    have h4 := (hx (hsub (Set.uIoc_subset_uIcc hxt)) 1 Set.left_mem_uIcc).deriv
    rw [h4, div_eq_inv_mul]
  have h5 : ∫ x in t..R, deriv (fun x : ℝ => (x ^ 2)⁻¹) x * ∫ z in (1 : ℝ)..x, f z =
      -(2 * ∫ x in t..R, (∫ z in (1 : ℝ)..x, f z) / x ^ 3) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hR] at hx
    have h0 : x ≠ 0 := by linarith [hx.1]
    have h6 := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 h0)).deriv
    have h7 : deriv (fun x : ℝ => (x ^ 2)⁻¹) x = -(2 * x) / (x ^ 2) ^ 2 := by
      refine Eq.trans ?_ (h6.trans ?_)
      · rfl
      · norm_num
    simp only [h7]
    field_simp
  rw [h3, h2, h5]
  ring



theorem integral_gain_le_extremal (hb : 0 ≤ b) (ht : 1 ≤ t) (h : b * (2 * t + (t ^ 2)⁻¹) = 3)
    (hv0 : ∀ x, 0 ≤ v x) (hv : ∀ x, 1 ≤ x → IntervalIntegrable v volume 1 x)
    (hvb : ∀ x, 1 ≤ x → ∫ z in (1 : ℝ)..x, v z ≤ (1 - b) / 2 * x) {R : ℝ} (hR : t ≤ R) :
    ∫ x in (1 : ℝ)..R, refreshGain (v x) / x ^ 2 ≤
      ∫ x in (1 : ℝ)..R, refreshGain (extremalProfile b t x) / x ^ 2 := by
  have ht0 : 0 < t := by linarith
  have h1R : 1 ≤ R := ht.trans hR
  have hR0 : 0 < R := by linarith
  have hc := continuous_extremalProfile (b := b) (t := t)
  set f : ℝ → ℝ := fun x => v x - extremalProfile b t x with hf
  have hfi (x : ℝ) (hx : 1 ≤ x) : IntervalIntegrable f volume 1 x :=
    (hv x hx).sub (hc.intervalIntegrable _ _)
  have hA (x : ℝ) (hx : t ≤ x) : ∫ z in (1 : ℝ)..x, f z ≤ 0 := by
    rw [hf, intervalIntegral.integral_sub (hv x (ht.trans hx)) (hc.intervalIntegrable _ _),
      integral_extremalProfile_eq ht h hx]
    linarith [hvb x (ht.trans hx)]
  have hpos {x : ℝ} (hx : 1 ≤ x) : 0 < x ^ 2 := by positivity
  have hgi {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable (fun z => refreshGain (v z) / z ^ 2) volume x y := by
    have h2 : IntervalIntegrable v volume x y := (hv y (hx.trans hxy)).mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hx.trans hxy)]
      exact Set.Icc_subset_Icc_left hx)
    refine (intervalIntegrable_inv_sq hx hxy).mono_fun
      ((continuous_refreshGain.comp_aestronglyMeasurable h2.aestronglyMeasurable_restrict_uIoc).mul
        ((continuous_pow 2).measurable.inv.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
    change ‖refreshGain (v z) * (z ^ 2)⁻¹‖ ≤ ‖(z ^ 2)⁻¹‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (refreshGain_nonneg (hv0 z))]
    exact refreshGain_le_one _
  have hfs {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable (fun z => f z / z ^ 2) volume x y := by
    have h2 : IntervalIntegrable f volume x y := (hfi y (hx.trans hxy)).mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hx.trans hxy)]
      exact Set.Icc_subset_Icc_left hx)
    refine h2.mul_continuousOn ((continuous_pow 2).continuousOn.inv₀ fun z hz => ?_)
    rw [Set.uIcc_of_le hxy] at hz
    exact (hpos (hx.trans hz.1)).ne'
  have hlow : ∫ x in (1 : ℝ)..t, refreshGain (v x) / x ^ 2 ≤
      (∫ x in (1 : ℝ)..t, refreshGain (extremalProfile b t x) / x ^ 2) +
        4 * b / t ^ 2 * ∫ z in (1 : ℝ)..t, f z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (intervalIntegrable_gain le_rfl ht) ((hfi t ht).const_mul _)]
    refine intervalIntegral.integral_mono_on ht (hgi le_rfl ht)
      ((intervalIntegrable_gain le_rfl ht).add ((hfi t ht).const_mul _)) fun z hz => ?_
    have h3 := refreshGain_le_tangent (extremalProfile b t z) (v z)
    have h4 : max (1 - 2 * extremalProfile b t z) 0 = b * (z ^ 2 / t ^ 2) := by
      rw [extremalProfile_of_le ht0 (by linarith [hz.1]) hz.2, max_eq_left]
      · ring
      · have h5 : 0 ≤ b * (z ^ 2 / t ^ 2) := by positivity
        linarith
    rw [h4] at h3
    have h5 := div_le_div_of_nonneg_right h3 (hpos hz.1).le
    refine h5.trans_eq ?_
    have h6 : z ≠ 0 := by linarith [hz.1]
    simp only [hf]
    field_simp
  have hhigh : ∫ x in t..R, refreshGain (v x) / x ^ 2 ≤
      (∫ x in t..R, refreshGain (extremalProfile b t x) / x ^ 2) +
        4 * b * ∫ x in t..R, f x / x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (intervalIntegrable_gain ht hR) ((hfs ht hR).const_mul _)]
    refine intervalIntegral.integral_mono_on hR (hgi ht hR)
      ((intervalIntegrable_gain ht hR).add ((hfs ht hR).const_mul _)) fun z hz => ?_
    have h3 := refreshGain_le_tangent (extremalProfile b t z) (v z)
    have h4 : max (1 - 2 * extremalProfile b t z) 0 = b := by
      rw [extremalProfile_of_ge ht0 hz.1, max_eq_left] <;> linarith
    rw [h4] at h3
    have h5 := div_le_div_of_nonneg_right h3 (hpos (ht.trans hz.1)).le
    refine h5.trans_eq ?_
    simp only [hf]
    ring
  have hrest : ∫ x in t..R, (∫ z in (1 : ℝ)..x, f z) / x ^ 3 ≤ 0 := by
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hR
      (f := fun x => -((∫ z in (1 : ℝ)..x, f z) / x ^ 3)) fun x hx => by
        have h0 : 0 < x := by linarith [hx.1]
        exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (hA x hx.1) (by positivity))
    rw [intervalIntegral.integral_neg] at h2
    linarith
  have hend := div_nonpos_of_nonpos_of_nonneg (hA R hR) (sq_nonneg R)
  rw [integral_div_sq_eq ht hR (hfi R h1R)] at hhigh
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi le_rfl ht) (hgi ht hR),
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_gain le_rfl ht)
      (intervalIntegrable_gain ht hR)]
  have h7 := mul_nonpos_of_nonneg_of_nonpos hb hrest
  have h8 := mul_nonpos_of_nonneg_of_nonpos hb hend
  have h9 : 4 * b / t ^ 2 * ∫ z in (1 : ℝ)..t, f z =
      4 * b * ((∫ z in (1 : ℝ)..t, f z) / t ^ 2) := by ring
  rw [h9] at hlow
  linarith



theorem integral_gain_le_lossEnvelope {ε : ℝ} (hε : 0 ≤ ε) (hv0 : ∀ x, 0 ≤ v x)
    (hv : ∀ x, 1 ≤ x → IntervalIntegrable v volume 1 x)
    (hvb : ∀ x, 1 ≤ x → ∫ z in (1 : ℝ)..x, v z ≤ ε * x) {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in (1 : ℝ)..R, refreshGain (v x) / x ^ 2 ≤ lossEnvelope ε := by
  have hgi {x : ℝ} (hx : 1 ≤ x) :
      IntervalIntegrable (fun z => refreshGain (v z) / z ^ 2) volume 1 x := by
    refine (intervalIntegrable_inv_sq le_rfl hx).mono_fun
      ((continuous_refreshGain.comp_aestronglyMeasurable
        (hv x hx).aestronglyMeasurable_restrict_uIoc).mul
          ((continuous_pow 2).measurable.inv.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
    change ‖refreshGain (v z) * (z ^ 2)⁻¹‖ ≤ ‖(z ^ 2)⁻¹‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (refreshGain_nonneg (hv0 z))]
    exact refreshGain_le_one _
  rcases hε.eq_or_lt with rfl | hε0
  · rw [lossEnvelope_of_nonpos le_rfl]
    have h1 := intervalIntegral.integral_mono_on hR (hgi hR) ((hv R hR).const_mul 4) fun z hz => by
      have h2 := refreshGain_le_tangent 0 (v z)
      rw [refreshGain_zero] at h2
      norm_num at h2
      have h3 : 1 ≤ z ^ 2 := one_le_pow₀ hz.1
      exact (div_le_self (refreshGain_nonneg (hv0 z)) h3).trans h2
    rw [intervalIntegral.integral_const_mul] at h1
    linarith [hvb R hR]
  rcases le_or_gt (1 / 2) ε with hε1 | hε1
  · rw [lossEnvelope_of_half_le hε1]
    have h1 := intervalIntegral.integral_mono_on hR (hgi hR) (intervalIntegrable_inv_sq le_rfl hR)
      fun z hz => by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (refreshGain_le_one _)
    rw [integral_inv_sq le_rfl hR] at h1
    have h2 : 0 ≤ 1 / R := by positivity
    linarith
  · obtain ⟨t, ⟨ht, h⟩, -⟩ := existsUnique_root (b := 1 - 2 * ε) (by linarith) (by linarith)
    have hRt : t ≤ max R t := le_max_right _ _
    have h1 := integral_gain_le_extremal (b := 1 - 2 * ε) (by linarith) ht.le h hv0 hv
      (fun x hx => (hvb x hx).trans_eq (by ring)) hRt
    rw [integral_gain_extremalProfile (by linarith) ht.le hRt] at h1
    rw [lossEnvelope_eq hε0 hε1 ht h]
    have h2 : 0 ≤ (1 - (1 - 2 * ε) ^ 2) / max R t :=
      div_nonneg (by nlinarith) (by linarith [le_max_left R t])
    have h3 : ∫ x in (1 : ℝ)..R, refreshGain (v x) / x ^ 2 ≤
        ∫ x in (1 : ℝ)..(max R t), refreshGain (v x) / x ^ 2 := by
      refine intervalIntegral.integral_mono_interval le_rfl hR (le_max_left _ _)
        (ae_of_all _ fun z => div_nonneg (refreshGain_nonneg (hv0 z)) (sq_nonneg z))
        (hgi (hR.trans (le_max_left _ _)))
    linarith

end Comparison

section Step

variable {s : ℝ} {u : ℕ → ℝ}

 
noncomputable def stepProfile (u : ℕ → ℝ) (s x : ℝ) : ℝ := u ⌊s * (x - 1)⌋₊

theorem stepProfile_of_mem (hs : 0 < s) {k : ℕ} {x : ℝ} (h0 : 1 + (k : ℝ) / s ≤ x)
    (h1 : x < 1 + ((k + 1 : ℕ) : ℝ) / s) : stepProfile u s x = u k := by
  have h2 : (k : ℝ) ≤ s * (x - 1) := (div_le_iff₀' hs).1 (by linarith)
  have h3 : s * (x - 1) < ((k + 1 : ℕ) : ℝ) := (lt_div_iff₀' hs).1 (by linarith)
  have h4 : ⌊s * (x - 1)⌋₊ = k := by
    rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h2)]
    exact ⟨h2, by rwa [Nat.cast_add, Nat.cast_one] at h3⟩
  rw [stepProfile, h4]

theorem stepProfile_mem (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    stepProfile u s x ∈ Set.Icc (0 : ℝ) 1 := hu _

theorem measurable_stepProfile : Measurable (stepProfile u s) :=
  (measurable_from_nat (f := u)).comp (Nat.measurable_floor.comp (by fun_prop))

theorem intervalIntegrable_stepProfile (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    IntervalIntegrable (stepProfile u s) volume x y := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    measurable_stepProfile.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [Real.norm_of_nonneg (stepProfile_mem hu z).1, norm_one]
  exact (stepProfile_mem hu z).2



theorem sum_refreshGain_eq_integral (hs : 0 < s) (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∑ k ∈ range N, s * refreshGain (u k) / ((s + k) * (s + k + 1)) =
      ∫ x in (1 : ℝ)..(1 + (N : ℝ) / s), refreshGain (stepProfile u s x) / x ^ 2 := by
  have hi (k : ℕ) : IntervalIntegrable (fun x => refreshGain (stepProfile u s x) / x ^ 2) volume
      (1 + (k : ℝ) / s) (1 + ((k + 1 : ℕ) : ℝ) / s) := by
    obtain ⟨h1, h2, -⟩ := cell_le hs k
    refine (intervalIntegrable_inv_sq h1 h2).mono_fun
      ((continuous_refreshGain.measurable.comp measurable_stepProfile).div
        (continuous_pow 2).measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖refreshGain (stepProfile u s z) * (z ^ 2)⁻¹‖ ≤ ‖(z ^ 2)⁻¹‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (refreshGain_nonneg (stepProfile_mem hu z).1)]
    exact refreshGain_le_one _
  have h3 := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k : ℕ => 1 + (k : ℝ) / s) (μ := volume)
    (f := fun x => refreshGain (stepProfile u s x) / x ^ 2) fun k _ => hi k
  beta_reduce at h3
  rw [Nat.cast_zero, zero_div, add_zero] at h3
  rw [← h3]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨h1, h2, -⟩ := cell_le hs k
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun x => refreshGain (u k) * (x ^ 2)⁻¹) h2
    fun x hx => ?_, intervalIntegral.integral_const_mul, integral_inv_sq h1 h2]
  · push_cast
    field_simp
    ring
  · beta_reduce
    rw [stepProfile_of_mem hs hx.1.le hx.2, div_eq_mul_inv]

 
theorem integral_stepProfile_grid (hs : 0 < s) (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    ∫ x in (1 : ℝ)..(1 + (K : ℝ) / s), stepProfile u s x = (∑ k ∈ range K, u k) / s := by
  have h3 := intervalIntegral.sum_integral_adjacent_intervals (n := K)
    (a := fun k : ℕ => 1 + (k : ℝ) / s) (μ := volume) (f := stepProfile u s)
    fun k _ => intervalIntegrable_stepProfile hu _ _
  beta_reduce at h3
  rw [Nat.cast_zero, zero_div, add_zero] at h3
  rw [← h3, sum_div]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨-, h2, h4⟩ := cell_le hs k
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => u k) h2
    fun x hx => stepProfile_of_mem hs hx.1.le hx.2, intervalIntegral.integral_const, h4,
    smul_eq_mul]
  ring



theorem integral_stepProfile_le (hs : 0 < s) (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : ∀ K : ℕ, ∑ k ∈ range K, u k ≤ ε * (s + K)) {x : ℝ} (hx : 1 ≤ x) :
    ∫ z in (1 : ℝ)..x, stepProfile u s z ≤ ε * x := by
  have h0 : 0 ≤ s * (x - 1) := mul_nonneg hs.le (by linarith)
  set k := ⌊s * (x - 1)⌋₊ with hk
  have h1 : (k : ℝ) ≤ s * (x - 1) := Nat.floor_le h0
  have h2 : s * (x - 1) < k + 1 := Nat.lt_floor_add_one _
  have h3 : 1 + (k : ℝ) / s ≤ x := by linarith [(div_le_iff₀' hs).2 h1]
  have h4 : x ≤ 1 + ((k + 1 : ℕ) : ℝ) / s := by
    push_cast
    linarith [(le_div_iff₀' hs).2 h2.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 + (k : ℝ) / s)
    (intervalIntegrable_stepProfile hu _ _) (intervalIntegrable_stepProfile hu _ _),
    integral_stepProfile_grid hs hu,
    intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => u k) h3
      fun z hz => stepProfile_of_mem hs hz.1.le (hz.2.trans_le h4), intervalIntegral.integral_const,
    smul_eq_mul]
  have h5 := hε k
  have h6 := hε (k + 1)
  rw [sum_range_succ] at h6
  push_cast at h6
  have h7 : (∑ i ∈ range k, u i) / s + (x - (1 + (k : ℝ) / s)) * u k =
      (∑ i ∈ range k, u i + (s * (x - 1) - k) * u k) / s := by
    field_simp
    ring
  rw [h7, div_le_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - (s * (x - 1) - k)),
    mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ s * (x - 1) - k)]

 
theorem sum_refreshGain_le_of_integral (hs : 0 < s) (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ K : ℕ, ∑ k ∈ range K, u k ≤ ε * (s + K)) (N : ℕ) :
    ∑ k ∈ range N, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤ lossEnvelope ε := by
  rw [sum_refreshGain_eq_integral hs hu]
  exact integral_gain_le_lossEnvelope hε0 (fun x => (stepProfile_mem hu x).1)
    (fun x _ => intervalIntegrable_stepProfile hu _ _)
    (fun x hx => integral_stepProfile_le hs hu hε hx) (le_add_of_nonneg_right (by positivity))

theorem integrableOn_inv_sq : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  have h0 : (0 : ℝ) ≤ x := by linarith [Set.mem_Ioi.1 hx]
  beta_reduce
  rw [Real.rpow_neg h0, Real.rpow_two]

theorem integrableOn_gain {v : ℝ → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) :
    IntegrableOn (fun x => refreshGain (v x) / x ^ 2) (Set.Ioi 1) := by
  refine integrableOn_inv_sq.mono' ((continuous_refreshGain.measurable.comp hv).div
    (continuous_pow 2).measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (refreshGain_nonneg (hv0 z)) (sq_nonneg z)), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (refreshGain_le_one _)

 
theorem hasSum_refreshGain (hs : 0 < s) (hu : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => s * refreshGain (u k) / ((s + k) * (s + k + 1)))
      (∫ x in Set.Ioi (1 : ℝ), refreshGain (stepProfile u s x) / x ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => div_nonneg
    (mul_nonneg hs.le (refreshGain_nonneg (hu k).1)) (by positivity)]
  simp only [sum_refreshGain_eq_integral hs hu]
  refine intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_gain measurable_stepProfile fun x => (stepProfile_mem hu x).1) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const hs)

 
theorem lossEnvelope_eq_integral {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) (ht : 1 < t)
    (h : (1 - 2 * ε) * (2 * t + (t ^ 2)⁻¹) = 3) : lossEnvelope ε =
      ∫ x in Set.Ioi (1 : ℝ), refreshGain (extremalProfile (1 - 2 * ε) t x) / x ^ 2 := by
  rw [lossEnvelope_eq hε hε1 ht h]
  exact tendsto_nhds_unique (tendsto_integral_gain (by linarith) ht.le)
    (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_gain
      continuous_extremalProfile.measurable fun x =>
        (extremalProfile_mem (by linarith) (by linarith) x).1) tendsto_id)

end Step

end CovarianceLoss.GaussianInterval
