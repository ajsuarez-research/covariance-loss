import CovarianceLoss.GaussianInterval.LossEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic














namespace CovarianceLoss.GaussianInterval

open Set Filter Finset MeasureTheory
open scoped Topology

theorem refreshGain_mono {u v : ℝ} (h : u ≤ v) : refreshGain u ≤ refreshGain v := by
  have h1 : max (1 - 2 * v) 0 ≤ max (1 - 2 * u) 0 := max_le_max_right _ (by linarith)
  have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [refreshGain, refreshGain]
  linarith

theorem continuous_refreshGain : Continuous refreshGain := by
  unfold refreshGain
  fun_prop

section Profile

variable {b t x y : ℝ}

 
noncomputable def extremalProfile (b t x : ℝ) : ℝ := (1 - b * min (x ^ 2 / t ^ 2) 1) / 2

theorem continuous_extremalProfile : Continuous (extremalProfile b t) := by
  unfold extremalProfile
  fun_prop

theorem extremalProfile_mem (hb : 0 ≤ b) (hb1 : b ≤ 1) (x : ℝ) :
    extremalProfile b t x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h1 : 0 ≤ min (x ^ 2 / t ^ 2) 1 := le_min (by positivity) zero_le_one
  have h3 := mul_nonneg hb h1
  have h4 : b * min (x ^ 2 / t ^ 2) 1 ≤ 1 :=
    (mul_le_of_le_one_left h1 hb1).trans (min_le_right _ _)
  rw [extremalProfile]
  constructor <;> linarith

 
theorem extremalProfile_anti (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    extremalProfile b t y ≤ extremalProfile b t x := by
  have h1 : min (x ^ 2 / t ^ 2) 1 ≤ min (y ^ 2 / t ^ 2) 1 := min_le_min_right _ (by gcongr)
  have h2 := mul_le_mul_of_nonneg_left h1 hb
  rw [extremalProfile, extremalProfile]
  linarith

theorem extremalProfile_of_le (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t) :
    extremalProfile b t x = (1 - b * (x ^ 2 / t ^ 2)) / 2 := by
  rw [extremalProfile, min_eq_left]
  exact (div_le_one (by positivity)).2 (pow_le_pow_left₀ hx hxt 2)

theorem extremalProfile_of_ge (ht : 0 < t) (hxt : t ≤ x) :
    extremalProfile b t x = (1 - b) / 2 := by
  rw [extremalProfile, min_eq_right, mul_one]
  exact (one_le_div (by positivity)).2 (pow_le_pow_left₀ ht.le hxt 2)

theorem refreshGain_extremalProfile (hb : 0 ≤ b) (x : ℝ) :
    refreshGain (extremalProfile b t x) = 1 - (b * min (x ^ 2 / t ^ 2) 1) ^ 2 := by
  have h1 : 0 ≤ b * min (x ^ 2 / t ^ 2) 1 := mul_nonneg hb (le_min (by positivity) zero_le_one)
  rw [refreshGain, extremalProfile, max_eq_left (by linarith)]
  ring

 
theorem integral_extremalProfile_le (hb : 0 ≤ b) (ht : 1 ≤ t) (h : b * (2 * t + (t ^ 2)⁻¹) ≤ 3)
    (hx : 1 ≤ x) : ∫ z in (1 : ℝ)..x, extremalProfile b t z ≤ (1 - b) / 2 * x := by
  have hc := continuous_extremalProfile (b := b) (t := t)
  have ht0 : 0 < t := by linarith
  have h8 : b * (2 * t ^ 3 + 1) ≤ 3 * t ^ 2 := by
    have h9 := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    have h10 : b * (2 * t + (t ^ 2)⁻¹) * t ^ 2 = b * (2 * t ^ 3 + 1) := by field_simp
    linarith
  have h1 {x : ℝ} (hx : 1 ≤ x) (hxt : x ≤ t) :
      ∫ z in (1 : ℝ)..x, extremalProfile b t z ≤ (1 - b) / 2 * x := by
    have h2 : ∀ z ∈ Set.uIcc 1 x, HasDerivAt (fun z : ℝ => z / 2 - b * z ^ 3 / (6 * t ^ 2))
        (extremalProfile b t z) z := by
      intro z hz
      rw [Set.uIcc_of_le hx] at hz
      have h4 := ((hasDerivAt_id z).div_const 2).sub
        (((hasDerivAt_pow 3 z).const_mul b).div_const (6 * t ^ 2))
      refine HasDerivAt.congr_deriv (f := fun z : ℝ => z / 2 - b * z ^ 3 / (6 * t ^ 2)) h4 ?_
      rw [extremalProfile_of_le ht0 (by linarith [hz.1]) (hz.2.trans hxt)]
      push_cast
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (hc.intervalIntegrable _ _)]
    have h7 : 0 ≤ (x - t) ^ 2 * (x + 2 * t) := by positivity
    have h6 : b * (3 * x * t ^ 2 - x ^ 3 + 1) - 3 * t ^ 2 ≤ 0 := by nlinarith [mul_nonneg hb h7]
    have h5 : x / 2 - b * x ^ 3 / (6 * t ^ 2) - (1 / 2 - b * 1 ^ 3 / (6 * t ^ 2)) -
        (1 - b) / 2 * x = (b * (3 * x * t ^ 2 - x ^ 3 + 1) - 3 * t ^ 2) / (6 * t ^ 2) := by
      field_simp
      ring
    have h9 := div_nonpos_of_nonpos_of_nonneg h6 (by positivity : (0 : ℝ) ≤ 6 * t ^ 2)
    linarith
  rcases le_total x t with hxt | hxt
  · exact h1 hx hxt
  · have h2 : ∫ z in t..x, extremalProfile b t z = (x - t) * ((1 - b) / 2) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 - b) / 2) fun z hz => ?_,
        intervalIntegral.integral_const, smul_eq_mul]
      rw [Set.uIcc_of_le hxt] at hz
      exact extremalProfile_of_ge ht0 hz.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h2]
    linarith [h1 ht le_rfl]

theorem intervalIntegrable_gain (hx : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun z => refreshGain (extremalProfile b t z) / z ^ 2) volume x y := by
  refine ContinuousOn.intervalIntegrable ((continuous_refreshGain.comp
    continuous_extremalProfile).continuousOn.div (continuous_pow 2).continuousOn fun z hz => ?_)
  rw [Set.uIcc_of_le hxy] at hz
  have h1 : 0 < z := by linarith [hz.1]
  positivity

theorem intervalIntegrable_inv_sq (hx : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun z : ℝ => (z ^ 2)⁻¹) volume x y := by
  refine ContinuousOn.intervalIntegrable ((continuous_pow 2).continuousOn.inv₀ fun z hz => ?_)
  rw [Set.uIcc_of_le hxy] at hz
  have h1 : 0 < z := by linarith [hz.1]
  positivity

theorem integral_inv_sq (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∫ z in x..y, (z ^ 2)⁻¹ = 1 / x - 1 / y := by
  have h1 : ∀ z ∈ Set.uIcc x y, HasDerivAt (fun z : ℝ => -z⁻¹) (z ^ 2)⁻¹ z := by
    intro z hz
    rw [Set.uIcc_of_le hxy] at hz
    have h2 := (hasDerivAt_inv (by linarith [hz.1] : z ≠ 0)).neg
    rwa [neg_neg] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (intervalIntegrable_inv_sq hx hxy)]
  ring



theorem integral_gain_extremalProfile (hb : 0 ≤ b) (ht : 1 ≤ t) {T : ℝ} (hT : t ≤ T) :
    ∫ z in (1 : ℝ)..T, refreshGain (extremalProfile b t z) / z ^ 2 =
      1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) - (1 - b ^ 2) / T := by
  have ht0 : 0 < t := by linarith
  have hT0 : 0 < T := by linarith
  have h1 : ∫ z in (1 : ℝ)..t, refreshGain (extremalProfile b t z) / z ^ 2 =
      1 - 1 / t - b ^ 2 * (t ^ 3 - 1) / (3 * t ^ 4) := by
    have h2 : ∀ z ∈ Set.uIcc 1 t, HasDerivAt (fun z : ℝ => -z⁻¹ - b ^ 2 * z ^ 3 / (3 * t ^ 4))
        (refreshGain (extremalProfile b t z) / z ^ 2) z := by
      intro z hz
      rw [Set.uIcc_of_le ht] at hz
      have hz0 : z ≠ 0 := by linarith [hz.1]
      have h4 := (hasDerivAt_inv hz0).neg.sub
        (((hasDerivAt_pow 3 z).const_mul (b ^ 2)).div_const (3 * t ^ 4))
      refine HasDerivAt.congr_deriv (f := fun z : ℝ => -z⁻¹ - b ^ 2 * z ^ 3 / (3 * t ^ 4)) h4 ?_
      rw [refreshGain_extremalProfile hb, min_eq_left
        ((div_le_one (by positivity)).2 (pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2))]
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (intervalIntegrable_gain le_rfl ht)]
    field_simp
    ring
  have h3 : ∫ z in t..T, refreshGain (extremalProfile b t z) / z ^ 2 =
      (1 - b ^ 2) * (1 / t - 1 / T) := by
    rw [← integral_inv_sq ht hT, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hT] at hz
    rw [refreshGain_extremalProfile hb, min_eq_right
      ((one_le_div (by positivity)).2 (pow_le_pow_left₀ ht0.le hz.1 2)), mul_one, div_eq_mul_inv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_gain le_rfl ht)
    (intervalIntegrable_gain ht hT), h1, h3]
  field_simp
  ring

 
theorem integral_gain_cell_le (hb : 0 ≤ b) (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∫ z in x..y, refreshGain (extremalProfile b t z) / z ^ 2 ≤
      refreshGain (extremalProfile b t x) * (1 / x - 1 / y) := by
  rw [← integral_inv_sq hx hxy, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hxy (intervalIntegrable_gain hx hxy)
    ((intervalIntegrable_inv_sq hx hxy).const_mul _) fun z hz => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (refreshGain_mono (extremalProfile_anti hb (by linarith) hz.1)) (by positivity)

 
theorem exists_extremalProfile {ε : ℝ} (hε : 0 ≤ ε) : ∃ b t : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ 1 ≤ t ∧
    b * (2 * t + (t ^ 2)⁻¹) ≤ 3 ∧ (1 - b) / 2 ≤ ε ∧
      lossEnvelope ε = 1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) := by
  rcases hε.eq_or_lt with rfl | hε0
  · refine ⟨1, 1, zero_le_one, le_rfl, le_rfl, by norm_num, by norm_num, ?_⟩
    rw [lossEnvelope_of_nonpos le_rfl]
    norm_num
  · rcases lt_or_ge ε (1 / 2) with hε1 | hε1
    · obtain ⟨t, ⟨ht, h⟩, -⟩ := existsUnique_root (b := 1 - 2 * ε) (by linarith) (by linarith)
      exact ⟨1 - 2 * ε, t, by linarith, by linarith, ht.le, h.le, by linarith,
        lossEnvelope_eq hε0 hε1 ht h⟩
    · refine ⟨0, 1, le_rfl, zero_le_one, le_rfl, by norm_num, by linarith, ?_⟩
      rw [lossEnvelope_of_half_le hε1]
      norm_num

 
theorem tendsto_integral_gain (hb : 0 ≤ b) (ht : 1 ≤ t) :
    Tendsto (fun T => ∫ z in (1 : ℝ)..T, refreshGain (extremalProfile b t z) / z ^ 2) atTop
      (𝓝 (1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4))) := by
  have h1 : Tendsto (fun T : ℝ => 1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) - (1 - b ^ 2) / T) atTop
      (𝓝 (1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact (integral_gain_extremalProfile hb ht hT).symm

end Profile

section Schedule

variable {b t σ : ℝ}

 
noncomputable def extremalStep (b t σ : ℝ) (k : ℕ) : ℝ :=
  σ * ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ), extremalProfile b t z

theorem cell_le (hσ : 0 < σ) (k : ℕ) :
    (1 : ℝ) ≤ 1 + (k : ℝ) / σ ∧ 1 + (k : ℝ) / σ ≤ 1 + ((k + 1 : ℕ) : ℝ) / σ ∧
      1 + ((k + 1 : ℕ) : ℝ) / σ - (1 + (k : ℝ) / σ) = 1 / σ := by
  have h1 : 1 + ((k + 1 : ℕ) : ℝ) / σ - (1 + (k : ℝ) / σ) = 1 / σ := by
    push_cast
    ring
  have h2 : 0 < 1 / σ := by positivity
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith, h1⟩

theorem extremalStep_mem (hb : 0 ≤ b) (hb1 : b ≤ 1) (hσ : 0 < σ) (k : ℕ) :
    extremalStep b t σ k ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨-, h2, h3⟩ := cell_le hσ k
  have hc := continuous_extremalProfile (b := b) (t := t)
  have h4 := intervalIntegral.integral_mono_on (μ := volume) h2 (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun z _ => (extremalProfile_mem (t := t) hb hb1 z).2
  rw [intervalIntegral.integral_const, h3, smul_eq_mul] at h4
  refine ⟨mul_nonneg hσ.le (intervalIntegral.integral_nonneg h2 fun z _ =>
    (extremalProfile_mem hb hb1 z).1), ?_⟩
  have h5 := mul_le_mul_of_nonneg_left h4 hσ.le
  rwa [← mul_assoc, mul_one_div_cancel hσ.ne', one_mul] at h5

 
theorem extremalProfile_le_extremalStep (hb : 0 ≤ b) (hσ : 0 < σ) (k : ℕ) :
    extremalProfile b t (1 + ((k + 1 : ℕ) : ℝ) / σ) ≤ extremalStep b t σ k := by
  obtain ⟨h1, h2, h3⟩ := cell_le hσ k
  have hc := continuous_extremalProfile (b := b) (t := t)
  have h4 := intervalIntegral.integral_mono_on (μ := volume) h2
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun z hz =>
      extremalProfile_anti (t := t) hb (by linarith [hz.1]) hz.2
  rw [intervalIntegral.integral_const, h3, smul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hσ.le
  rwa [← mul_assoc, mul_one_div_cancel hσ.ne', one_mul] at h5

 
theorem sum_extremalStep_le (hb : 0 ≤ b) (ht : 1 ≤ t) (h : b * (2 * t + (t ^ 2)⁻¹) ≤ 3)
    (hσ : 0 < σ) (r : ℕ) : ∑ k ∈ range r, extremalStep b t σ k ≤ (1 - b) / 2 * (σ + r) := by
  have hc := continuous_extremalProfile (b := b) (t := t)
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := r)
    (a := fun k : ℕ => 1 + (k : ℝ) / σ) (f := extremalProfile b t) (μ := volume)
    fun k _ => hc.intervalIntegrable _ _
  beta_reduce at h1
  simp only [extremalStep]
  rw [← mul_sum, h1, Nat.cast_zero, zero_div, add_zero]
  have h2 := mul_le_mul_of_nonneg_left (integral_extremalProfile_le (x := 1 + (r : ℝ) / σ) hb ht h
    (le_add_of_nonneg_right (by positivity))) hσ.le
  refine h2.trans_eq ?_
  field_simp




theorem le_sum_extremalStep (hb : 0 ≤ b) (hb1 : b ≤ 1) (ht : 1 ≤ t) (hσ : 0 < σ) {N : ℕ}
    (hN : t ≤ 1 + ((N + 1 : ℕ) : ℝ) / σ) :
    1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) - σ / (σ + N + 1) - 1 / (σ + 1) ≤
      ∑ k ∈ range N, (σ + 1) * refreshGain (extremalStep b t σ k) /
        ((σ + k + 1) * (σ + k + 2)) := by
  have h1 (k : ℕ) : ∫ z in (1 + ((k + 1 : ℕ) : ℝ) / σ)..(1 + ((k + 1 + 1 : ℕ) : ℝ) / σ),
      refreshGain (extremalProfile b t z) / z ^ 2 ≤
        (σ + 1) * refreshGain (extremalStep b t σ k) / ((σ + k + 1) * (σ + k + 2)) := by
    obtain ⟨h2, h3, -⟩ := cell_le hσ (k + 1)
    refine (integral_gain_cell_le hb h2 h3).trans ?_
    have h4 := refreshGain_mono (extremalProfile_le_extremalStep (t := t) hb hσ k)
    have h5 : 1 / (1 + ((k + 1 : ℕ) : ℝ) / σ) - 1 / (1 + ((k + 1 + 1 : ℕ) : ℝ) / σ) =
        σ / ((σ + k + 1) * (σ + k + 2)) := by
      push_cast
      field_simp
      ring
    have h6 : 0 ≤ refreshGain (extremalStep b t σ k) :=
      refreshGain_nonneg (extremalStep_mem hb hb1 hσ k).1
    rw [h5, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4 hσ.le]
  have h7 := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k : ℕ => 1 + ((k + 1 : ℕ) : ℝ) / σ) (μ := volume)
    (f := fun z => refreshGain (extremalProfile b t z) / z ^ 2)
    fun k _ => intervalIntegrable_gain (cell_le hσ (k + 1)).1 (cell_le hσ (k + 1)).2.1
  beta_reduce at h7
  have h8 : (1 : ℝ) ≤ 1 + ((0 + 1 : ℕ) : ℝ) / σ := (cell_le hσ (0 + 1)).1
  have h9 : 1 + ((0 + 1 : ℕ) : ℝ) / σ ≤ 1 + ((N + 1 : ℕ) : ℝ) / σ := by
    gcongr
    exact Nat.zero_le N
  have h10 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_gain (b := b) (t := t) le_rfl h8) (intervalIntegrable_gain h8 h9)
  rw [integral_gain_extremalProfile hb ht hN] at h10
  have h11 := integral_gain_cell_le (t := t) hb le_rfl h8
  have h12 : (1 : ℝ) / 1 - 1 / (1 + ((0 + 1 : ℕ) : ℝ) / σ) = 1 / (σ + 1) := by
    push_cast
    field_simp
    ring
  have h13 : (1 - b ^ 2) / (1 + ((N + 1 : ℕ) : ℝ) / σ) ≤ σ / (σ + N + 1) := by
    have h14 : (1 - b ^ 2) / (1 + ((N + 1 : ℕ) : ℝ) / σ) = (1 - b ^ 2) * (σ / (σ + N + 1)) := by
      push_cast
      field_simp
      ring
    rw [h14]
    exact mul_le_of_le_one_left (by positivity) (by linarith [sq_nonneg b])
  have h15 : refreshGain (extremalProfile b t 1) * (1 / (σ + 1)) ≤ 1 / (σ + 1) :=
    mul_le_of_le_one_left (by positivity) (refreshGain_le_one _)
  rw [h12] at h11
  have h16 := sum_le_sum fun k (_ : k ∈ range N) => h1 k
  rw [h7] at h16
  linarith

end Schedule

end CovarianceLoss.GaussianInterval
