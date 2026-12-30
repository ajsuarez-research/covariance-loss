import CovarianceLoss.FiniteGain

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicPath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}

theorem finite_step_error (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (n j : ℕ) :
    let g := (n : ℝ) * ((s + j + 1) ^ 2)⁻¹
    (∫ ω, |stepVariance μ ℱ X c n j ω - g * (w - c ^ 2)| ∂μ) ≤
      g * (5 * B ^ 2 / √s) + g * ∫ ω, D j ω ∂μ := by
  intro g
  have hg : 0 ≤ g := by unfold g; positivity
  have hB := h.bound_nonneg
  have hY : Integrable (fun ω ↦ |Y j ω - w|) μ :=
    ((h.integrable_square j).sub (integrable_const w)).abs
  have hX : Integrable (fun ω ↦ 2 * B * |X j ω - c|) μ :=
    (((h.memLp_mean j 1).integrable le_rfl).sub (integrable_const c)).abs.const_mul _
  have hD := h.integrable_loss hs j
  have he : ∀ᵐ ω ∂μ, |stepVariance μ ℱ X c n j ω - g * (w - c ^ 2)| ≤
      g * ((|Y j ω - w| + 2 * B * |X j ω - c|) + D j ω) := by
    filter_upwards [h.stepVariance_ae_eq n j, h.mean_bound j, h.loss_nonneg j]
      with ω hω hm hd
    rw [hω]
    change |g * _ - g * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    refine mul_le_mul_of_nonneg_left ?_ hg
    rw [show Y j ω - X j ω ^ 2 - D j ω - (w - c ^ 2) =
      (Y j ω - w) - (X j ω + c) * (X j ω - c) - D j ω by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_))
      (abs_of_nonneg hd).le)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (by linarith [h.abs_center_le])) (abs_nonneg _)
  have hI : Integrable (fun ω ↦ |stepVariance μ ℱ X c n j ω - g * (w - c ^ 2)|) μ :=
    (integrable_condExp.sub (integrable_const _)).abs
  refine (integral_mono_ae hI (((hY.add hX).add hD).const_mul g) he).trans ?_
  have hA : Integrable (fun ω ↦ |Y j ω - w| + 2 * B * |X j ω - c|) μ := hY.add hX
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hA hD, integral_add hY hX, integral_const_mul, mul_add g]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hg) le_rfl
  refine (add_le_add (h.integral_abs_square_sub_le hs j)
    (mul_le_mul_of_nonneg_left (h.integral_abs_mean_sub_le hs j) (by positivity))).trans_eq ?_
  ring

theorem finite_variation_error (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) :
    let G := ∑ j ∈ range K, (n : ℝ) * ((s + j + 1) ^ 2)⁻¹
    let L := n * ∑ j ∈ range K, (∫ ω, D j ω ∂μ) / ((s + j + 1) * (s + j + 2))
    (∫ ω, |∑ j ∈ range K, stepVariance μ ℱ X c n j ω - G * (w - c ^ 2)| ∂μ) ≤
      5 * B ^ 2 / √s + 2 * L := by
  intro G L
  let g (j : ℕ) := (n : ℝ) * ((s + j + 1) ^ 2)⁻¹
  let Z (j : ℕ) := fun ω ↦ stepVariance μ ℱ X c n j ω - g j * (w - c ^ 2)
  have hZ (j) : Integrable (Z j) μ := integrable_condExp.sub (integrable_const _)
  have hi : Integrable (fun ω ↦ |∑ j ∈ range K, Z j ω|) μ :=
    (integrable_finsetSum _ fun j _ ↦ hZ j).abs
  have he (ω) : ∑ j ∈ range K, stepVariance μ ℱ X c n j ω - G * (w - c ^ 2) =
      ∑ j ∈ range K, Z j ω := by
    simp only [G, Z, g, sum_mul, sum_sub_distrib]
  simp_rw [he]
  refine (integral_mono hi (integrable_finsetSum (range K) fun j _ ↦ (hZ j).abs)
    (fun ω ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [integral_finsetSum _ fun j _ ↦ (hZ j).abs]
  refine (sum_le_sum fun j _ ↦ h.finite_step_error hs n j).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right (sum_scaled_gain_le hs hn K)
    (by positivity)).trans_eq (one_mul _)) (h.finite_gain_loss_le hs n K)

end CovarianceLoss.GaussianInterval.HarmonicPath
