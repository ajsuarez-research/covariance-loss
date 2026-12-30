import CovarianceLoss.GaussianInterval.MartingaleMoments

open MeasureTheory Filter Finset
open scoped Topology ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.BoundedMartingale

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ}

theorem increment_fourth_le (s x : H) {r : ℝ} (hx : ‖x‖ ≤ r) :
    ‖s + x‖ ^ 4 ≤ ‖s‖ ^ 4 + 4 * ⟪(‖s‖ ^ 2 + r ^ 2) • s, x⟫ +
      6 * r ^ 2 * ‖s‖ ^ 2 + r ^ 4 := by
  have h : ‖s + x‖ ^ 2 ≤ ‖s‖ ^ 2 + 2 * ⟪s, x⟫ + r ^ 2 := by
    rw [norm_add_sq_real]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) _
  have h' := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s x) 2
  rw [sq_abs, mul_pow] at h'
  rw [real_inner_smul_left]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, h',
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖s‖)]

variable [CompleteSpace H]

theorem fourth_step_le (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    (∫ ω, ‖S (k + 1) ω‖ ^ 4 ∂μ) ≤
      (∫ ω, ‖S k ω‖ ^ 4 ∂μ) + 6 * b k ^ 2 * (∫ ω, ‖S k ω‖ ^ 2 ∂μ) + b k ^ 4 := by
  let G := fun ω ↦ (‖S k ω‖ ^ 2 + b k ^ 2) • S k ω
  let A := ∑ j ∈ range k, b j
  have hG : StronglyMeasurable[ℱ k] G :=
    (((h.adapted k).norm.pow 2).add stronglyMeasurable_const).smul (h.adapted k)
  have hb : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ (A ^ 2 + b k ^ 2) * A := by
    filter_upwards [h.norm_le k] with ω hω
    unfold G
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) _)
      hω (norm_nonneg _) (by positivity)
  have hi : Integrable (fun ω ↦ 4 * ⟪G ω, S (k + 1) ω - S k ω⟫) μ :=
    (integrable_inner_of_memLp (MemLp.of_bound (hG.mono (ℱ.le k)).aestronglyMeasurable _ hb)
      (h.memLp_increment k 2)).const_mul 4
  have h₂ := (h.memLp k 2).norm.integrable_sq.const_mul (6 * b k ^ 2)
  have h₄ : Integrable (fun ω ↦ ‖S k ω‖ ^ 4) μ :=
    (h.memLp k 4).integrable_norm_pow (p := 4) (by decide)
  have hr := ((h₄.add hi).add h₂).add (integrable_const (b k ^ 4))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hr ?_).trans ?_
  · filter_upwards [h.bound k] with ω hω
    simpa only [Pi.add_apply, G, add_sub_cancel] using
      increment_fourth_le (S k ω) (S (k + 1) ω - S k ω) hω
  · simp only [Pi.add_apply]
    rw [integral_add _ (integrable_const _), integral_add _ h₂, integral_add h₄ hi,
      integral_const_mul, integral_const_mul, h.integral_inner_increment k hG hb]
    · simp
    · exact h₄.add hi
    · exact (h₄.add hi).add h₂

theorem sharp_fourth_le (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    (∫ ω, ‖S k ω‖ ^ 4 ∂μ) ≤
      3 * (∑ j ∈ range k, b j ^ 2) ^ 2 - 2 * ∑ j ∈ range k, b j ^ 4 := by
  induction k with
  | zero =>
    refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
    filter_upwards [h.start] with ω hω
    simp [hω]
  | succ k ih =>
    refine (h.fourth_step_le k).trans ?_
    rw [sum_range_succ, sum_range_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (h.second_moment_le k) (sq_nonneg (b k))]

theorem fourth_limit_of_eventual_bound (h : BoundedMartingale μ ℱ S b) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ S k ω) atTop (𝓝 (T ω))) {C : ℕ → ℝ} {L : ℝ}
    (hC : ∀ᶠ k in atTop,
      3 * (∑ j ∈ range k, b j ^ 2) ^ 2 - 2 * ∑ j ∈ range k, b j ^ 4 ≤ C k)
    (hL : Tendsto C atTop (𝓝 L)) :
    (∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 4) ∂μ) ≤ ENNReal.ofReal L := by
  have hi (k : ℕ) : Integrable (fun ω ↦ ‖S k ω‖ ^ 4) μ :=
    (h.memLp k 4).integrable_norm_pow (p := 4) (by decide)
  have ht : ∀ᵐ ω ∂μ, ENNReal.ofReal (‖T ω‖ ^ 4) =
      liminf (fun k ↦ ENNReal.ofReal (‖S k ω‖ ^ 4)) atTop := by
    filter_upwards [hT] with ω hω
    exact (ENNReal.tendsto_ofReal (hω.norm.pow 4)).liminf_eq.symm
  rw [lintegral_congr_ae ht]
  refine (lintegral_liminf_le' fun k ↦ (hi k).1.aemeasurable.ennreal_ofReal).trans ?_
  refine le_trans (liminf_le_liminf ?_) (ENNReal.tendsto_ofReal hL).liminf_eq.le
  filter_upwards [hC] with k hk
  rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal ((h.sharp_fourth_le k).trans hk)

theorem sharp_fourth_limit (h : BoundedMartingale μ ℱ S b) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ S k ω) atTop (𝓝 (T ω))) {A D : ℝ}
    (hA : HasSum (fun j ↦ b j ^ 2) A) (hD : HasSum (fun j ↦ b j ^ 4) D) :
    (∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 4) ∂μ) ≤ ENNReal.ofReal (3 * A ^ 2 - 2 * D) :=
  h.fourth_limit_of_eventual_bound hT (Eventually.of_forall fun _ ↦ le_rfl)
    (((hA.tendsto_sum_nat.pow 2).const_mul 3).sub (hD.tendsto_sum_nat.const_mul 2))

theorem fourth_limit_le (h : BoundedMartingale μ ℱ S b) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ S k ω) atTop (𝓝 (T ω))) {A : ℝ}
    (hA : ∀ k, ∑ j ∈ range k, b j ^ 2 ≤ A) :
    (∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 4) ∂μ) ≤ ENNReal.ofReal (3 * A ^ 2) := by
  refine h.fourth_limit_of_eventual_bound hT ?_ tendsto_const_nhds
  refine Eventually.of_forall fun k ↦ ?_
  have hp : 0 ≤ ∑ j ∈ range k, b j ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  exact le_trans (sub_le_self _ (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hA k) 2) (by norm_num))

end CovarianceLoss.GaussianInterval.BoundedMartingale
