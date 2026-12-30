import CovarianceLoss.SpectralCollapse.MaximalNorm











namespace CovarianceLoss.GaussianInterval

open MeasureTheory Finset
open scoped InnerProductSpace

 
theorem four_mul_pow_three_mul_le (m t : ℝ) : 4 * (m ^ 3 * t) ≤ 3 * m ^ 4 + t ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (t - m)) (add_nonneg (sq_nonneg (t + m))
    (mul_nonneg zero_le_two (sq_nonneg m)))]

 
theorem pow_four_partialSups_add_sum_le (s : ℕ → ℝ) (n : ℕ) :
    partialSups s n ^ 4 + 16 / 3 * ∑ i ∈ range n, partialSups s i ^ 3 * (s (i + 1) - s i) ≤
      256 / 81 * s n ^ 4 := by
  have h : 3 / 4 * partialSups s n ^ 4 +
      ∑ i ∈ range n, partialSups s i ^ 3 * (s (i + 1) - s i) ≤ partialSups s n ^ 3 * s n := by
    induction n with
    | zero =>
      rw [partialSups_zero, sum_range_zero]
      nlinarith [sq_nonneg (s 0 ^ 2)]
    | succ n ih =>
      rw [sum_range_succ, partialSups_add_one]
      rcases le_total (s (n + 1)) (partialSups s n) with hcase | hcase
      · rw [sup_eq_left.2 hcase]
        linarith
      · rw [sup_eq_right.2 hcase]
        linarith [four_mul_pow_three_mul_le (partialSups s n) (s (n + 1)),
          show s (n + 1) ^ 3 * s (n + 1) = s (n + 1) ^ 4 by ring]
  have h1 := four_mul_pow_three_mul_le (partialSups s n) (4 / 3 * s n)
  have h2 : (4 / 3 * s n) ^ 4 = 256 / 81 * s n ^ 4 := by ring
  rw [h2] at h1
  linarith

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℕ m₀}
  {S : ℕ → Ω → H} {b : ℕ → ℝ}

namespace BoundedMartingale



theorem integral_weight_mul_nonneg (h : BoundedMartingale μ ℱ S b) (k : ℕ) {w : Ω → ℝ}
    (hw : StronglyMeasurable[ℱ k] w) (h0 : ∀ ω, 0 ≤ w ω) {C : ℝ} (hC : ∀ᵐ ω ∂μ, w ω ≤ C) :
    0 ≤ ∫ ω, w ω * (‖S (k + 1) ω‖ - ‖S k ω‖) ∂μ := by
  have hGm : StronglyMeasurable[ℱ k] fun ω => (w ω * ‖S k ω‖⁻¹) • S k ω :=
    (hw.mul ((h.adapted k).norm.measurable.inv).stronglyMeasurable).smul (h.adapted k)
  have hGb : ∀ᵐ ω ∂μ, ‖(w ω * ‖S k ω‖⁻¹) • S k ω‖ ≤ C := by
    filter_upwards [hC] with ω hω
    refine le_trans ?_ hω
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (h0 ω) (inv_nonneg.2 (norm_nonneg _))),
      mul_assoc]
    refine mul_le_of_le_one_right (h0 ω) ?_
    rcases eq_or_ne ‖S k ω‖ 0 with h1 | h1
    · rw [h1]
      simp
    · rw [inv_mul_cancel₀ h1]
  have hwp : MemLp w 2 μ := MemLp.of_bound (hw.mono (ℱ.le k)).aestronglyMeasurable C (by
    filter_upwards [hC] with ω hω
    rwa [Real.norm_of_nonneg (h0 ω)])
  rw [← h.integral_inner_increment k hGm hGb]
  refine integral_mono (integrable_inner_of_memLp (MemLp.of_bound
    (hGm.mono (ℱ.le k)).aestronglyMeasurable _ hGb) (h.memLp_increment k 2))
    (hwp.integrable_mul ((h.memLp (k + 1) 2).norm.sub (h.memLp k 2).norm)) fun ω => ?_
  beta_reduce
  rw [real_inner_smul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h0 ω)
  rcases eq_or_ne ‖S k ω‖ 0 with h2 | h2
  · rw [h2, inv_zero, zero_mul, sub_zero]
    exact norm_nonneg _
  · have h3 : 0 < ‖S k ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h2)
    have h4 : ‖S k ω‖⁻¹ * ⟪S k ω, S (k + 1) ω⟫_ℝ ≤ ‖S (k + 1) ω‖ :=
      (inv_mul_le_iff₀ h3).2 (real_inner_le_norm _ _)
    have h5 : ‖S k ω‖⁻¹ * ‖S k ω‖ ^ 2 = ‖S k ω‖ := by field_simp
    rw [inner_sub_right, real_inner_self_eq_norm_sq, mul_sub]
    linarith

 
theorem integral_pow_four_partialSups_le (h : BoundedMartingale μ ℱ S b) (n : ℕ) :
    ∫ ω, partialSups (fun k => ‖S k ω‖) n ^ 4 ∂μ ≤ 256 / 81 * ∫ ω, ‖S n ω‖ ^ 4 ∂μ := by
  have hm (i : ℕ) : AEStronglyMeasurable (fun ω => partialSups (fun k => ‖S k ω‖) i) μ :=
    ((h.stronglyMeasurable_partialSups i).mono (ℱ.le i)).aestronglyMeasurable
  have hp (i p : ℕ) : Integrable (fun ω => partialSups (fun k => ‖S k ω‖) i ^ p) μ := by
    refine Integrable.of_bound ((hm i).pow p) ((∑ j ∈ range i, |b j|) ^ p) ?_
    filter_upwards [h.partialSups_le i] with ω hω
    rw [norm_pow, Real.norm_of_nonneg (partialSups_nonneg i ω)]
    exact pow_le_pow_left₀ (partialSups_nonneg i ω) hω p
  have hi (i : ℕ) : Integrable
      (fun ω => partialSups (fun k => ‖S k ω‖) i ^ 3 * (‖S (i + 1) ω‖ - ‖S i ω‖)) μ := by
    refine ((h.memLp (i + 1) 1).norm.sub (h.memLp i 1).norm).integrable le_rfl |>.bdd_mul
      ((hm i).pow 3) (c := (∑ j ∈ range i, |b j|) ^ 3) ?_
    filter_upwards [h.partialSups_le i] with ω hω
    rw [norm_pow, Real.norm_of_nonneg (partialSups_nonneg i ω)]
    exact pow_le_pow_left₀ (partialSups_nonneg i ω) hω 3
  have h4 : Integrable (fun ω => ‖S n ω‖ ^ 4) μ := by
    have := (h.memLp n 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa using this
  have h1 := integral_mono ((hp n 4).add ((integrable_finsetSum _ fun i _ => hi i).const_mul
    (16 / 3))) (h4.const_mul (256 / 81))
    fun ω => pow_four_partialSups_add_sum_le (fun k => ‖S k ω‖) n
  simp only [Pi.add_apply] at h1
  rw [integral_add (hp n 4) ((integrable_finsetSum _ fun i _ => hi i).const_mul (16 / 3)),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hi i] at h1
  have h2 : 0 ≤ ∑ i ∈ range n,
      ∫ ω, partialSups (fun k => ‖S k ω‖) i ^ 3 * (‖S (i + 1) ω‖ - ‖S i ω‖) ∂μ := by
    refine sum_nonneg fun i _ => h.integral_weight_mul_nonneg i
      ((h.stronglyMeasurable_partialSups i).pow 3) (fun ω => pow_nonneg (partialSups_nonneg i ω) 3)
      (C := (∑ j ∈ range i, |b j|) ^ 3) ?_
    filter_upwards [h.partialSups_le i] with ω hω
    exact pow_le_pow_left₀ (partialSups_nonneg i ω) hω 3
  linarith



theorem integral_sq_partialSups_const_le {β : ℝ} (h : BoundedMartingale μ ℱ S fun _ => β)
    (n : ℕ) : ∫ ω, partialSups (fun k => ‖S k ω‖) n ^ 2 ∂μ ≤ (2 * β) ^ 2 * n := by
  have h1 := h.second_moment_le n
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  linarith [h.integral_sq_partialSups_le n]



theorem integral_pow_four_partialSups_const_le {β : ℝ} (h : BoundedMartingale μ ℱ S fun _ => β)
    (n : ℕ) : ∫ ω, partialSups (fun k => ‖S k ω‖) n ^ 4 ∂μ ≤ (2 * β) ^ 4 * n ^ 2 := by
  have h1 := h.fourth_moment_le n
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  have h2 := h.integral_pow_four_partialSups_le n
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (β ^ 2))]

end BoundedMartingale

end CovarianceLoss.GaussianInterval
