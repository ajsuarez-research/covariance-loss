import Mathlib.Order.PartialSups
import CovarianceLoss.GaussianInterval.MartingaleMoments









namespace CovarianceLoss.GaussianInterval

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

 
theorem sq_partialSups_add_sum_le (s : ℕ → ℝ) (n : ℕ) :
    partialSups s n ^ 2 + 4 * ∑ i ∈ range n, partialSups s i * (s (i + 1) - s i) ≤ 4 * s n ^ 2 := by
  have h : partialSups s n ^ 2 / 2 + ∑ i ∈ range n, partialSups s i * (s (i + 1) - s i) ≤
      partialSups s n * s n - s 0 ^ 2 / 2 := by
    induction n with
    | zero =>
      rw [partialSups_zero, sum_range_zero]
      linarith [sq (s 0)]
    | succ n ih =>
      rw [sum_range_succ, partialSups_add_one]
      rcases le_total (s (n + 1)) (partialSups s n) with hcase | hcase
      · rw [sup_eq_left.2 hcase]
        linarith
      · rw [sup_eq_right.2 hcase]
        nlinarith [sq_nonneg (s (n + 1) - partialSups s n)]
  nlinarith [sq_nonneg (partialSups s n - 2 * s n), sq_nonneg (s 0)]

private theorem stronglyMeasurable_max {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable fun ω => f ω ⊔ g ω :=
  hf.sup hg

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ}

namespace BoundedMartingale

theorem stronglyMeasurable_partialSups (h : BoundedMartingale μ ℱ S b) (n : ℕ) :
    StronglyMeasurable[ℱ n] fun ω => partialSups (fun k => ‖S k ω‖) n := by
  induction n with
  | zero => simpa only [partialSups_zero] using (h.adapted 0).norm
  | succ n ih =>
    simp only [partialSups_add_one]
    exact stronglyMeasurable_max (ih.mono (ℱ.mono n.le_succ)) (h.adapted (n + 1)).norm

omit [InnerProductSpace ℝ H] in
theorem partialSups_nonneg (n : ℕ) (ω : Ω) : 0 ≤ partialSups (fun k => ‖S k ω‖) n :=
  (norm_nonneg _).trans (le_partialSups_of_le (fun k => ‖S k ω‖) le_rfl)

theorem partialSups_le (h : BoundedMartingale μ ℱ S b) (n : ℕ) :
    ∀ᵐ ω ∂μ, partialSups (fun k => ‖S k ω‖) n ≤ ∑ j ∈ range n, |b j| := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k ≤ n, ‖S k ω‖ ≤ ∑ j ∈ range k, b j := by
    rw [ae_all_iff]
    intro k
    filter_upwards [h.norm_le k] with ω hω _
    exact hω
  filter_upwards [h1] with ω hω
  rw [partialSups_le_iff]
  intro k hk
  refine (hω k hk).trans ((sum_le_sum fun j _ => le_abs_self _).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j _ _ => abs_nonneg _

variable [IsProbabilityMeasure μ]

theorem memLp_partialSups (h : BoundedMartingale μ ℱ S b) (n : ℕ) :
    MemLp (fun ω => partialSups (fun k => ‖S k ω‖) n) 2 μ := by
  refine MemLp.of_bound ((h.stronglyMeasurable_partialSups n).mono (ℱ.le n)).aestronglyMeasurable
    (∑ j ∈ range n, |b j|) ?_
  filter_upwards [h.partialSups_le n] with ω hω
  rwa [Real.norm_of_nonneg (partialSups_nonneg n ω)]

variable [CompleteSpace H]



theorem integral_partialSups_mul_nonneg (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    0 ≤ ∫ ω, partialSups (fun k => ‖S k ω‖) k * (‖S (k + 1) ω‖ - ‖S k ω‖) ∂μ := by
  set G : Ω → H := fun ω => (partialSups (fun k => ‖S k ω‖) k * ‖S k ω‖⁻¹) • S k ω with hG
  have hGm : StronglyMeasurable[ℱ k] G := by
    refine StronglyMeasurable.smul ?_ (h.adapted k)
    refine (h.stronglyMeasurable_partialSups k).mul ?_
    exact ((h.adapted k).norm.measurable.inv).stronglyMeasurable
  have hGb : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ ∑ j ∈ range k, |b j| := by
    filter_upwards [h.partialSups_le k] with ω hω
    refine le_trans ?_ hω
    have h0 := partialSups_nonneg (S := S) k ω
    rw [hG]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h0 (inv_nonneg.2 (norm_nonneg _))), mul_assoc]
    refine mul_le_of_le_one_right h0 ?_
    rcases eq_or_ne ‖S k ω‖ 0 with h1 | h1
    · rw [h1]
      simp
    · rw [inv_mul_cancel₀ h1]
  have h1 := h.integral_inner_increment k hGm hGb
  rw [← h1]
  have hi1 : Integrable (fun ω => ⟪G ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    integrable_inner_of_memLp
      (MemLp.of_bound (hGm.mono (ℱ.le k)).aestronglyMeasurable _ hGb) (h.memLp_increment k 2)
  have hi2 : Integrable
      (fun ω => partialSups (fun k => ‖S k ω‖) k * (‖S (k + 1) ω‖ - ‖S k ω‖)) μ :=
    (h.memLp_partialSups k).integrable_mul ((h.memLp (k + 1) 2).norm.sub (h.memLp k 2).norm)
  refine integral_mono hi1 hi2 fun ω => ?_
  simp only [hG]
  have h0 := partialSups_nonneg (S := S) k ω
  rw [real_inner_smul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rcases eq_or_ne ‖S k ω‖ 0 with h2 | h2
  · rw [h2, inv_zero, zero_mul, sub_zero]
    exact norm_nonneg _
  · have h3 : 0 < ‖S k ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h2)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, mul_sub]
    have h4 := real_inner_le_norm (S k ω) (S (k + 1) ω)
    have h5 : ‖S k ω‖⁻¹ * ⟪S k ω, S (k + 1) ω⟫_ℝ ≤ ‖S (k + 1) ω‖ := by
      rw [inv_mul_le_iff₀ h3]
      exact h4
    have h6 : ‖S k ω‖⁻¹ * ‖S k ω‖ ^ 2 = ‖S k ω‖ := by
      field_simp
    linarith

 
theorem integral_sq_partialSups_le (h : BoundedMartingale μ ℱ S b) (n : ℕ) :
    ∫ ω, partialSups (fun k => ‖S k ω‖) n ^ 2 ∂μ ≤ 4 * ∫ ω, ‖S n ω‖ ^ 2 ∂μ := by
  have hi1 := (h.memLp_partialSups n).integrable_sq
  have hi2 (i : ℕ) : Integrable
      (fun ω => partialSups (fun k => ‖S k ω‖) i * (‖S (i + 1) ω‖ - ‖S i ω‖)) μ :=
    (h.memLp_partialSups i).integrable_mul ((h.memLp (i + 1) 2).norm.sub (h.memLp i 2).norm)
  have hi3 : Integrable (fun ω => ∑ i ∈ range n,
      partialSups (fun k => ‖S k ω‖) i * (‖S (i + 1) ω‖ - ‖S i ω‖)) μ :=
    integrable_finsetSum _ fun i _ => hi2 i
  have h1 := integral_mono (hi1.add (hi3.const_mul 4))
    ((h.memLp n 2).norm.integrable_sq.const_mul 4)
    fun ω => sq_partialSups_add_sum_le (fun k => ‖S k ω‖) n
  have h2 : ∫ ω, (partialSups (fun k => ‖S k ω‖) n ^ 2 + 4 * ∑ i ∈ range n,
      partialSups (fun k => ‖S k ω‖) i * (‖S (i + 1) ω‖ - ‖S i ω‖)) ∂μ =
        ∫ ω, partialSups (fun k => ‖S k ω‖) n ^ 2 ∂μ + 4 * ∑ i ∈ range n,
          ∫ ω, partialSups (fun k => ‖S k ω‖) i * (‖S (i + 1) ω‖ - ‖S i ω‖) ∂μ := by
    rw [integral_add hi1 (hi3.const_mul 4), integral_const_mul, integral_finsetSum _ fun i _ => hi2 i]
  have h3 : 0 ≤ ∑ i ∈ range n,
      ∫ ω, partialSups (fun k => ‖S k ω‖) i * (‖S (i + 1) ω‖ - ‖S i ω‖) ∂μ :=
    sum_nonneg fun i _ => h.integral_partialSups_mul_nonneg i
  have h4 : ∫ ω, 4 * ‖S n ω‖ ^ 2 ∂μ = 4 * ∫ ω, ‖S n ω‖ ^ 2 ∂μ := integral_const_mul _ _
  simp only [Pi.add_apply] at h1
  rw [h2, h4] at h1
  linarith

theorem lintegral_iSup_norm_sq_le_of_moment_le (h : BoundedMartingale μ ℱ S b) {C : ℝ}
    (hC : ∀ n, ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ C) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (‖S k ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (4 * C) := by
  have he (ω : Ω) : ⨆ k, ENNReal.ofReal (‖S k ω‖ ^ 2) =
      ⨆ n, ENNReal.ofReal (partialSups (fun k => ‖S k ω‖) n ^ 2) := by
    refine le_antisymm (iSup_mono fun k => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (le_partialSups (fun k => ‖S k ω‖) k) 2))
      (iSup_le fun n => ?_)
    obtain ⟨k, -, hk⟩ := exists_partialSups_eq (fun k => ‖S k ω‖) n
    rw [hk]
    exact le_iSup (fun k => ENNReal.ofReal (‖S k ω‖ ^ 2)) k
  simp_rw [he]
  rw [lintegral_iSup'
    (fun n => ((h.memLp_partialSups n).integrable_sq.1.aemeasurable).ennreal_ofReal)
    (ae_of_all _ fun ω i j hij => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (BoundedMartingale.partialSups_nonneg i ω) ((partialSups fun k => ‖S k ω‖).monotone hij) 2))]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (h.memLp_partialSups n).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((h.integral_sq_partialSups_le n).trans ?_)
  exact mul_le_mul_of_nonneg_left (hC n) (by norm_num)

end BoundedMartingale

end CovarianceLoss.GaussianInterval
