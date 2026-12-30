import Mathlib.Probability.Martingale.OptionalStopping
import CovarianceLoss.GaussianInterval.MartingaleMoments









namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal InnerProductSpace

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ}

namespace BoundedMartingale

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem condExp_inner_increment (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    μ[fun ω => ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
  have hi := (h.memLp_increment k 1).integrable le_rfl
  have hp : μ[fun ω => ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ | ℱ k] =ᵐ[μ]
      fun ω => ⟪S k ω, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] ω⟫_ℝ :=
    condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le k) (h.adapted k) hi _ (h.norm_le k)
  filter_upwards [hp, h.centred k] with ω h1 h2
  rw [h1, h2]
  simp

 
theorem submartingale_norm_sq (h : BoundedMartingale μ ℱ S b) :
    Submartingale (fun k ω => ‖S k ω‖ ^ 2) ℱ μ := by
  have hi (k : ℕ) : Integrable (fun ω => ‖S k ω‖ ^ 2) μ := (h.memLp k 2).norm.integrable_sq
  refine submartingale_nat (fun k => (h.adapted k).norm.pow 2) hi fun k => ?_
  have h2 := (h.memLp_increment k 2).norm.integrable_sq
  have h3 : Integrable (fun ω => 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    (integrable_inner_of_memLp (h.memLp k 2) (h.memLp_increment k 2)).const_mul 2
  have he : (fun ω => ‖S (k + 1) ω‖ ^ 2) = fun ω =>
      (‖S k ω‖ ^ 2 + 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) + ‖S (k + 1) ω - S k ω‖ ^ 2 := by
    funext ω
    rw [← norm_add_sq_real, add_sub_cancel]
  have h4 : μ[fun ω => ‖S k ω‖ ^ 2 | ℱ k] = fun ω => ‖S k ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) ((h.adapted k).norm.pow 2) (hi k)
  have h5 := condExp_add (m := ℱ k) ((hi k).add h3) h2
  have h6 := condExp_add (m := ℱ k) (hi k) h3
  have h7 := condExp_smul (μ := μ) (2 : ℝ)
    (fun ω => ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) (ℱ k)
  have h8 := condExp_nonneg (μ := μ) (m := ℱ k) (f := fun ω => ‖S (k + 1) ω - S k ω‖ ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _)
  rw [he]
  filter_upwards [h5, h6, h7, h8, h.condExp_inner_increment k] with ω h5 h6 h7 h8 h9
  have h10 : μ[fun ω => (‖S k ω‖ ^ 2 + 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) +
      ‖S (k + 1) ω - S k ω‖ ^ 2 | ℱ k] ω = ‖S k ω‖ ^ 2 +
        μ[fun ω => ‖S (k + 1) ω - S k ω‖ ^ 2 | ℱ k] ω := by
    refine h5.trans ?_
    rw [Pi.add_apply]
    congr 1
    refine h6.trans ?_
    rw [Pi.add_apply, h4]
    have h11 := h7.trans (congrArg (fun t => (2 : ℝ) • t) h9)
    rw [Pi.zero_apply, smul_zero] at h11
    exact (congrArg _ h11).trans (add_zero _)
  rw [h10]
  exact le_add_of_nonneg_right h8



theorem measure_exists_le_norm_le (h : BoundedMartingale μ ℱ S b) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    μ {ω | ∃ k ≤ n, r ≤ ‖S k ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖S n ω‖ ^ 2 ∂μ) / r ^ 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 := maximal_ineq h.submartingale_norm_sq (fun k ω => sq_nonneg ‖S k ω‖)
    (ε := (r ^ 2).toNNReal) n
  have h2 : {ω | ((r ^ 2).toNNReal : ℝ) ≤
      (range (n + 1)).sup' nonempty_range_add_one fun k => ‖S k ω‖ ^ 2} =
        {ω | ∃ k ≤ n, r ≤ ‖S k ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, Nat.lt_succ_iff,
      Real.coe_toNNReal _ hr2.le]
    exact exists_congr fun k => and_congr_right fun _ =>
      pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero
  rw [h2] at h1
  have h4 : ENNReal.ofReal (∫ ω in {ω | ∃ k ≤ n, r ≤ ‖S k ω‖}, ‖S n ω‖ ^ 2 ∂μ) ≤
      ENNReal.ofReal (∫ ω, ‖S n ω‖ ^ 2 ∂μ) :=
    ENNReal.ofReal_le_ofReal (setIntegral_le_integral (h.memLp n 2).norm.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _))
  rw [ENNReal.ofReal_div_of_pos hr2, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr2).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1.trans h4

 
theorem measure_exists_le_norm_le_sum (h : BoundedMartingale μ ℱ S b) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    μ {ω | ∃ k ≤ n, r ≤ ‖S k ω‖} ≤ ENNReal.ofReal ((∑ j ∈ range n, b j ^ 2) / r ^ 2) :=
  (h.measure_exists_le_norm_le n hr).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (h.second_moment_le n) (sq_nonneg r)))

end BoundedMartingale

end CovarianceLoss.GaussianInterval
