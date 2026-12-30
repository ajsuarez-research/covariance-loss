import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Process.Filtration









namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem norm_add_pow_four_le (s x : H) {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖s + x‖ ^ 4 ≤
      ‖s‖ ^ 4 + 4 * ⟪‖s‖ ^ 2 • s, x⟫_ℝ + 8 * b ^ 2 * ‖s‖ ^ 2 + 3 * b ^ 4 := by
  have h1 : ‖s + x‖ ^ 4 = (‖s‖ ^ 2 + 2 * ⟪s, x⟫_ℝ + ‖x‖ ^ 2) ^ 2 := by
    rw [← norm_add_sq_real]
    ring
  have h2 : ⟪s, x⟫_ℝ ^ 2 ≤ ‖s‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s x) 2
  have h3 : ‖x‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h4 : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ b ^ 2 * b ^ 2 :=
    mul_le_mul h3 h3 (sq_nonneg _) (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖s‖)
  rw [h1, real_inner_smul_left]
  nlinarith [sq_nonneg (⟪s, x⟫_ℝ - ‖x‖ ^ 2)]

 
theorem integrable_inner_of_memLp {F G : Ω → H} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun ω => ⟪F ω, G ω⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hG.toLp G)).congr ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

 
structure BoundedMartingale (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → H)
    (b : ℕ → ℝ) : Prop where
  start : ∀ᵐ ω ∂μ, S 0 ω = 0
  adapted : ∀ k, StronglyMeasurable[ℱ k] (S k)
  bound : ∀ k, ∀ᵐ ω ∂μ, ‖S (k + 1) ω - S k ω‖ ≤ b k
  centred : ∀ k, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] =ᵐ[μ] 0

namespace BoundedMartingale

variable {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ}

omit [InnerProductSpace ℝ H] in
private theorem norm_sum_le [NormedSpace ℝ H] (h0 : ∀ᵐ ω ∂μ, S 0 ω = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, ‖S (k + 1) ω - S k ω‖ ≤ b k) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖S k ω‖ ≤ ∑ j ∈ range k, b j := by
  induction k with
  | zero =>
    filter_upwards [h0] with ω hω
    simp [hω]
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    rw [sum_range_succ]
    calc ‖S (k + 1) ω‖ = ‖S k ω + (S (k + 1) ω - S k ω)‖ := by rw [add_sub_cancel]
      _ ≤ ‖S k ω‖ + ‖S (k + 1) ω - S k ω‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2

 
theorem norm_le (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖S k ω‖ ≤ ∑ j ∈ range k, b j :=
  norm_sum_le h.start h.bound k

theorem aestronglyMeasurable (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    AEStronglyMeasurable (S k) μ :=
  ((h.adapted k).mono (ℱ.le k)).aestronglyMeasurable

variable [IsProbabilityMeasure μ]

theorem memLp (h : BoundedMartingale μ ℱ S b) (k : ℕ) (p : ℝ≥0∞) : MemLp (S k) p μ :=
  MemLp.of_bound (h.aestronglyMeasurable k) _ (h.norm_le k)

theorem memLp_increment (h : BoundedMartingale μ ℱ S b) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω => S (k + 1) ω - S k ω) p μ :=
  (h.memLp (k + 1) p).sub (h.memLp k p)

 
theorem integral_inner_increment [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) (k : ℕ)
    {G : Ω → H} (hG : StronglyMeasurable[ℱ k] G) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C) :
    ∫ ω, ⟪G ω, S (k + 1) ω - S k ω⟫_ℝ ∂μ = 0 := by
  have hi := (h.memLp_increment k 1).integrable le_rfl
  have hp : μ[fun ω => ⟪G ω, S (k + 1) ω - S k ω⟫_ℝ | ℱ k] =ᵐ[μ]
      fun ω => ⟪G ω, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] ω⟫_ℝ :=
    condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le k) hG hi C hC
  rw [← integral_condExp (ℱ.le k), integral_congr_ae hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.centred k] with ω hω
  rw [hω]
  simp

 
theorem second_moment_succ [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S (k + 1) ω‖ ^ 2 ∂μ =
      ∫ ω, ‖S k ω‖ ^ 2 ∂μ + ∫ ω, ‖S (k + 1) ω - S k ω‖ ^ 2 ∂μ := by
  have h1 := (h.memLp k 2).norm.integrable_sq
  have h2 := (h.memLp_increment k 2).norm.integrable_sq
  have h3 : Integrable (fun ω => 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    (integrable_inner_of_memLp (h.memLp k 2) (h.memLp_increment k 2)).const_mul 2
  have h4 : Integrable (fun ω => ‖S k ω‖ ^ 2 + 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    h1.add h3
  have he : (fun ω => ‖S (k + 1) ω‖ ^ 2) = fun ω =>
      (‖S k ω‖ ^ 2 + 2 * ⟪S k ω, S (k + 1) ω - S k ω⟫_ℝ) + ‖S (k + 1) ω - S k ω‖ ^ 2 := by
    funext ω
    rw [← norm_add_sq_real, add_sub_cancel]
  rw [he, integral_add h4 h2, integral_add h1 h3, integral_const_mul,
    h.integral_inner_increment k (h.adapted k) (h.norm_le k), mul_zero, add_zero]

theorem integral_sq_increment_le (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S (k + 1) ω - S k ω‖ ^ 2 ∂μ ≤ b k ^ 2 := by
  have h2 := (h.memLp_increment k 2).norm.integrable_sq
  refine (integral_mono_ae h2 (integrable_const (b k ^ 2)) ?_).trans (by simp)
  filter_upwards [h.bound k] with ω hω
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

 
theorem second_moment_le [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S k ω‖ ^ 2 ∂μ ≤ ∑ j ∈ range k, b j ^ 2 := by
  induction k with
  | zero =>
    refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
    filter_upwards [h.start] with ω hω
    simp [hω]
  | succ k ih =>
    rw [h.second_moment_succ k, sum_range_succ]
    exact add_le_add ih (h.integral_sq_increment_le k)

 
theorem fourth_moment_succ_le [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S (k + 1) ω‖ ^ 4 ∂μ ≤
      ∫ ω, ‖S k ω‖ ^ 4 ∂μ + 8 * b k ^ 2 * ∫ ω, ‖S k ω‖ ^ 2 ∂μ + 3 * b k ^ 4 := by
  have h4 (j : ℕ) : Integrable (fun ω => ‖S j ω‖ ^ 4) μ := by
    have := (h.memLp j 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa using this
  have h2 := (h.memLp k 2).norm.integrable_sq
  have hG : StronglyMeasurable[ℱ k] fun ω => ‖S k ω‖ ^ 2 • S k ω :=
    ((h.adapted k).norm.pow 2).smul (h.adapted k)
  have hC : ∀ᵐ ω ∂μ, ‖‖S k ω‖ ^ 2 • S k ω‖ ≤ (∑ j ∈ range k, b j) ^ 2 * ∑ j ∈ range k, b j := by
    filter_upwards [h.norm_le k] with ω hω
    rw [norm_smul, norm_pow, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hω 2) hω (norm_nonneg _) (by positivity)
  have h3 : Integrable (fun ω => 4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    (integrable_inner_of_memLp (MemLp.of_bound (hG.mono (ℱ.le k)).aestronglyMeasurable _ hC)
      (h.memLp_increment k 2)).const_mul 4
  have h5 : Integrable (fun ω => 8 * b k ^ 2 * ‖S k ω‖ ^ 2) μ := h2.const_mul _
  have h6 : Integrable (fun ω => ‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ := (h4 k).add h3
  have hr : Integrable (fun ω => ‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ + 8 * b k ^ 2 * ‖S k ω‖ ^ 2) μ :=
    h6.add h5
  have hle : ∫ ω, ‖S (k + 1) ω‖ ^ 4 ∂μ ≤ ∫ ω, (‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ + 8 * b k ^ 2 * ‖S k ω‖ ^ 2 +
        3 * b k ^ 4) ∂μ := by
    refine integral_mono_ae (h4 _) (hr.add (integrable_const (3 * b k ^ 4))) ?_
    filter_upwards [h.bound k] with ω hω
    simpa only [add_sub_cancel] using norm_add_pow_four_le (S k ω) (S (k + 1) ω - S k ω) hω
  refine hle.trans (le_of_eq ?_)
  rw [integral_add hr (integrable_const _), integral_add h6 h5, integral_add (h4 k) h3,
    integral_const_mul, integral_const_mul, h.integral_inner_increment k hG hC]
  simp



theorem fourth_moment_le [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S k ω‖ ^ 4 ∂μ ≤ 4 * (∑ j ∈ range k, b j ^ 2) ^ 2 := by
  induction k with
  | zero =>
    refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
    filter_upwards [h.start] with ω hω
    simp [hω]
  | succ k ih =>
    refine (h.fourth_moment_succ_le k).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (h.second_moment_le k)
      (by positivity : 0 ≤ 8 * b k ^ 2)
    rw [sum_range_succ]
    nlinarith [sq_nonneg (b k ^ 2)]

 
theorem lintegral_limit_pow_four_le [CompleteSpace H] (h : BoundedMartingale μ ℱ S b) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω))) {A : ℝ}
    (hA : ∀ k, ∑ j ∈ range k, b j ^ 2 ≤ A) :
    ∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 4) ∂μ ≤ ENNReal.ofReal (4 * A ^ 2) := by
  have h4 (j : ℕ) : Integrable (fun ω => ‖S j ω‖ ^ 4) μ := by
    have := (h.memLp j 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa using this
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (‖S k ω‖ ^ 4) ∂μ ≤ ENNReal.ofReal (4 * A ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h4 k) (Eventually.of_forall fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ((h.fourth_moment_le k).trans ?_)
    have h0 : 0 ≤ ∑ j ∈ range k, b j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hA k) 2) (by norm_num)
  calc ∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 4) ∂μ
      = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (‖S k ω‖ ^ 4)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hT] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hω.norm).pow 4)).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (‖S k ω‖ ^ 4) ∂μ) atTop :=
        lintegral_liminf_le' fun k => ((h4 k).1.aemeasurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal (4 * A ^ 2) := by
        refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
        obtain ⟨k, hk'⟩ := hc.exists
        exact hk'.trans (hk k)

end BoundedMartingale

end CovarianceLoss.GaussianInterval
