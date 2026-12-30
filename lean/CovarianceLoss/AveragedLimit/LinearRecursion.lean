import CovarianceLoss.AveragedLimit.Steps
import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.Intervention.Recursion
















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.FabianLimit
open CovarianceLoss.GaussianInterval (integrable_inner_of_memLp)
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]



structure LinearRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (γ : ℕ → ℝ) (A : H →L[ℝ] H)
    (x ξ : ℕ → Ω → H) (c s : ℝ) : Prop where
  step_pos : ∀ n, 0 < γ n
  tendsto_inv_sub : Tendsto (fun n => (γ (n + 1))⁻¹ - (γ n)⁻¹) atTop (𝓝 0)
  rate_pos : 0 < c
  contraction : ∀ᶠ n in atTop, ‖1 - γ n • A‖ ≤ 1 - c * γ n
  measurable_start : StronglyMeasurable[𝒢 0] (x 0)
  memLp_start : MemLp (x 0) 2 μ
  measurable_noise : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (ξ n)
  memLp_noise : ∀ n, MemLp (ξ n) 2 μ
  moment : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ s
  centred : ∀ n, μ[ξ n | 𝒢 n] =ᵐ[μ] 0
  step : ∀ n ω, x (n + 1) ω = x n ω - γ n • (A (x n ω) - ξ n ω)

 
noncomputable def weightedSum (ε : ℕ → ℝ) (x : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  ∑ k ∈ range n, ε k • x (k + 1) ω

 
theorem integral_norm_add_smul_sq {F G : Ω → H} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (a : ℝ) :
    ∫ ω, ‖F ω + a • G ω‖ ^ 2 ∂μ =
      ∫ ω, ‖F ω‖ ^ 2 ∂μ + 2 * a * ∫ ω, ⟪F ω, G ω⟫ ∂μ + a ^ 2 * ∫ ω, ‖G ω‖ ^ 2 ∂μ := by
  have i1 : Integrable (fun ω => ‖F ω‖ ^ 2) μ := hF.norm.integrable_sq
  have i2 : Integrable (fun ω => ‖G ω‖ ^ 2) μ := hG.norm.integrable_sq
  have i3 : Integrable (fun ω => ⟪F ω, G ω⟫) μ := integrable_inner_of_memLp hF hG
  have e (ω : Ω) : ‖F ω + a • G ω‖ ^ 2 =
      ‖F ω‖ ^ 2 + 2 * a * ⟪F ω, G ω⟫ + a ^ 2 * ‖G ω‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have i4 : Integrable (fun ω => ‖F ω‖ ^ 2 + 2 * a * ⟪F ω, G ω⟫) μ := i1.add (i3.const_mul _)
  simp_rw [e]
  rw [integral_add i4 (i2.const_mul _), integral_add i1 (i3.const_mul _), integral_const_mul,
    integral_const_mul]

theorem weightedSum_succ (ε : ℕ → ℝ) (x : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    weightedSum ε x (n + 1) ω = weightedSum ε x n ω + ε n • x (n + 1) ω :=
  sum_range_succ _ _

namespace LinearRecursion

variable {𝒢 : Filtration ℕ m₀} {γ ε : ℕ → ℝ} {A : H →L[ℝ] H} {x ξ : ℕ → Ω → H} {c s : ℝ}

theorem step' (h : LinearRecursion μ 𝒢 γ A x ξ c s) (n : ℕ) (ω : Ω) :
    x (n + 1) ω = (1 - γ n • A) (x n ω) + γ n • ξ n ω := by
  rw [h.step, smul_sub]
  change _ = x n ω - γ n • A (x n ω) + γ n • ξ n ω
  abel

theorem stronglyMeasurable (h : LinearRecursion μ 𝒢 γ A x ξ c s) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (x n) := by
  induction n with
  | zero => exact h.measurable_start
  | succ n ih =>
    have e : x (n + 1) = fun ω => (1 - γ n • A) (x n ω) + γ n • ξ n ω := funext (h.step' n)
    rw [e]
    exact (((1 - γ n • A).continuous.comp_stronglyMeasurable ih).mono (𝒢.mono n.le_succ)).add
      ((h.measurable_noise n).const_smul _)

theorem memLp (h : LinearRecursion μ 𝒢 γ A x ξ c s) (n : ℕ) : MemLp (x n) 2 μ := by
  induction n with
  | zero => exact h.memLp_start
  | succ n ih =>
    have e : x (n + 1) = fun ω => (1 - γ n • A) (x n ω) + γ n • ξ n ω := funext (h.step' n)
    rw [e]
    exact ((1 - γ n • A).comp_memLp' ih).add ((h.memLp_noise n).const_smul _)

theorem stronglyMeasurable_weightedSum (h : LinearRecursion μ 𝒢 γ A x ξ c s) (ε : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (weightedSum ε x n) := by
  unfold weightedSum
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
  exact ((h.stronglyMeasurable (k + 1)).mono (𝒢.mono (mem_range.1 hk))).const_smul _

theorem memLp_weightedSum (h : LinearRecursion μ 𝒢 γ A x ξ c s) (ε : ℕ → ℝ) (n : ℕ) :
    MemLp (weightedSum ε x n) 2 μ := by
  unfold weightedSum
  exact memLp_finsetSum _ fun k _ => (h.memLp (k + 1)).const_smul _

 
theorem eventually_mul_le_one (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    ∀ᶠ n in atTop, c * γ n ≤ 1 := by
  filter_upwards [h.contraction] with n hn
  linarith [norm_nonneg (1 - γ n • A)]

 
theorem eventually_inv_succ_le (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    ∀ᶠ n in atTop, (γ (n + 1))⁻¹ ≤ (γ n)⁻¹ * (1 + c / 2 * γ n) := by
  filter_upwards [h.tendsto_inv_sub.eventually_le_const (half_pos h.rate_pos)] with n hn
  have h1 : (γ n)⁻¹ * (1 + c / 2 * γ n) = (γ n)⁻¹ + c / 2 := by
    have := (h.step_pos n).ne'
    field_simp
  linarith

 
theorem eventually_step_succ_le (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    ∀ᶠ n in atTop, γ (n + 1) ≤ 2 * γ n := by
  filter_upwards [h.tendsto_inv_sub.eventually_const_le (neg_lt_zero.2 (half_pos h.rate_pos)),
    h.eventually_mul_le_one] with n hn h1
  have h2 := h.step_pos n
  have h3 : c ≤ (γ n)⁻¹ := by rwa [← one_div, le_div_iff₀ h2]
  have h4 : (γ n)⁻¹ / 2 ≤ (γ (n + 1))⁻¹ := by linarith
  have h5 : (2 * γ n)⁻¹ ≤ (γ (n + 1))⁻¹ := by
    rw [mul_inv]
    linarith
  exact (inv_le_inv₀ (by positivity) (h.step_pos (n + 1))).1 h5

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem integral_inner_noise (h : LinearRecursion μ 𝒢 γ A x ξ c s) {n : ℕ} {G : Ω → H}
    (hG : StronglyMeasurable[𝒢 n] G) (hG2 : MemLp G 2 μ) : ∫ ω, ⟪G ω, ξ n ω⟫ ∂μ = 0 :=
  Intervention.integral_inner_eq_zero (𝒢.le n) hG ((h.memLp_noise n).integrable one_le_two)
    (integrable_inner_of_memLp hG2 (h.memLp_noise n)) (h.centred n)

 
theorem integral_inner_succ (h : LinearRecursion μ 𝒢 γ A x ξ c s) {n : ℕ} {G : Ω → H}
    (hG : StronglyMeasurable[𝒢 n] G) (hG2 : MemLp G 2 μ) (K : H →L[ℝ] H) :
    ∫ ω, ⟪G ω, K (x (n + 1) ω)⟫ ∂μ = ∫ ω, ⟪G ω, (K * (1 - γ n • A)) (x n ω)⟫ ∂μ := by
  have h1 : ∫ ω, ⟪(ContinuousLinearMap.adjoint K) (G ω), ξ n ω⟫ ∂μ = 0 :=
    h.integral_inner_noise ((ContinuousLinearMap.adjoint K).continuous.comp_stronglyMeasurable hG)
      ((ContinuousLinearMap.adjoint K).comp_memLp' hG2)
  have i1 : Integrable (fun ω => ⟪G ω, (K * (1 - γ n • A)) (x n ω)⟫) μ :=
    integrable_inner_of_memLp hG2 ((K * (1 - γ n • A)).comp_memLp' (h.memLp n))
  have i2 : Integrable (fun ω => ⟪(ContinuousLinearMap.adjoint K) (G ω), ξ n ω⟫) μ :=
    integrable_inner_of_memLp ((ContinuousLinearMap.adjoint K).comp_memLp' hG2) (h.memLp_noise n)
  have e (ω : Ω) : ⟪G ω, K (x (n + 1) ω)⟫ = ⟪G ω, (K * (1 - γ n • A)) (x n ω)⟫ +
      γ n * ⟪(ContinuousLinearMap.adjoint K) (G ω), ξ n ω⟫ := by
    rw [h.step', map_add, map_smul, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  simp_rw [e]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, h1, mul_zero, add_zero]

 
theorem eventually_integral_sq_le (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    ∀ᶠ n in atTop, ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ ≤
      (1 - c * γ n) * ∫ ω, ‖x n ω‖ ^ 2 ∂μ + γ n ^ 2 * s := by
  filter_upwards [h.contraction] with n hn
  have hF : MemLp (fun ω => (1 - γ n • A) (x n ω)) 2 μ := (1 - γ n • A).comp_memLp' (h.memLp n)
  have h0 : ∫ ω, ⟪(1 - γ n • A) (x n ω), ξ n ω⟫ ∂μ = 0 :=
    h.integral_inner_noise ((1 - γ n • A).continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable n)) hF
  have h1 : 0 ≤ 1 - c * γ n := (norm_nonneg _).trans hn
  have h2 : 1 - c * γ n ≤ 1 := by linarith [mul_pos h.rate_pos (h.step_pos n)]
  have h3 : ∫ ω, ‖(1 - γ n • A) (x n ω)‖ ^ 2 ∂μ ≤ (1 - c * γ n) * ∫ ω, ‖x n ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hF.norm.integrable_sq ((h.memLp n).norm.integrable_sq.const_mul _)
      fun ω => ?_
    have h4 : ‖(1 - γ n • A) (x n ω)‖ ≤ (1 - c * γ n) * ‖x n ω‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ hn _
    calc ‖(1 - γ n • A) (x n ω)‖ ^ 2 ≤ ((1 - c * γ n) * ‖x n ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = (1 - c * γ n) * ((1 - c * γ n) * ‖x n ω‖ ^ 2) := by ring
      _ ≤ (1 - c * γ n) * ‖x n ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) h2) h1
  simp_rw [h.step']
  rw [integral_norm_add_smul_sq hF (h.memLp_noise n), h0, mul_zero, add_zero]
  exact add_le_add h3 (mul_le_mul_of_nonneg_left (h.moment n) (sq_nonneg _))

 
theorem exists_moment_bound (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    ∃ C, 0 ≤ C ∧ ∀ n, ∫ ω, ‖x n ω‖ ^ 2 ∂μ ≤ C * γ n := by
  have hc := h.rate_pos
  have hs : 0 ≤ s := (integral_nonneg fun ω => sq_nonneg _).trans (h.moment 0)
  obtain ⟨C, hC⟩ := exists_bound_of_contraction (x := fun n => (γ n)⁻¹ * ∫ ω, ‖x n ω‖ ^ 2 ∂μ)
    (p := fun n => c / 2 * γ n) (K := 4 * s / c) (by
      filter_upwards [h.eventually_mul_le_one] with n hn
      have := mul_pos hc (h.step_pos n)
      constructor <;> nlinarith) (by
      filter_upwards [h.eventually_mul_le_one, h.eventually_inv_succ_le,
        h.eventually_integral_sq_le] with n h1 h2 h3
      have hγ := h.step_pos n
      set g := γ n
      set v := ∫ ω, ‖x n ω‖ ^ 2 ∂μ with hv
      have hv0 : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
      have hw0 : 0 ≤ ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
      have h4 : g⁻¹ * g = 1 := inv_mul_cancel₀ hγ.ne'
      have h5 : 0 ≤ g⁻¹ * (1 + c / 2 * g) := by positivity
      have h6 : 0 ≤ g⁻¹ * v := by positivity
      calc (γ (n + 1))⁻¹ * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ
          ≤ g⁻¹ * (1 + c / 2 * g) * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_right h2 hw0
        _ ≤ g⁻¹ * (1 + c / 2 * g) * ((1 - c * g) * v + g ^ 2 * s) :=
          mul_le_mul_of_nonneg_left h3 h5
        _ = (1 + c / 2 * g) * (1 - c * g) * (g⁻¹ * v) +
            (1 + c / 2 * g) * (g⁻¹ * g) * (g * s) := by ring
        _ ≤ (1 - c / 2 * g) * (g⁻¹ * v) + 2 * (g * s) := by
          rw [h4, mul_one]
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ h6)
            (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
          nlinarith [mul_pos (mul_pos hc hγ) (mul_pos hc hγ)]
        _ = (1 - c / 2 * g) * (g⁻¹ * v) + c / 2 * g * (4 * s / c) := by
          field_simp
          ring)
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have h1 := hC n
  have h2 := h.step_pos n
  rw [inv_mul_le_iff₀ h2, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)

 
theorem abs_integral_inner_weightedSum_succ_le (h : LinearRecursion μ 𝒢 γ A x ξ c s) (ε : ℕ → ℝ)
    {n : ℕ} (hn : ‖1 - γ n • A‖ ≤ 1 - c * γ n) {b : ℝ} (hb : 0 ≤ b)
    (hK : ∀ K : H →L[ℝ] H, |∫ ω, ⟪weightedSum ε x n ω, K (x n ω)⟫ ∂μ| ≤ b * ‖K‖)
    (K : H →L[ℝ] H) :
    |∫ ω, ⟪weightedSum ε x (n + 1) ω, K (x (n + 1) ω)⟫ ∂μ| ≤
      ((1 - c * γ n) * b + |ε n| * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ) * ‖K‖ := by
  have hR := h.memLp_weightedSum ε n
  have hx := h.memLp (n + 1)
  have i1 : Integrable (fun ω => ⟪weightedSum ε x n ω, K (x (n + 1) ω)⟫) μ :=
    integrable_inner_of_memLp hR (K.comp_memLp' hx)
  have i2 : Integrable (fun ω => ⟪x (n + 1) ω, K (x (n + 1) ω)⟫) μ :=
    integrable_inner_of_memLp hx (K.comp_memLp' hx)
  have e (ω : Ω) : ⟪weightedSum ε x (n + 1) ω, K (x (n + 1) ω)⟫ =
      ⟪weightedSum ε x n ω, K (x (n + 1) ω)⟫ + ε n * ⟪x (n + 1) ω, K (x (n + 1) ω)⟫ := by
    rw [weightedSum_succ, inner_add_left, real_inner_smul_left]
  have h1 : |∫ ω, ⟪weightedSum ε x n ω, K (x (n + 1) ω)⟫ ∂μ| ≤ (1 - c * γ n) * b * ‖K‖ := by
    rw [h.integral_inner_succ (h.stronglyMeasurable_weightedSum ε n) hR K]
    refine (hK _).trans ?_
    calc b * ‖K * (1 - γ n • A)‖ ≤ b * (‖K‖ * (1 - c * γ n)) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) hb
      _ = (1 - c * γ n) * b * ‖K‖ := by ring
  have h2 : |∫ ω, ⟪x (n + 1) ω, K (x (n + 1) ω)⟫ ∂μ| ≤ (∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ) * ‖K‖ := by
    rw [← integral_mul_const]
    refine (abs_integral_le_integral_abs).trans
      (integral_mono i2.abs (hx.norm.integrable_sq.mul_const _) fun ω => ?_)
    calc |⟪x (n + 1) ω, K (x (n + 1) ω)⟫| ≤ ‖x (n + 1) ω‖ * ‖K (x (n + 1) ω)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖x (n + 1) ω‖ * (‖K‖ * ‖x (n + 1) ω‖) :=
          mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
      _ = ‖x (n + 1) ω‖ ^ 2 * ‖K‖ := by ring
  simp_rw [e]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_mul, mul_assoc |ε n|]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))



theorem exists_mixed_bound (h : LinearRecursion μ 𝒢 γ A x ξ c s) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, 0 ≤ d n ∧ ∀ K : H →L[ℝ] H,
      |∫ ω, ⟪weightedSum ε x n ω, K (x n ω)⟫ ∂μ| ≤ d n * ‖K‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.contraction
  obtain ⟨C, hC0, hC⟩ := h.exists_moment_bound
  obtain ⟨d, hd, hstep⟩ := exists_seq_of_step
    (P := fun n b => 0 ≤ b ∧ ∀ K : H →L[ℝ] H,
      |∫ ω, ⟪weightedSum ε x n ω, K (x n ω)⟫ ∂μ| ≤ b * ‖K‖)
    (f := fun n b => (1 - c * γ n) * b + |ε n| * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ) (N := N)
    (fun n => by
      have hR := h.memLp_weightedSum ε n
      have hx := h.memLp n
      refine ⟨∫ ω, ‖weightedSum ε x n ω‖ * ‖x n ω‖ ∂μ,
        integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (norm_nonneg _), fun K => ?_⟩
      rw [← integral_mul_const]
      refine (abs_integral_le_integral_abs).trans (integral_mono
        (integrable_inner_of_memLp hR (K.comp_memLp' hx)).abs
        ((hR.norm.integrable_mul hx.norm).mul_const _) fun ω => ?_)
      calc |⟪weightedSum ε x n ω, K (x n ω)⟫| ≤ ‖weightedSum ε x n ω‖ * ‖K (x n ω)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖weightedSum ε x n ω‖ * (‖K‖ * ‖x n ω‖) :=
            mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
        _ = ‖weightedSum ε x n ω‖ * ‖x n ω‖ * ‖K‖ := by ring)
    (fun n hn b hb => ⟨add_nonneg (mul_nonneg ((norm_nonneg _).trans (hN n hn)) hb.1)
      (mul_nonneg (abs_nonneg _) (integral_nonneg fun ω => sq_nonneg _)),
      h.abs_integral_inner_weightedSum_succ_le ε (hN n hn) hb.1 hb.2⟩)
  refine ⟨d, ?_, hd⟩
  have hc := h.rate_pos
  have he : Tendsto (fun n => |ε n| * (2 * C / c)) atTop (𝓝 0) := by
    simpa using hε.abs.mul_const (2 * C / c)
  refine SpectralCollapse.tendsto_zero_of_contraction (p := fun n => c * γ n) (fun n => (hd n).1)
    ?_ ?_ he ?_
  · filter_upwards [h.eventually_mul_le_one] with n hn
    exact ⟨(mul_pos hc (h.step_pos n)).le, hn⟩
  · simp_rw [← mul_sum]
    exact (tendsto_sum_of_inv_sub h.step_pos h.tendsto_inv_sub).const_mul_atTop hc
  · filter_upwards [eventually_ge_atTop N, h.eventually_step_succ_le] with n hn h2
    rw [hstep n hn]
    refine add_le_add le_rfl ?_
    calc |ε n| * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ ≤ |ε n| * (C * (2 * γ n)) :=
          mul_le_mul_of_nonneg_left ((hC (n + 1)).trans (mul_le_mul_of_nonneg_left h2 hC0))
            (abs_nonneg _)
      _ = c * γ n * (|ε n| * (2 * C / c)) := by
        field_simp

 
theorem tendsto_integral_weightedSum_sq (h : LinearRecursion μ 𝒢 γ A x ξ c s)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ ω, ‖weightedSum ε x n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_moment_bound
  obtain ⟨d, hd0, hd⟩ := h.exists_mixed_bound hε
  have hc := h.rate_pos
  have e (n : ℕ) : ∫ ω, ‖weightedSum ε x (n + 1) ω‖ ^ 2 ∂μ - ∫ ω, ‖weightedSum ε x n ω‖ ^ 2 ∂μ =
      2 * ε n * ∫ ω, ⟪weightedSum ε x n ω, x (n + 1) ω⟫ ∂μ +
        ε n ^ 2 * ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ := by
    simp_rw [weightedSum_succ]
    rw [integral_norm_add_smul_sq (h.memLp_weightedSum ε n) (h.memLp (n + 1))]
    ring
  have h1 : Tendsto (fun n => ∫ ω, ‖weightedSum ε x (n + 1) ω‖ ^ 2 ∂μ -
      ∫ ω, ‖weightedSum ε x n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * |ε n| * d n + ε n ^ 2 * (C * c⁻¹)) atTop (𝓝 0) := by
      have := ((hε.abs.const_mul 2).mul hd0).add ((hε.pow 2).mul_const (C * c⁻¹))
      simpa using this
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h.contraction, (tendsto_add_atTop_nat 1).eventually h.eventually_mul_le_one]
      with n hn h3
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 := h.integral_inner_succ (h.stronglyMeasurable_weightedSum ε n)
        (h.memLp_weightedSum ε n) 1
      have h5 : ∫ ω, ⟪weightedSum ε x n ω, x (n + 1) ω⟫ ∂μ =
          ∫ ω, ⟪weightedSum ε x n ω, (1 * (1 - γ n • A)) (x n ω)⟫ ∂μ := h4
      rw [h5, one_mul]
      refine ((hd n).2 _).trans (mul_le_of_le_one_right (hd n).1 (hn.trans ?_))
      linarith [mul_pos hc (h.step_pos n)]
    · have h6 : 0 ≤ ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h6)]
      refine mul_le_mul_of_nonneg_left ((hC (n + 1)).trans (mul_le_mul_of_nonneg_left ?_ hC0))
        (sq_nonneg _)
      rwa [← one_div, le_div_iff₀' hc]
  refine h1.cesaro.congr fun n => ?_
  rw [sum_range_sub fun n => ∫ ω, ‖weightedSum ε x n ω‖ ^ 2 ∂μ]
  simp [weightedSum]

end LinearRecursion

end CovarianceLoss.AveragedLimit
