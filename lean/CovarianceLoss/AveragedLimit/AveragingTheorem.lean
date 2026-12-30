import CovarianceLoss.AveragedLimit.Average
















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.FabianLimit
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ}
  {A B T T' : H →L[ℝ] H} {b p : H} {x ξ : ℕ → Ω → H} {c s : ℝ}

 
theorem sqrt_smul_average_sub_add (hTT' : T * T' = 1) (n : ℕ) (ω : Ω) :
    √(n : ℝ) • (average x n ω - p) + (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω) =
      T (√(n : ℝ) • average (fun n ω => T' (x n ω - p)) n ω -
        (√(n : ℝ))⁻¹ • ∑ k ∈ range n, (T' * B * T) (T' (-ξ k ω))) := by
  have h0 (y : H) : T (T' y) = y := DFunLike.congr_fun hTT' y
  have h2 (k : ℕ) : T ((T' * B * T) (T' (-ξ k ω))) = -B (ξ k ω) := by
    change T (T' (B (T (T' (-ξ k ω))))) = _
    rw [h0, h0, map_neg]
  rw [map_sub, map_smul, map_smul, map_sum]
  simp only [h2, sum_neg_distrib, smul_neg, sub_neg_eq_add]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [average, average, map_smul, map_sum]
    simp only [h0, sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_sub (n : ℝ)⁻¹, smul_smul, inv_mul_cancel₀ hn', one_smul]




theorem tendsto_integral_of_conj [IsProbabilityMeasure μ] [CompleteSpace H] {s' : ℝ}
    (hTT' : T * T' = 1) (hT'T : T' * T = 1) (hB : B * A = 1)
    (h : LinearRecursion μ 𝒢 γ (T' * A * T) (fun n ω => T' (x n ω - p)) (fun n ω => T' (-ξ n ω))
      c s') :
    Tendsto (fun n : ℕ => ∫ ω, ‖√(n : ℝ) • (average x n ω - p) +
      (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hB' : (T' * B * T) * (T' * A * T) = 1 := by
    calc _ = T' * B * (T * T') * A * T := by simp only [mul_assoc]
      _ = T' * (B * A) * T := by rw [hTT', mul_one, mul_assoc T']
      _ = 1 := by rw [hB, mul_one, hT'T]
  have h1 := (h.tendsto_integral_sqrt_smul_average_sub hB').const_mul (‖T‖ ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h1
  have i1 : MemLp (fun ω => √(n : ℝ) • average (fun n ω => T' (x n ω - p)) n ω -
      (√(n : ℝ))⁻¹ • ∑ k ∈ range n, (T' * B * T) (T' (-ξ k ω))) 2 μ :=
    (((memLp_finsetSum _ fun k _ => h.memLp k).const_smul _).const_smul _).sub
      ((memLp_finsetSum _ fun k _ => (T' * B * T).comp_memLp' (h.memLp_noise k)).const_smul _)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    (i1.norm.integrable_sq.const_mul _) (.of_forall fun ω => ?_)
  simp only
  rw [sqrt_smul_average_sub_add hTT', ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2



theorem tendstoInDistribution_of_tendsto_integral [IsProbabilityMeasure μ] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {B : H →L[ℝ] H} {x ξ : ℕ → Ω → H} {p : H}
    (hx : ∀ n, MemLp (x n) 2 μ) (hξ : ∀ n, MemLp (ξ n) 2 μ)
    (h : Tendsto (fun n : ℕ => ∫ ω, ‖√(n : ℝ) • (average x n ω - p) +
      (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)‖ ^ 2 ∂μ) atTop (𝓝 0))
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → H}
    (hZ : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω) atTop Z
      (fun _ => μ) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (average x n ω - p)) atTop
      (fun ω' => -B (Z ω')) (fun _ => μ) P' := by
  have hX (n : ℕ) : MemLp (fun ω => √(n : ℝ) • (average x n ω - p)) 2 μ :=
    (((memLp_finsetSum _ fun k _ => hx k).const_smul _).sub (memLp_const _)).const_smul _
  have hY (n : ℕ) : MemLp (fun ω => -((√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω))) 2 μ :=
    ((memLp_finsetSum _ fun k _ => B.comp_memLp' (hξ k)).const_smul _).neg
  have h1 : TendstoInDistribution (fun (n : ℕ) ω => -((√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)))
      atTop (fun ω' => -B (Z ω')) (fun _ => μ) P' := by
    refine (hZ.continuous_comp B.continuous.neg).congr (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω' => rfl)
    change -B ((√(n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω) = _
    rw [map_smul, map_sum]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1
    (GaussianInterval.tendstoInMeasure_of_tendsto_integral_sq (fun n => (hX n).sub (hY n)) ?_)
    fun n => (hX n).aestronglyMeasurable.aemeasurable
  refine h.congr fun n => integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Pi.sub_apply, sub_neg_eq_add]




structure AveragingConditions (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (γ : ℕ → ℝ) (A : H →L[ℝ] H)
    (b : H) (x ξ : ℕ → Ω → H) (s : ℝ) : Prop where
  steps : SlowSteps γ
  measurable_start : StronglyMeasurable[𝒢 0] (x 0)
  memLp_start : MemLp (x 0) 2 μ
  measurable_noise : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (ξ n)
  memLp_noise : ∀ n, MemLp (ξ n) 2 μ
  moment : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ s
  centred : ∀ n, μ[ξ n | 𝒢 n] =ᵐ[μ] 0
  step : ∀ n ω, x (n + 1) ω = x n ω - γ n • (A (x n ω) - b + ξ n ω)

namespace AveragingConditions

theorem memLp [IsProbabilityMeasure μ] (h : AveragingConditions μ 𝒢 γ A b x ξ s) (n : ℕ) :
    MemLp (x n) 2 μ := by
  induction n with
  | zero => exact h.memLp_start
  | succ n ih =>
    have h1 : MemLp (fun ω => A (x n ω) - b + ξ n ω) 2 μ :=
      ((A.comp_memLp' ih).sub (memLp_const b)).add (h.memLp_noise n)
    have e : x (n + 1) = fun ω => x n ω - γ n • (A (x n ω) - b + ξ n ω) := funext (h.step n)
    rw [e]
    exact ih.sub (h1.const_smul _)

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem linearRecursion (h : AveragingConditions μ 𝒢 γ A b x ξ s) {κ : ℝ} (hκ : 0 < κ)
    (hTT' : T * T' = 1) (hco : ∀ y, κ * ‖y‖ ^ 2 ≤ ⟪y, (T' * A * T) y⟫) (hp : A p = b) :
    LinearRecursion μ 𝒢 γ (T' * A * T) (fun n ω => T' (x n ω - p)) (fun n ω => T' (-ξ n ω)) (κ / 4)
      (‖T'‖ ^ 2 * s) := by
  refine
    { step_pos := h.steps.pos
      tendsto_inv_sub := h.steps.tendsto_inv_sub
      rate_pos := by positivity
      contraction := ?_
      measurable_start := T'.continuous.comp_stronglyMeasurable
        (h.measurable_start.sub stronglyMeasurable_const)
      memLp_start := T'.comp_memLp' (h.memLp_start.sub (memLp_const _))
      measurable_noise := fun n => T'.continuous.comp_stronglyMeasurable (h.measurable_noise n).neg
      memLp_noise := fun n => T'.comp_memLp' (h.memLp_noise n).neg
      moment := fun n => ?_
      centred := fun n => ?_
      step := fun n ω => ?_ }
  · filter_upwards [eventually_norm_one_sub_smul_le hκ hco h.steps.stepSizes] with n hn
    exact hn _ (by simpa using (half_pos hκ).le)
  · refine (integral_mono (T'.comp_memLp' (h.memLp_noise n).neg).norm.integrable_sq
      ((h.memLp_noise n).norm.integrable_sq.const_mul (‖T'‖ ^ 2)) fun ω => ?_).trans ?_
    · have h1 := T'.le_opNorm (-ξ n ω)
      rw [norm_neg] at h1
      calc ‖T' (-ξ n ω)‖ ^ 2 ≤ (‖T'‖ * ‖ξ n ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖T'‖ ^ 2 * ‖ξ n ω‖ ^ 2 := mul_pow _ _ _
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.moment n) (sq_nonneg _)
  · have h1 := (-T').comp_condExp_comm (m := 𝒢 n) ((h.memLp_noise n).integrable one_le_two)
    have e : (fun ω => T' (-ξ n ω)) = ⇑(-T') ∘ ξ n := by
      funext ω
      simp
    rw [e]
    refine h1.symm.trans ?_
    filter_upwards [h.centred n] with ω hω
    simp [hω]
  · have h0 (y : H) : T (T' y) = y := DFunLike.congr_fun hTT' y
    have h2 : (T' * A * T) (T' (x n ω - p)) = T' (A (x n ω) - b) := by
      change T' (A (T (T' _))) = _
      rw [h0, map_sub A, hp]
    rw [h2, h.step, ← map_sub, ← map_smul, ← map_sub]
    congr 1
    rw [sub_neg_eq_add]
    abel



theorem tendsto_integral (h : AveragingConditions μ 𝒢 γ A b x ξ s) {κ : ℝ} (hκ : 0 < κ)
    (hTT' : T * T' = 1) (hT'T : T' * T = 1) (hco : ∀ y, κ * ‖y‖ ^ 2 ≤ ⟪y, (T' * A * T) y⟫)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    Tendsto (fun n : ℕ => ∫ ω, ‖√(n : ℝ) • (average x n ω - B b) +
      (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_integral_of_conj hTT' hT'T hBA
    (h.linearRecursion hκ hTT' hco (DFunLike.congr_fun hAB b))



theorem tendstoInDistribution [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (h : AveragingConditions μ 𝒢 γ A b x ξ s) {κ : ℝ} (hκ : 0 < κ)
    (hTT' : T * T' = 1) (hT'T : T' * T = 1) (hco : ∀ y, κ * ‖y‖ ^ 2 ≤ ⟪y, (T' * A * T) y⟫)
    (hAB : A * B = 1) (hBA : B * A = 1) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → H}
    (hZ : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω) atTop Z
      (fun _ => μ) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (average x n ω - B b)) atTop
      (fun ω' => -B (Z ω')) (fun _ => μ) P' :=
  tendstoInDistribution_of_tendsto_integral h.memLp h.memLp_noise
    (h.tendsto_integral hκ hTT' hT'T hco hAB hBA) hZ

end AveragingConditions

end CovarianceLoss.AveragedLimit
