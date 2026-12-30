import CovarianceLoss.ExternalLimit.LinearizationSteps
import CovarianceLoss.ExternalLimit.MomentArray
import CovarianceLoss.Intervention.Recursion



































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem tendsto_integral_mul_of_integral_sq_le [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} {C : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf0 : ∀ n ω, 0 ≤ f n ω) (hf1 : ∀ n ω, f n ω ≤ 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0))
    (hg : ∀ n, MemLp (g n) 2 μ) (hg0 : ∀ n ω, 0 ≤ g n ω) (hC : ∀ n, ∫ ω, g n ω ^ 2 ∂μ ≤ C) :
    Tendsto (fun n => ∫ ω, f n ω * g n ω ∂μ) atTop (𝓝 0) := by
  have hsq (n : ℕ) (ω : Ω) : ‖f n ω ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hf0 n ω) (hf1 n ω)
  have hfi (n : ℕ) : Integrable (fun ω => f n ω ^ 2) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) ((hf n).pow 2) (.of_forall (hsq n))
  have halim : Tendsto (fun n => ∫ ω, f n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (F := fun n ω => f n ω ^ 2) (f := fun _ => (0 : ℝ)) (fun n => (hf n).pow 2)
      (integrable_const _) (fun n => .of_forall (hsq n))
      (hlim.mono fun ω hω => by
        have h1 := hω.pow 2
        rwa [zero_pow two_ne_zero] at h1)
    rwa [integral_zero] at h
  have hτ : Tendsto (fun n : ℕ => (√(∫ ω, f n ω ^ 2 ∂μ) + 1 / ((n : ℝ) + 1)) * ((1 + C) / 2))
      atTop (𝓝 0) := by
    have h1 := (((Real.continuous_sqrt.tendsto 0).comp halim).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const ((1 + C) / 2)
    rw [Real.sqrt_zero, add_zero, zero_mul] at h1
    exact h1
  refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg (hf0 n ω) (hg0 n ω))
    (fun n => ?_) hτ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ ω, f n ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = √a + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← ha, ← hτdef]
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact integral_nonneg fun ω => sq_nonneg _
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hτ0 : 0 < τ := by
    rw [hτdef]
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hn0
  have haτ : a ≤ τ ^ 2 := by
    have h1 : √a ≤ τ := by
      rw [hτdef]
      exact le_add_of_nonneg_right hn0.le
    calc a = √a ^ 2 := (Real.sq_sqrt ha0).symm
      _ ≤ τ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hfg : Integrable (fun ω => f n ω * g n ω) μ := by
    refine Integrable.mono' ((hg n).integrable one_le_two)
      ((hf n).mul (hg n).aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 n ω) (hg0 n ω))]
    exact mul_le_of_le_one_left (hg0 n ω) (hf1 n ω)
  have hg2 : Integrable (fun ω => g n ω ^ 2) μ := (hg n).integrable_sq
  have hpt (ω : Ω) : 2 * τ * (f n ω * g n ω) ≤ f n ω ^ 2 + τ ^ 2 * g n ω ^ 2 := by
    nlinarith [sq_nonneg (f n ω - τ * g n ω)]
  have e1 : ∫ ω, 2 * τ * (f n ω * g n ω) ∂μ = 2 * τ * ∫ ω, f n ω * g n ω ∂μ :=
    integral_const_mul _ _
  have e2 : ∫ ω, (f n ω ^ 2 + τ ^ 2 * g n ω ^ 2) ∂μ = a + τ ^ 2 * ∫ ω, g n ω ^ 2 ∂μ := by
    rw [integral_add (hfi n) (hg2.const_mul _), integral_const_mul, ha]
  have hint : 2 * τ * ∫ ω, f n ω * g n ω ∂μ ≤ a + τ ^ 2 * ∫ ω, g n ω ^ 2 ∂μ := by
    rw [← e1, ← e2]
    exact integral_mono (hfg.const_mul _) ((hfi n).add (hg2.const_mul _)) hpt
  have h2 := mul_le_mul_of_nonneg_left (hC n) (sq_nonneg τ)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * τ)
  calc 2 * τ * ∫ ω, f n ω * g n ω ∂μ ≤ a + τ ^ 2 * ∫ ω, g n ω ^ 2 ∂μ := hint
    _ ≤ τ ^ 2 + τ ^ 2 * C := add_le_add haτ h2
    _ = 2 * τ * (τ * ((1 + C) / 2)) := by ring

omit [InnerProductSpace ℝ H] in


theorem setIntegral_norm_sq_le_of_lintegral_le [IsProbabilityMeasure μ] {ξ : Ω → H} {B : Set Ω}
    {τ : ℝ} {M : ℝ≥0} (hξ : MemLp ξ 2 μ) (hτ : 0 < τ)
    (hM : ∫⁻ ω in B, ‖ξ ω‖ₑ ^ (2 + τ) ∂μ ≤ M) : ∫ ω in B, ‖ξ ω‖ ^ 2 ∂μ ≤ 1 + M := by
  obtain ⟨hi, hle⟩ := integrableOn_rpow_norm_of_lintegral_le hξ.aestronglyMeasurable
    (by linarith : (0 : ℝ) ≤ 2 + τ) hM
  have hpt (ω : Ω) : ‖ξ ω‖ ^ 2 ≤ 1 + ‖ξ ω‖ ^ (2 + τ) := by
    have h0 := norm_nonneg (ξ ω)
    have h3 : 0 ≤ ‖ξ ω‖ ^ (2 + τ) := Real.rpow_nonneg h0 _
    rcases le_total ‖ξ ω‖ 1 with h1 | h1
    · have h2 : ‖ξ ω‖ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
      linarith
    · have h2 : ‖ξ ω‖ ^ (2 : ℝ) ≤ ‖ξ ω‖ ^ (2 + τ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      rw [Real.rpow_two] at h2
      linarith
  have hi1 : IntegrableOn (fun _ : Ω => (1 : ℝ)) B μ := (integrable_const (1 : ℝ)).integrableOn
  have hi2 : IntegrableOn (fun ω => ‖ξ ω‖ ^ 2) B μ := hξ.norm.integrable_sq.integrableOn
  calc ∫ ω in B, ‖ξ ω‖ ^ 2 ∂μ ≤ ∫ ω in B, (1 + ‖ξ ω‖ ^ (2 + τ)) ∂μ :=
        integral_mono hi2 (hi1.add hi) hpt
    _ = μ.real B + ∫ ω in B, ‖ξ ω‖ ^ (2 + τ) ∂μ := by
        rw [integral_add hi1 hi, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ 1 + M := add_le_add measureReal_le_one hle

section CutSum

variable {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ} {B : ℕ → Set Ω} {ξ : ℕ → Ω → H}

 
noncomputable def cutSum (γ : ℕ → ℝ) (A : H →L[ℝ] H) (N : ℕ) (B : ℕ → Set Ω) (ξ : ℕ → Ω → H)
    (n : ℕ) (ω : Ω) : H :=
  ∑ k ∈ range n, rowOp γ A N n k ((B k).indicator (ξ k) ω)

theorem cutSum_of_le {n : ℕ} (hn : n ≤ N) (ω : Ω) : cutSum γ A N B ξ n ω = 0 := by
  rw [cutSum]
  refine sum_eq_zero fun k _ => ?_
  rw [rowOp_of_le γ A hn k]
  rfl



theorem cutSum_succ {n : ℕ} (hn : N ≤ n) (ω : Ω) :
    cutSum γ A N B ξ (n + 1) ω =
      √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (cutSum γ A N B ξ n ω) +
        √(γ (n + 1)) • (B n).indicator (ξ n) ω := by
  rw [cutSum, cutSum, sum_range_succ, rowOp_succ_self γ A hn, map_sum, smul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [rowOp_succ_of_ne γ A N (mem_range.1 hk).ne]
  rfl

 
theorem stronglyMeasurable_cutSum {ℱ : Filtration ℕ m₀}
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (n : ℕ) : StronglyMeasurable[ℱ n] (cutSum γ A N B ξ n) := by
  have h1 : cutSum γ A N B ξ n =
      fun ω => ∑ k ∈ range n, rowOp γ A N n k ((B k).indicator (ξ k) ω) := rfl
  rw [h1]
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
  have hk' : k + 1 ≤ n := mem_range.1 hk
  exact (rowOp γ A N n k).continuous.comp_stronglyMeasurable
    (((hξ k).indicator (ℱ.mono k.le_succ _ (hB k))).mono (ℱ.mono hk'))

variable [CompleteSpace H] {ℱ : Filtration ℕ m₀}




theorem memLp_cutSum_and_integral_norm_sq_le [IsFiniteMeasure μ]
    (hS : StepContraction γ A c κ K N) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 μ) (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hB : ∀ k, MeasurableSet[ℱ k] (B k)) {M : ℝ} (hM : ∀ k, ∫ ω in B k, ‖ξ k ω‖ ^ 2 ∂μ ≤ M)
    (n : ℕ) :
    MemLp (cutSum γ A N B ξ n) 2 μ ∧ ∫ ω, ‖cutSum γ A N B ξ n ω‖ ^ 2 ∂μ ≤ M / κ := by
  have hκ := hS.rate_pos
  have hκne := hκ.ne'
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => sq_nonneg _).trans (hM 0)
  have hzero (n : ℕ) (hn : n ≤ N) :
      MemLp (cutSum γ A N B ξ n) 2 μ ∧ ∫ ω, ‖cutSum γ A N B ξ n ω‖ ^ 2 ∂μ ≤ M / κ := by
    have h0 : cutSum γ A N B ξ n = fun _ => 0 := funext fun ω => cutSum_of_le hn ω
    rw [h0]
    refine ⟨memLp_const 0, ?_⟩
    simpa using div_nonneg hM0 hκ.le
  induction n with
  | zero => exact hzero 0 (Nat.zero_le N)
  | succ n ih =>
    by_cases hn : N ≤ n
    swap
    · exact hzero (n + 1) (by omega)
    obtain ⟨ih2, ihle⟩ := ih
    have hg := hS.pos n
    have hgn := hS.pos_of_le hn
    have hBm : MeasurableSet (B n) := ℱ.le n _ (hB n)
    obtain ⟨a, hadef⟩ : ∃ a : Ω → H, a = fun ω =>
        √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (cutSum γ A N B ξ n ω) := ⟨_, rfl⟩
    have han (ω : Ω) :
        a ω = √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (cutSum γ A N B ξ n ω) := by
      rw [hadef]
    have ha2 : MemLp a 2 μ := by
      rw [hadef]
      exact ((1 - γ (n + 1) • A).comp_memLp' ih2).const_smul _
    have hb2 : MemLp ((B n).indicator (ξ n)) 2 μ := (hξ2 n).indicator hBm.nullMeasurableSet
    have ham : StronglyMeasurable[ℱ n] a := by
      rw [hadef]
      exact ((1 - γ (n + 1) • A).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_cutSum hξ hB n)).const_smul _
    have hb0 : μ[(B n).indicator (ξ n) | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_indicator ((hξ2 n).integrable one_le_two) (hB n), hξ0 n]
        with ω h1 h2
      rw [h1]
      by_cases hω : ω ∈ B n
      · rw [Set.indicator_of_mem hω, h2]
      · rw [Set.indicator_of_notMem hω]
        rfl
    have hic : Integrable (fun ω => ⟪a ω, (B n).indicator (ξ n) ω⟫) μ :=
      GaussianInterval.integrable_inner_of_memLp ha2 hb2
    have hcross : ∫ ω, ⟪a ω, (B n).indicator (ξ n) ω⟫ ∂μ = 0 :=
      Intervention.integral_inner_eq_zero (ℱ.le n) ham (hb2.integrable one_le_two) hic hb0
    have hpt (ω : Ω) : ‖cutSum γ A N B ξ (n + 1) ω‖ ^ 2 =
        ‖a ω‖ ^ 2 + 2 * √(γ (n + 1)) * ⟪a ω, (B n).indicator (ξ n) ω⟫ +
          γ (n + 1) * ‖(B n).indicator (ξ n) ω‖ ^ 2 := by
      rw [cutSum_succ hn, ← han, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hg.le]
      ring
    have ha_le (ω : Ω) : ‖a ω‖ ^ 2 ≤ (1 - κ * γ (n + 1)) * ‖cutSum γ A N B ξ n ω‖ ^ 2 := by
      have hr0 : 0 ≤ γ n / γ (n + 1) := div_nonneg hgn.le hg.le
      rw [han, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr0]
      calc γ n / γ (n + 1) * ‖(1 - γ (n + 1) • A) (cutSum γ A N B ξ n ω)‖ ^ 2
          ≤ γ n / γ (n + 1) * (‖1 - γ (n + 1) • A‖ * ‖cutSum γ A N B ξ n ω‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
              ((1 - γ (n + 1) • A).le_opNorm _) 2) hr0
        _ = γ n / γ (n + 1) * ‖1 - γ (n + 1) • A‖ ^ 2 * ‖cutSum γ A N B ξ n ω‖ ^ 2 := by ring
        _ ≤ (1 - κ * γ (n + 1)) * ‖cutSum γ A N B ξ n ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hS.ratio_mul_norm_sq_le hn) (sq_nonneg _)
    have hb_int : ∫ ω, ‖(B n).indicator (ξ n) ω‖ ^ 2 ∂μ = ∫ ω in B n, ‖ξ n ω‖ ^ 2 ∂μ := by
      have e : (fun ω => ‖(B n).indicator (ξ n) ω‖ ^ 2) =
          (B n).indicator fun ω => ‖ξ n ω‖ ^ 2 := by
        funext ω
        by_cases hω : ω ∈ B n
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero,
            zero_pow two_ne_zero]
      rw [e, integral_indicator hBm]
    have hia : Integrable (fun ω => ‖a ω‖ ^ 2) μ := ha2.norm.integrable_sq
    have hib : Integrable (fun ω => ‖(B n).indicator (ξ n) ω‖ ^ 2) μ := hb2.norm.integrable_sq
    have hmem : MemLp (cutSum γ A N B ξ (n + 1)) 2 μ := by
      have hfun : cutSum γ A N B ξ (n + 1) =
          fun ω => a ω + √(γ (n + 1)) • (B n).indicator (ξ n) ω :=
        funext fun ω => by rw [cutSum_succ hn, han]
      rw [hfun]
      exact ha2.add (hb2.const_smul _)
    refine ⟨hmem, ?_⟩
    have e1 : ∫ ω, (‖a ω‖ ^ 2 + 2 * √(γ (n + 1)) * ⟪a ω, (B n).indicator (ξ n) ω⟫ +
        γ (n + 1) * ‖(B n).indicator (ξ n) ω‖ ^ 2) ∂μ =
        ∫ ω, (‖a ω‖ ^ 2 + 2 * √(γ (n + 1)) * ⟪a ω, (B n).indicator (ξ n) ω⟫) ∂μ +
          ∫ ω, γ (n + 1) * ‖(B n).indicator (ξ n) ω‖ ^ 2 ∂μ :=
      integral_add (hia.add (hic.const_mul _)) (hib.const_mul _)
    have e2 : ∫ ω, (‖a ω‖ ^ 2 + 2 * √(γ (n + 1)) * ⟪a ω, (B n).indicator (ξ n) ω⟫) ∂μ =
        ∫ ω, ‖a ω‖ ^ 2 ∂μ + ∫ ω, 2 * √(γ (n + 1)) * ⟪a ω, (B n).indicator (ξ n) ω⟫ ∂μ :=
      integral_add hia (hic.const_mul _)
    have hint : ∫ ω, ‖cutSum γ A N B ξ (n + 1) ω‖ ^ 2 ∂μ =
        ∫ ω, ‖a ω‖ ^ 2 ∂μ + γ (n + 1) * ∫ ω in B n, ‖ξ n ω‖ ^ 2 ∂μ := by
      rw [integral_congr_ae (.of_forall hpt), e1, e2, integral_const_mul, integral_const_mul,
        hcross, mul_zero, add_zero, hb_int]
    have h1 : ∫ ω, ‖a ω‖ ^ 2 ∂μ ≤
        (1 - κ * γ (n + 1)) * ∫ ω, ‖cutSum γ A N B ξ n ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hia (ih2.norm.integrable_sq.const_mul _) ha_le
    have h2 := hS.rate_mul_le_one hn
    have h3 : (1 - κ * γ (n + 1)) * ∫ ω, ‖cutSum γ A N B ξ n ω‖ ^ 2 ∂μ ≤
        (1 - κ * γ (n + 1)) * (M / κ) := mul_le_mul_of_nonneg_left ihle (by linarith)
    have h4 : γ (n + 1) * ∫ ω in B n, ‖ξ n ω‖ ^ 2 ∂μ ≤ γ (n + 1) * M :=
      mul_le_mul_of_nonneg_left (hM n) hg.le
    have e5 : (1 - κ * γ (n + 1)) * (M / κ) + γ (n + 1) * M = M / κ := by
      field_simp
      ring
    rw [hint]
    linarith










theorem exists_dominating_of_littleO [IsFiniteMeasure μ] {Y r G : ℕ → Ω → H}
    {ε d w : ℕ → Ω → ℝ} {E : Set Ω} {M₂ : ℝ} (hS : StepContraction γ A c κ K N)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - γ (n + 1) • A) (Y n ω) + γ (n + 1) • (ξ n ω + (r n ω + G n ω)))
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (hM : ∀ k, ∫ ω in B k, ‖ξ k ω‖ ^ 2 ∂μ ≤ M₂) (hEm : MeasurableSet E)
    (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n ω‖ ≤ M * |w n ω|)
    (hd0 : ∀ n ω, 0 ≤ d n ω)
    (hdw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ n))⁻¹ * d n ω ≤ M * |w n ω|)
    (hε : ∀ n, AEStronglyMeasurable (ε n) μ)
    (hε0 : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun n => ε n ω) atTop (𝓝 0))
    (hG : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ n in atTop, ‖G n ω‖ ≤ |ε n ω| * (‖Y n ω‖ + d n ω)) :
    ∃ W : ℕ → Ω → ℝ, (∀ n, Integrable (W n) μ) ∧
      Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, (√(γ (n + 1)))⁻¹ * ‖G n ω‖ ≤ M * |W n ω| := by
  have hκ := hS.rate_pos
  have hZ2 := memLp_cutSum_and_integral_norm_sq_le (μ := μ) hS hξ hξ2 hξ0 hB hM
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → Ω → ℝ,
      f = fun n => E.indicator fun ω => min 1 |ε n ω| := ⟨_, rfl⟩
  have hfn (n : ℕ) : f n = E.indicator fun ω => min 1 |ε n ω| := by rw [hfdef]
  have hfE (n : ℕ) {ω : Ω} (hω : ω ∈ E) : f n ω = min 1 |ε n ω| := by
    rw [hfn, Set.indicator_of_mem hω]
  have hf0 (n : ℕ) (ω : Ω) : 0 ≤ f n ω := by
    rw [hfn]
    exact Set.indicator_nonneg (fun ω _ => le_min zero_le_one (abs_nonneg _)) ω
  have hf1 (n : ℕ) (ω : Ω) : f n ω ≤ 1 := by
    by_cases hω : ω ∈ E
    · rw [hfE n hω]
      exact min_le_left _ _
    · rw [hfn, Set.indicator_of_notMem hω]
      exact zero_le_one
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    rw [hfn]
    exact ((continuous_const.min continuous_abs).comp_aestronglyMeasurable (hε n)).indicator hEm
  have hflim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    filter_upwards [hε0] with ω h
    by_cases hω : ω ∈ E
    · have h1 := (tendsto_const_nhds (x := (1 : ℝ))).min (h hω).abs
      rw [abs_zero, min_eq_right zero_le_one] at h1
      exact h1.congr fun n => (hfE n hω).symm
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [hfn, Set.indicator_of_notMem hω]
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → Ω → ℝ,
      V = fun n ω => |w n ω| + f n ω * ‖cutSum γ A N B ξ n ω‖ := ⟨_, rfl⟩
  have hVn (n : ℕ) (ω : Ω) : V n ω = |w n ω| + f n ω * ‖cutSum γ A N B ξ n ω‖ := by
    rw [hVdef]
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω := by
    rw [hVn]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (hf0 n ω) (norm_nonneg _))
  have hZi (n : ℕ) : Integrable (fun ω => ‖cutSum γ A N B ξ n ω‖) μ :=
    (hZ2 n).1.norm.integrable one_le_two
  have hfZi (n : ℕ) : Integrable (fun ω => f n ω * ‖cutSum γ A N B ξ n ω‖) μ := by
    refine Integrable.mono' (hZi n) ((hfm n).mul (hZi n).aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 n ω) (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf1 n ω)
  have hVi (n : ℕ) : Integrable (V n) μ := by
    rw [hVdef]
    exact (hw n).abs.add (hfZi n)
  have hVint : Tendsto (fun n => ∫ ω, V n ω ∂μ) atTop (𝓝 0) := by
    have h1 := tendsto_integral_mul_of_integral_sq_le (μ := μ) hfm hf0 hf1 hflim
      (fun n => (hZ2 n).1.norm) (fun n ω => norm_nonneg _) (fun n => (hZ2 n).2)
    have h2 := hw0.add h1
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    rw [← integral_add (hw n).abs (hfZi n)]
    exact integral_congr_ae (.of_forall fun ω => (hVn n ω).symm)
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → Ω → ℝ,
      s = fun n ω => stepRec γ (κ / 2) N 1 (fun k => V k ω) n := ⟨_, rfl⟩
  have hsn (n : ℕ) (ω : Ω) : s n ω = stepRec γ (κ / 2) N 1 (fun k => V k ω) n := by rw [hsdef]
  have hspos (n : ℕ) (ω : Ω) : 0 < s n ω := by
    rw [hsn]
    exact hS.stepRec_half_pos (fun k => hV0 k ω) n
  have hssucc (n : ℕ) (hn : N ≤ n) (ω : Ω) :
      s (n + 1) ω = (1 - κ / 2 * γ (n + 1)) * s n ω + γ (n + 1) * V n ω := by
    rw [hsn, hsn, stepRec_succ hn]
  have hsle (n : ℕ) (hn : n ≤ N) (ω : Ω) : s n ω = 1 := by rw [hsn, stepRec_of_le hn]
  have hsi (n : ℕ) : Integrable (s n) μ := by
    induction n with
    | zero =>
      exact (integrable_const (1 : ℝ)).congr
        (.of_forall fun ω => (hsle 0 (Nat.zero_le _) ω).symm)
    | succ n ih =>
      by_cases hn : N ≤ n
      · exact ((ih.const_mul _).add ((hVi n).const_mul _)).congr
          (.of_forall fun ω => (hssucc n hn ω).symm)
      · exact (integrable_const (1 : ℝ)).congr
          (.of_forall fun ω => (hsle (n + 1) (by omega) ω).symm)
  have hsint : Tendsto (fun n => ∫ ω, s n ω ∂μ) atTop (𝓝 0) := by
    refine hS.half.tendsto_zero_of_le (x := fun n => ∫ ω, s n ω ∂μ)
      (e := fun n => ∫ ω, V n ω ∂μ) (fun n => integral_nonneg fun ω => (hspos n ω).le) hVint
      fun n hn => le_of_eq ?_
    rw [integral_congr_ae (.of_forall (hssucc n hn)),
      integral_add ((hsi n).const_mul _) ((hVi n).const_mul _), integral_const_mul,
      integral_const_mul]
  refine ⟨fun n ω => V n ω + s n ω, fun n => (hVi n).add (hsi n), ?_, ?_⟩
  · have h := hVint.add hsint
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [← integral_add (hVi n) (hsi n)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (abs_of_nonneg (add_nonneg (hV0 n ω) (hspos n ω).le)).symm
  · filter_upwards [hEB, hrw, hdw, hε0, hG] with ω h1 h2 h3 h4 h5 hωE
    obtain ⟨Mr, hMr⟩ := h2 hωE
    obtain ⟨Md, hMd⟩ := h3 hωE
    have h6 : ∀ᶠ n in atTop, |ε n ω| < min (κ / 4) 1 := by
      have h7 := (h4 hωE).abs
      rw [abs_zero] at h7
      exact (tendsto_order.1 h7).2 _ (lt_min (div_pos hκ (by norm_num)) one_pos)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((h1 hωE).and ((h5 hωE).and (h6.and (eventually_ge_atTop N))))
    have hNN₁ : N ≤ N₁ := (hN₁ N₁ le_rfl).2.2.2
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = max (max Mr Md) 1 := ⟨_, rfl⟩
    have hM₀1 : 1 ≤ M₀ := by
      rw [hM₀]
      exact le_max_right _ _
    have hMrM : Mr ≤ M₀ := by
      rw [hM₀]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hMdM : Md ≤ M₀ := by
      rw [hM₀]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hwV (n : ℕ) : |w n ω| ≤ V n ω := by
      rw [hVn]
      exact le_add_of_nonneg_right (mul_nonneg (hf0 n ω) (norm_nonneg _))
    have hMwV (n : ℕ) {Mx : ℝ} (hMx : Mx ≤ M₀) : Mx * |w n ω| ≤ M₀ * V n ω :=
      (mul_le_mul_of_nonneg_right hMx (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hwV n) (by linarith))
    have hrecω (n : ℕ) (hn : N₁ ≤ n) : Y (n + 1) ω = (1 - γ (n + 1) • A) (Y n ω) +
        γ (n + 1) • ((B n).indicator (ξ n) ω + (r n ω + G n ω)) := by
      rw [Set.indicator_of_mem (hN₁ n hn).1]
      exact hrec n ω
    have hZω (n : ℕ) (hn : N₁ ≤ n) :
        |ε n ω| * ‖∑ k ∈ range n, rowOp γ A N n k ((B k).indicator (ξ k) ω)‖ ≤
          M₀ * V n ω := by
      have h8 := (hN₁ n hn).2.2.1
      have h9 : f n ω = |ε n ω| := by
        rw [hfE n hωE]
        exact min_eq_right (h8.le.trans (min_le_right _ _))
      have h10 : |ε n ω| * ‖cutSum γ A N B ξ n ω‖ ≤ V n ω := by
        rw [hVn, h9]
        exact le_add_of_nonneg_left (abs_nonneg _)
      exact h10.trans (le_mul_of_one_le_left (hV0 n ω) hM₀1)
    obtain ⟨M', hM'⟩ := hS.exists_inv_sqrt_mul_norm_le (y := fun n => Y n ω)
      (ξ := fun k => (B k).indicator (ξ k) ω) (r := fun n => r n ω) (G := fun n => G n ω)
      (ε := fun n => ε n ω) (d := fun n => d n ω) (ζ := fun n => V n ω) (M := M₀) hNN₁
      (fun n => hV0 n ω) (fun n => hd0 n ω) hrecω
      (fun n hn => (hMr n (hNN₁.trans hn)).trans (hMwV n hMrM))
      (fun n hn => (hMd n (hNN₁.trans hn)).trans (hMwV n hMdM)) hZω
      (fun n hn => ((hN₁ n hn).2.2.1.le).trans (min_le_left _ _))
      (fun n hn => ((hN₁ n hn).2.2.1.le).trans (min_le_right _ _))
      (fun n hn => (hN₁ n hn).2.1)
    have hM'2 (n : ℕ) (hn : N₁ ≤ n) :
        (√(γ (n + 1)))⁻¹ * ‖G n ω‖ ≤ M' * (V n ω + s n ω) := by
      rw [hsn]
      exact hM' n hn
    obtain ⟨M'', hM''⟩ := exists_forall_le_mul_of_forall_ge
      (a := fun n => (√(γ (n + 1)))⁻¹ * ‖G n ω‖) (b := fun n => V n ω + s n ω)
      (fun n => add_pos_of_nonneg_of_pos (hV0 n ω) (hspos n ω)) hM'2
    refine ⟨M'', fun n => ?_⟩
    rw [abs_of_nonneg (add_nonneg (hV0 n ω) (hspos n ω).le)]
    exact hM'' n









theorem exists_dominating_of_littleO_of_partial_sums [IsFiniteMeasure μ] {Y r q G : ℕ → Ω → H}
    {ε w w' : ℕ → Ω → ℝ} {E : Set Ω} {M₂ : ℝ} (hS : StepContraction γ A c κ K N)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - γ (n + 1) • A) (Y n ω) + γ (n + 1) • (ξ n ω + ((r n ω + G n ω) + q n ω)))
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (hM : ∀ k, ∫ ω in B k, ‖ξ k ω‖ ^ 2 ∂μ ≤ M₂) (hEm : MeasurableSet E)
    (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n ω‖ ≤ M * |w n ω|)
    (hw' : ∀ n, Integrable (w' n) μ) (hw'0 : Tendsto (fun n => ∫ ω, |w' n ω| ∂μ) atTop (𝓝 0))
    (hqw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n →
      √(γ n) * ‖∑ k ∈ range n, q k ω‖ ≤ M * |w' n ω|)
    (hε : ∀ n, AEStronglyMeasurable (ε n) μ)
    (hε0 : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun n => ε n ω) atTop (𝓝 0))
    (hG : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ n in atTop, ‖G n ω‖ ≤ |ε n ω| * ‖Y n ω‖) :
    ∃ W : ℕ → Ω → ℝ, (∀ n, Integrable (W n) μ) ∧
      Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, (√(γ (n + 1)))⁻¹ * ‖G n ω‖ ≤ M * |W n ω| := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Ω → H, S = fun n ω => ∑ k ∈ range n, q k ω := ⟨_, rfl⟩
  have hSn (n : ℕ) (ω : Ω) : S n ω = ∑ k ∈ range n, q k ω := by rw [hSdef]
  have hK := hS.bound_nonneg
  have hKA : 0 ≤ 2 * (K + ‖A‖) := mul_nonneg zero_le_two (add_nonneg hK (norm_nonneg A))
  have hsum0 : Tendsto (fun n => ∫ ω, |(|w n ω| + |w' n ω|)| ∂μ) atTop (𝓝 0) := by
    have h := hw0.add hw'0
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [← integral_add (hw n).abs (hw' n).abs]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
  have hdom : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n →
      (√(γ (n + 1)))⁻¹ *
        ‖r n ω + ((γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω))‖ ≤
          M * |(|w n ω| + |w' n ω|)| := by
    filter_upwards [hrw, hqw] with ω h1 h2 hωE
    obtain ⟨M₁, hM₁⟩ := h1 hωE
    obtain ⟨M₃, hM₃⟩ := h2 hωE
    refine ⟨max |M₁| (2 * (K + ‖A‖) * |M₃|), fun n hn => ?_⟩
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (w n ω)) (abs_nonneg (w' n ω)))]
    have h3 : (√(γ (n + 1)))⁻¹ * ‖(γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω)‖ ≤
        2 * (K + ‖A‖) * |M₃| * |w' n ω| := by
      refine (hS.inv_sqrt_mul_norm_le hn (S n ω)).trans ?_
      rw [mul_assoc (2 * (K + ‖A‖))]
      refine mul_le_mul_of_nonneg_left ?_ hKA
      rw [hSn]
      exact (hM₃ n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    have e1 : |M₁| * |w n ω| ≤ max |M₁| (2 * (K + ‖A‖) * |M₃|) * |w n ω| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have e2 : 2 * (K + ‖A‖) * |M₃| * |w' n ω| ≤
        max |M₁| (2 * (K + ‖A‖) * |M₃|) * |w' n ω| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    calc (√(γ (n + 1)))⁻¹ *
          ‖r n ω + ((γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω))‖
        ≤ (√(γ (n + 1)))⁻¹ * ‖r n ω‖ +
            (√(γ (n + 1)))⁻¹ * ‖(γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω)‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ ≤ |M₁| * |w n ω| + 2 * (K + ‖A‖) * |M₃| * |w' n ω| :=
          add_le_add ((hM₁ n hn).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))) h3
      _ ≤ max |M₁| (2 * (K + ‖A‖) * |M₃|) * (|w n ω| + |w' n ω|) :=
          (add_le_add e1 e2).trans (le_of_eq (mul_add _ _ _).symm)
  have hdw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n →
      (√(γ n))⁻¹ * (|γ n| * ‖S n ω‖) ≤ M * |(|w n ω| + |w' n ω|)| := by
    filter_upwards [hqw] with ω h2 hωE
    obtain ⟨M₃, hM₃⟩ := h2 hωE
    refine ⟨|M₃|, fun n hn => ?_⟩
    have hgn := hS.pos_of_le hn
    have h3 := hM₃ n hn
    rw [← hSn] at h3
    rw [abs_of_pos hgn, ← mul_assoc, inv_sqrt_mul_self hgn,
      abs_of_nonneg (add_nonneg (abs_nonneg (w n ω)) (abs_nonneg (w' n ω)))]
    calc √(γ n) * ‖S n ω‖ ≤ M₃ * |w' n ω| := h3
      _ ≤ |M₃| * |w' n ω| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ ≤ |M₃| * (|w n ω| + |w' n ω|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have hG' : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ n in atTop,
      ‖G n ω‖ ≤ |ε n ω| * (‖Y n ω - γ n • S n ω‖ + |γ n| * ‖S n ω‖) := by
    filter_upwards [hG] with ω h hωE
    filter_upwards [h hωE] with n hn
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc ‖Y n ω‖ = ‖Y n ω - γ n • S n ω + γ n • S n ω‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y n ω - γ n • S n ω‖ + ‖γ n • S n ω‖ := norm_add_le _ _
      _ = ‖Y n ω - γ n • S n ω‖ + |γ n| * ‖S n ω‖ := by rw [norm_smul, Real.norm_eq_abs]
  exact exists_dominating_of_littleO (μ := μ) (ℱ := ℱ) (Y := fun n ω => Y n ω - γ n • S n ω)
    (r := fun n ω => r n ω + ((γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω))) (G := G)
    (ε := ε) (d := fun n ω => |γ n| * ‖S n ω‖) (w := fun n ω => |w n ω| + |w' n ω|) hS
    (fun n ω => by
      have h := sub_smul_sum_succ_eq_of_steps (y := fun i => Y i ω) (ξ := fun i => ξ i ω)
        (r := fun i => r i ω + G i ω) (q := fun i => q i ω) (hS.pos n).ne' (hrec n ω)
      rw [hSn, hSn]
      refine h.trans ?_
      rw [add_right_comm (r n ω)])
    hξ hξ2 hξ0 hB hM hEm hEB (fun n => (hw n).abs.add (hw' n).abs) hsum0 hdom
    (fun n ω => mul_nonneg (abs_nonneg _) (norm_nonneg _)) hdw hε hε0 hG'

end CutSum

end CovarianceLoss.ExternalLimit
