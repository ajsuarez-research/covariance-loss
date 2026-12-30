import CovarianceLoss.ExternalLimit.GeneralRows
import CovarianceLoss.ExternalLimit.EventSlutsky
import CovarianceLoss.ExternalLimit.MomentArray
import CovarianceLoss.ExternalLimit.SecondCovariance



























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}






theorem tendsto_setIntegral_cexp_scaled_of_tendsto_martingale [IsFiniteMeasure μ] {γ : ℕ → ℝ}
    {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ} {Y ξ r : ℕ → Ω → H} {E : Set Ω} {w : ℕ → Ω → ℝ} {ℓ : ℂ}
    (hS : StepContraction γ A c κ K N)
    (hrec : ∀ n ω, Y (n + 1) ω = (1 - γ (n + 1) • A) (Y n ω) + γ (n + 1) • (ξ n ω + r n ω))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hEm : MeasurableSet E) (hw : ∀ n, Integrable (w n) μ)
    (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n ω‖ ≤ M * |w n ω|)
    (u : H) (t : ℝ)
    (hmart : Tendsto (fun n : ℕ => ∫ ω in E, Complex.exp
      ((t * ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Ω → ℝ,
      Z = fun n ω => ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k ω⟫ := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Ω → ℝ,
      R = fun (n : ℕ) ω => (√(γ n))⁻¹ * ⟪u, Y n ω⟫ - Z n ω := ⟨_, rfl⟩
  have hZn (n : ℕ) (ω : Ω) : Z n ω = ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k ω⟫ := by
    rw [hZdef]
  have hRn (n : ℕ) (ω : Ω) : R n ω = (√(γ n))⁻¹ * ⟪u, Y n ω⟫ - Z n ω := by rw [hRdef]
  have hZm (n : ℕ) : AEStronglyMeasurable (Z n) μ := by
    rw [hZdef]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => aestronglyMeasurable_const.inner (hξ k)
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    rw [hRdef]
    exact ((aestronglyMeasurable_const.inner (hY n)).const_mul _).sub (hZm n)
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Ω → ℝ,
      W = fun n ω => stepRec γ κ N 1 (fun k => |w k ω|) n := ⟨_, rfl⟩
  have hWn (n : ℕ) (ω : Ω) : W n ω = stepRec γ κ N 1 (fun k => |w k ω|) n := by rw [hWdef]
  have hW0 (n : ℕ) (ω : Ω) : 0 ≤ W n ω := by
    rw [hWn]
    exact stepRec_nonneg hS zero_le_one (fun k => abs_nonneg _) n
  have hWsucc (n : ℕ) (hn : N ≤ n) (ω : Ω) :
      W (n + 1) ω = (1 - κ * γ (n + 1)) * W n ω + γ (n + 1) * |w n ω| := by
    rw [hWn, hWn, stepRec_succ hn]
  have hWle (n : ℕ) (hn : n ≤ N) (ω : Ω) : W n ω = 1 := by rw [hWn, stepRec_of_le hn]
  have hWi (n : ℕ) : Integrable (W n) μ := by
    induction n with
    | zero =>
      exact (integrable_const (1 : ℝ)).congr
        (.of_forall fun ω => (hWle 0 (Nat.zero_le _) ω).symm)
    | succ n ih =>
      by_cases hn : N ≤ n
      · exact ((ih.const_mul _).add ((hw n).abs.const_mul _)).congr
          (.of_forall fun ω => (hWsucc n hn ω).symm)
      · exact (integrable_const (1 : ℝ)).congr
          (.of_forall fun ω => (hWle (n + 1) (by omega) ω).symm)
  have hWint : Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) := by
    have e (n : ℕ) : ∫ ω, |W n ω| ∂μ = ∫ ω, W n ω ∂μ :=
      integral_congr_ae (.of_forall fun ω => abs_of_nonneg (hW0 n ω))
    simp only [e]
    refine hS.tendsto_zero_of_le (x := fun n => ∫ ω, W n ω ∂μ) (e := fun n => ∫ ω, |w n ω| ∂μ)
      (fun n => integral_nonneg (hW0 n)) hw0 fun n hn => le_of_eq ?_
    rw [integral_congr_ae (.of_forall (hWsucc n hn)),
      integral_add ((hWi n).const_mul _) ((hw n).abs.const_mul _), integral_const_mul,
      integral_const_mul]
  have hR0 : TendstoInMeasure (μ.restrict E) R atTop 0 := by
    refine tendstoInMeasure_restrict_of_abs_le_mul hEm hRm hWi hWint ?_
    filter_upwards [hrw] with ω h4 hωE
    obtain ⟨M, hM⟩ := h4 hωE
    refine ⟨‖u‖ * max M ‖(√(γ N))⁻¹ • Y N ω‖, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h9 := hS.abs_scaled_inner_sub_sum_le u (y := fun i => Y i ω) (ξ := fun i => ξ i ω)
      (r := fun i => r i ω) (ζ := fun k => |w k ω|) (M := max M ‖(√(γ N))⁻¹ • Y N ω‖)
      (fun i => hrec i ω) (le_max_right _ _)
      (fun i hi => (hM i hi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hn
    rw [hRn, hZn, abs_of_nonneg (hW0 n ω), hWn]
    exact h9.trans (le_of_eq (mul_assoc _ _ _).symm)
  have hlim := tendsto_setIntegral_cexp_add_of_tendstoInMeasure (t := t) hZm hRm hR0 (by
    rw [hZdef]
    exact hmart)
  refine hlim.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change Complex.exp ((t * (Z n ω + R n ω) : ℝ) * Complex.I) =
    Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω⟫) : ℝ) * Complex.I)
  rw [hRn, add_sub_cancel]







theorem tendsto_setIntegral_cexp_scaled_of_second_remainder [IsFiniteMeasure μ] {γ : ℕ → ℝ}
    {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ} {Y ξ r q : ℕ → Ω → H} {E : Set Ω} {w w' : ℕ → Ω → ℝ}
    {ℓ : ℂ} (hS : StepContraction γ A c κ K N)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - γ (n + 1) • A) (Y n ω) + γ (n + 1) • (ξ n ω + (r n ω + q n ω)))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hq : ∀ k, AEStronglyMeasurable (q k) μ) (hEm : MeasurableSet E)
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n ω‖ ≤ M * |w n ω|)
    (hw' : ∀ n, Integrable (w' n) μ) (hw'0 : Tendsto (fun n => ∫ ω, |w' n ω| ∂μ) atTop (𝓝 0))
    (hqw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n →
      √(γ n) * ‖∑ k ∈ range n, q k ω‖ ≤ M * |w' n ω|) (u : H) (t : ℝ)
    (hmart : Tendsto (fun n : ℕ => ∫ ω in E, Complex.exp
      ((t * ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ) := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Ω → H, S = fun n ω => ∑ k ∈ range n, q k ω := ⟨_, rfl⟩
  have hSn (n : ℕ) (ω : Ω) : S n ω = ∑ k ∈ range n, q k ω := by rw [hSdef]
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) μ := by
    rw [hSdef]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => hq k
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
    obtain ⟨M₂, hM₂⟩ := h2 hωE
    refine ⟨max |M₁| (2 * (K + ‖A‖) * |M₂|), fun n hn => ?_⟩
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (w n ω)) (abs_nonneg (w' n ω)))]
    have h3 : (√(γ (n + 1)))⁻¹ * ‖(γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω)‖ ≤
        2 * (K + ‖A‖) * |M₂| * |w' n ω| := by
      refine (hS.inv_sqrt_mul_norm_le hn (S n ω)).trans ?_
      rw [mul_assoc (2 * (K + ‖A‖))]
      refine mul_le_mul_of_nonneg_left ?_ hKA
      rw [hSn]
      exact (hM₂ n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    calc (√(γ (n + 1)))⁻¹ *
          ‖r n ω + ((γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω))‖
        ≤ (√(γ (n + 1)))⁻¹ * ‖r n ω‖ +
            (√(γ (n + 1)))⁻¹ * ‖(γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω)‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ ≤ |M₁| * |w n ω| + 2 * (K + ‖A‖) * |M₂| * |w' n ω| :=
          add_le_add ((hM₁ n hn).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))) h3
      _ ≤ max |M₁| (2 * (K + ‖A‖) * |M₂|) * (|w n ω| + |w' n ω|) := by
          have e1 : |M₁| * |w n ω| ≤ max |M₁| (2 * (K + ‖A‖) * |M₂|) * |w n ω| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
          have e2 : 2 * (K + ‖A‖) * |M₂| * |w' n ω| ≤
              max |M₁| (2 * (K + ‖A‖) * |M₂|) * |w' n ω| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
          exact (add_le_add e1 e2).trans (le_of_eq (mul_add _ _ _).symm)
  have hA := tendsto_setIntegral_cexp_scaled_of_tendsto_martingale (μ := μ)
    (Y := fun n ω => Y n ω - γ n • S n ω) (ξ := ξ)
    (r := fun n ω => r n ω + ((γ n / γ (n + 1) - 1) • S n ω - γ n • A (S n ω)))
    (w := fun n ω => |w n ω| + |w' n ω|) hS
    (fun n ω => by
      simp only [hSn]
      exact sub_smul_sum_succ_eq_of_steps (y := fun i => Y i ω) (ξ := fun i => ξ i ω)
        (r := fun i => r i ω) (q := fun i => q i ω) (hS.pos n).ne' (hrec n ω))
    (fun n => (hY n).sub ((hSm n).const_smul _)) hξ hEm
    (fun n => (hw n).abs.add (hw' n).abs) hsum0 hdom u t hmart
  have hZm (n : ℕ) : AEStronglyMeasurable
      (fun ω => (√(γ n))⁻¹ * ⟪u, Y n ω - γ n • S n ω⟫) μ :=
    (aestronglyMeasurable_const.inner ((hY n).sub ((hSm n).const_smul _))).const_mul _
  have hRm (n : ℕ) : AEStronglyMeasurable
      (fun ω => (√(γ n))⁻¹ * ⟪u, γ n • S n ω⟫) μ :=
    (aestronglyMeasurable_const.inner ((hSm n).const_smul _)).const_mul _
  have hR0 : TendstoInMeasure (μ.restrict E)
      (fun (n : ℕ) ω => (√(γ n))⁻¹ * ⟪u, γ n • S n ω⟫) atTop 0 := by
    refine tendstoInMeasure_restrict_of_abs_le_mul hEm hRm hw' hw'0 ?_
    filter_upwards [hqw] with ω h2 hωE
    obtain ⟨M₂, hM₂⟩ := h2 hωE
    refine ⟨‖u‖ * M₂, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have e4 : (√(γ n))⁻¹ * ⟪u, γ n • S n ω⟫ = √(γ n) * ⟪u, S n ω⟫ := by
      rw [real_inner_smul_right, ← mul_assoc, inv_sqrt_mul_self (hS.pos_of_le hn)]
    rw [e4, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(γ n) * |⟪u, S n ω⟫|
        ≤ √(γ n) * (‖u‖ * ‖S n ω‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.sqrt_nonneg _)
      _ = ‖u‖ * (√(γ n) * ‖S n ω‖) := by ring
      _ ≤ ‖u‖ * (M₂ * |w' n ω|) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [hSn]
          exact hM₂ n hn
      _ = _ := by ring
  have hlim := tendsto_setIntegral_cexp_add_of_tendstoInMeasure (t := t) hZm hRm hR0 hA
  refine hlim.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω - γ n • S n ω⟫ +
    (√(γ n))⁻¹ * ⟪u, γ n • S n ω⟫) : ℝ) * Complex.I) =
      Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω⟫) : ℝ) * Complex.I)
  rw [← mul_add, ← inner_add_right, sub_add_cancel]

variable {ℱ : Filtration ℕ m₀}










theorem tendsto_setIntegral_cexp_scaled_of_moment_of_partial_sums [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {A V Γ : H →L[ℝ] H} {c κ K : ℝ} {N K' : ℕ} {Y ξ r q : ℕ → Ω → H}
    {G₁ G₂ : ℕ → Ω → H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω} {τ : ℝ} {M : ℝ≥0}
    {w w' : ℕ → Ω → ℝ} (hS : StepContraction γ A c κ K N)
    (hV : A * V + V * star A - c • V = Γ)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - γ (n + 1) • A) (Y n ω) + γ (n + 1) • (ξ n ω + (r n ω + q n ω)))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 μ) (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hq : ∀ k, AEStronglyMeasurable (q k) μ) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (hτ : 0 < τ) (hM : ∀ k, ∫⁻ ω in B k, ‖ξ k ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hQ : ∀ k x, μ[fun ω => ⟪x, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => ⟪x, (Γ + G₁ k ω + G₂ k ω) x⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hG₁ : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun k => G₁ k ω) atTop (𝓝 0))
    (hΓ : ∀ x, 0 ≤ ⟪x, Γ x⟫) (hG₂ : ∀ k, AEStronglyMeasurable (G₂ k) μ)
    (hΞi : ∀ k ≥ K', IntegrableOn (fun ω => ∑ j ∈ Icc 1 k, G₂ j ω) E μ)
    (hΞ0 : Tendsto (fun k : ℕ => γ k * ∫ ω in E, ‖∑ j ∈ Icc 1 k, G₂ j ω‖ ∂μ) atTop (𝓝 0))
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n ω‖ ≤ M * |w n ω|)
    (hw' : ∀ n, Integrable (w' n) μ) (hw'0 : Tendsto (fun n => ∫ ω, |w' n ω| ∂μ) atTop (𝓝 0))
    (hqw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, N ≤ n →
      √(γ n) * ‖∑ k ∈ range n, q k ω‖ ≤ M * |w' n ω|) (u : H) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * ((√(γ n))⁻¹ * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * ⟪u, V u⟫)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  have hv : 0 ≤ ⟪u, V u⟫ :=
    ge_of_tendsto' (hS.tendsto_sum_inner_star_rowOp hV (G := fun _ => Γ) tendsto_const_nhds u)
      fun n => sum_nonneg fun k _ => hΓ _
  have hβ0 (n : ℕ) : 0 ≤ rowBound γ κ N n * ‖u‖ :=
    mul_nonneg (rowBound_nonneg _ _ _ _) (norm_nonneg _)
  have hcβ (n : ℕ) (k : ℕ) (_ : k < n) :
      ‖star (rowOp γ A N n k) u‖ ≤ rowBound γ κ N n * ‖u‖ := hS.norm_star_rowOp_apply_le u n k
  have hβ : Tendsto (fun n => rowBound γ κ N n * ‖u‖) atTop (𝓝 0) := by
    have h := hS.tendsto_rowBound.mul_const ‖u‖
    rwa [zero_mul] at h
  have hC := hS.sum_norm_star_rowOp_apply_sq_le u
  refine tendsto_setIntegral_cexp_scaled_of_second_remainder hS hrec hY
    (fun k => ((hξ k).mono (ℱ.le _)).aestronglyMeasurable) hq hEm hw hw0 hrw hw' hw'0 hqw u t ?_
  refine tendsto_setIntegral_cexp_inner_of_moment_on_of_tendstoInMeasure
    (c := fun n k => star (rowOp γ A N n k) u) (Q := fun k ω => Γ + G₁ k ω + G₂ k ω) hξ hξ2 hξ0
    hB hτ hM hQ hE hEB hβ0 hcβ hβ hC hv ?_ t
  have h1 : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n,
      ⟪star (rowOp γ A N n k) u, (Γ + G₁ k ω) (star (rowOp γ A N n k) u)⟫) atTop
      fun _ => ⟪u, V u⟫ := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have e : (fun ω => ⟪star (rowOp γ A N n k) u,
          (Γ + G₁ k ω) (star (rowOp γ A N n k) u)⟫) =
          fun ω => ⟪star (rowOp γ A N n k) u,
            (Γ + G₁ k ω + G₂ k ω) (star (rowOp γ A N n k) u)⟫ -
              ⟪star (rowOp γ A N n k) u, G₂ k ω (star (rowOp γ A N n k) u)⟫ := by
        funext ω
        have e' : (Γ + G₁ k ω + G₂ k ω) (star (rowOp γ A N n k) u) =
            (Γ + G₁ k ω) (star (rowOp γ A N n k) u) + G₂ k ω (star (rowOp γ A N n k) u) := rfl
        rw [e', inner_add_right, add_sub_cancel_right]
      rw [e]
      exact (((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable.congr
        (hQ k (star (rowOp γ A N n k) u))).sub
          (aestronglyMeasurable_const.inner ((hG₂ k).apply_continuousLinearMap _))).restrict
    · rw [ae_restrict_iff' hEm]
      filter_upwards [hG₁] with ω h3 hωE
      refine hS.tendsto_sum_inner_star_rowOp hV ?_ u
      have h4 := (h3 hωE).const_add Γ
      rwa [add_zero] at h4
  have h2 : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n,
      ⟪star (rowOp γ A N n k) u, G₂ k ω (star (rowOp γ A N n k) u)⟫) atTop 0 := by
    refine tendstoInMeasure_sum_inner_of_partial_sums (ν := μ.restrict E) (G := G₂)
      (c := fun n k => star (rowOp γ A N n k) u) (g := fun k : ℕ => |γ k|)
      (C := κ⁻¹ * ‖u‖ ^ 2) (K₀ := 4 * K + 2 * ‖A‖) (K₁ := 2 * ‖u‖ ^ 2) (K := max K' N)
      (fun k => (hG₂ k).restrict) (fun k hk => hΞi k (le_of_max_le_left hk)) ?_
      (fun k => abs_nonneg _) ?_ (by positivity) hcβ hβ hC (fun n k hk hkn => ?_)
      fun n hn => ?_
    · refine hΞ0.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [abs_of_pos (hS.pos_of_le hk)]
    · exact add_nonneg (mul_nonneg (by norm_num) hS.bound_nonneg)
        (mul_nonneg zero_le_two (norm_nonneg _))
    · have hk' : N ≤ k := le_of_max_le_right hk
      rw [abs_of_pos (hS.pos_of_le hk')]
      exact hS.norm_star_rowOp_sub_le u hk' hkn
    · have hn' : N ≤ n := le_of_max_le_right hn
      rw [hS.norm_star_rowOp_last_sq u hn', abs_of_pos (hS.pos_of_le hn')]
      nlinarith [hS.le_two_mul n hn', sq_nonneg ‖u‖]
  refine (tendstoInMeasure_add_zero h1 h2).congr_left fun n => .of_forall fun ω => ?_
  change ∑ k ∈ range n,
      ⟪star (rowOp γ A N n k) u, (Γ + G₁ k ω) (star (rowOp γ A N n k) u)⟫ +
    ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, G₂ k ω (star (rowOp γ A N n k) u)⟫ =
      ∑ k ∈ range n,
        ⟪star (rowOp γ A N n k) u, (Γ + G₁ k ω + G₂ k ω) (star (rowOp γ A N n k) u)⟫
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← inner_add_right]
  rfl

end CovarianceLoss.ExternalLimit
