import CovarianceLoss.ExternalLimit.HarmonicState

























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval LocalizedSampling
  SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Deterministic

 
theorem inv_sub_inv_add_one {s : ℝ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    s⁻¹ - (s + 1)⁻¹ = s⁻¹ * (s + 1)⁻¹ := by
  rw [inv_sub_inv hs hs1, add_sub_cancel_left, one_div, mul_inv]

theorem sqrt_mul_inv_self {s : ℝ} (hs : 0 ≤ s) : √s * s⁻¹ = √(s⁻¹) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · rw [Real.sqrt_inv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, Real.mul_self_sqrt hs.le, mul_inv_cancel₀ hs.ne']

variable {a : ℝ} {A : H →L[ℝ] H}

omit [CompleteSpace H] in



theorem sub_smul_sum_succ_eq (ha : 0 ≤ a) {y ξ r q : ℕ → H}
    (hrec : ∀ n, y (n + 1) =
      (1 - (a + n + 1)⁻¹ • A) (y n) + (a + n + 1)⁻¹ • (ξ n + (r n + q n))) (n : ℕ) :
    y (n + 1) - (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ∑ k ∈ range (n + 1), q k =
      (1 - (a + n + 1)⁻¹ • A) (y n - (a + (n : ℝ))⁻¹ • ∑ k ∈ range n, q k) +
        (a + n + 1)⁻¹ • (ξ n + (r n + (a + (n : ℝ))⁻¹ • (1 - A) (∑ k ∈ range n, q k))) := by
  obtain ⟨S, hS⟩ : ∃ S : H, S = ∑ k ∈ range n, q k := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : ((a + n)⁻¹ - (a + n + 1)⁻¹ - (a + n)⁻¹ * (a + n + 1)⁻¹) • S = 0 := by
    by_cases h0 : a + (n : ℝ) = 0
    · have hn : n = 0 := by
        have h1 : (n : ℝ) = 0 := by linarith
        exact_mod_cast h1
      rw [hS, hn, range_zero, sum_empty, smul_zero]
    · rw [inv_sub_inv_add_one h0 (by linarith), sub_self, zero_smul]
  have e1 (x : H) : (1 - (a + n + 1)⁻¹ • A) x = x - (a + n + 1)⁻¹ • A x := rfl
  have e2 : (1 - A) S = S - A S := rfl
  have e3 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
    push_cast
    ring
  rw [sum_range_succ, ← hS, hrec, e3, e1, e1, e2, map_sub, map_smul]
  have e4 : y n - (a + n + 1)⁻¹ • A (y n) + (a + n + 1)⁻¹ • (ξ n + (r n + q n)) -
      (a + n + 1)⁻¹ • (S + q n) =
      y n - (a + (n : ℝ))⁻¹ • S - (a + n + 1)⁻¹ • (A (y n) - (a + (n : ℝ))⁻¹ • A S) +
        (a + n + 1)⁻¹ • (ξ n + (r n + (a + (n : ℝ))⁻¹ • (S - A S))) +
          ((a + n)⁻¹ - (a + n + 1)⁻¹ - (a + n)⁻¹ * (a + n + 1)⁻¹) • S := by
    module
  rw [e4, key, add_zero]

omit [CompleteSpace H] in


theorem sqrt_mul_norm_inv_smul_le (ha : 0 ≤ a) (A : H →L[ℝ] H) {n : ℕ} (hn : 1 ≤ n) (x : H) :
    √(a + n + 1) * ‖(a + (n : ℝ))⁻¹ • (1 - A) x‖ ≤
      √2 * ‖1 - A‖ * (√((a + (n : ℝ))⁻¹) * ‖x‖) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < a + (n : ℝ) := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √((a + (n : ℝ))⁻¹) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact Real.sqrt_nonneg _
  have hσ2 : (a + (n : ℝ))⁻¹ = σ * σ := by
    rw [hσ, Real.mul_self_sqrt (inv_nonneg.2 hs0.le)]
  have h3 : √(a + n) * σ = 1 := by
    rw [hσ, Real.sqrt_inv]
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 hs0).ne'
  have h1 : √(a + n + 1) ≤ √2 * √(a + n) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), ← hσ, hσ2]
  calc √(a + n + 1) * (σ * σ * ‖(1 - A) x‖)
      ≤ √2 * √(a + n) * (σ * σ * (‖1 - A‖ * ‖x‖)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left ((1 - A).le_opNorm x)
          (mul_nonneg hσ0 hσ0)) (by positivity) (by positivity)
    _ = √2 * ‖1 - A‖ * (σ * ‖x‖) * (√(a + n) * σ) := by ring
    _ = _ := by rw [h3, mul_one]

end Deterministic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}







theorem tendsto_setIntegral_cexp_state_of_tendsto_martingale_of_le [IsFiniteMeasure μ]
    {a ρ : ℝ} {N : ℕ} {A : H →L[ℝ] H} {Y ξ r : ℕ → Ω → H} {E : Set Ω} {w : ℕ → Ω → ℝ} {ℓ : ℂ}
    (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + r n ω))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hEm : MeasurableSet E) (hw : ∀ n, Integrable (w n) μ)
    (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ, √(a + n + 1) * ‖r n ω‖ ≤ M * |w n ω|) (u : H)
    (t : ℝ)
    (hmart : Tendsto (fun n : ℕ => ∫ ω in E, Complex.exp
      ((t * ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Ω → ℝ,
      Z = fun n ω => ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k ω⟫ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁def⟩ : ∃ R₁ : ℕ → Ω → ℝ,
      R₁ = fun (n : ℕ) ω => √(a + n) * ⟪u, stepProd A a N n (Y N ω)⟫ := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Ω → ℝ,
      R = fun (n : ℕ) ω => √(a + n) * ⟪u, Y n ω⟫ - Z n ω := ⟨_, rfl⟩
  have hZn (n : ℕ) (ω : Ω) : Z n ω = ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k ω⟫ := by
    rw [hZdef]
  have hR₁n (n : ℕ) (ω : Ω) : R₁ n ω = √(a + n) * ⟪u, stepProd A a N n (Y N ω)⟫ := by
    rw [hR₁def]
  have hRn (n : ℕ) (ω : Ω) : R n ω = √(a + n) * ⟪u, Y n ω⟫ - Z n ω := by rw [hRdef]
  have hZm (n : ℕ) : AEStronglyMeasurable (Z n) μ := by
    rw [hZdef]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => aestronglyMeasurable_const.inner (hξ k)
  have hR₁m (n : ℕ) : AEStronglyMeasurable (R₁ n) μ := by
    rw [hR₁def]
    exact (aestronglyMeasurable_const.inner
      ((stepProd A a N n).continuous.comp_aestronglyMeasurable (hY N))).const_mul _
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    rw [hRdef]
    exact ((aestronglyMeasurable_const.inner (hY n)).const_mul _).sub (hZm n)
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Ω → ℝ, W = fun (n : ℕ) ω =>
      (n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * |w k ω| := ⟨_, rfl⟩
  have hWn (n : ℕ) (ω : Ω) : W n ω =
      (n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * |w k ω| := by
    rw [hWdef]
  have hW0 (n : ℕ) (ω : Ω) : 0 ≤ W n ω := by
    rw [hWn]
    positivity
  have hWi (n : ℕ) : Integrable (W n) μ := by
    have h : Integrable (fun ω => (n : ℝ) ^ (-(ρ - 1 / 2)) *
        ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * |w k ω|) μ :=
      (integrable_finsetSum _ fun k _ => (hw k).abs.const_mul _).const_mul _
    rwa [hWdef]
  have hWint : Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_weighted_average (s := ρ - 1 / 2) (by linarith) (by linarith) hN hw0
    refine h.congr fun n => ?_
    rw [integral_congr_ae (.of_forall fun ω => abs_of_nonneg (hW0 n ω))]
    simp only [hWn]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hw k).abs.const_mul _]
    simp only [integral_const_mul]
  have h1 : TendstoInMeasure (μ.restrict E) R₁ atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hR₁m n).restrict)
      (.of_forall fun ω => by
        rw [Pi.zero_apply, hR₁def]
        exact tendsto_sqrt_mul_inner_stepProd u (Y N ω) ha hρ hN hc)
  have h2 : TendstoInMeasure (μ.restrict E) (fun n ω => R n ω - R₁ n ω) atTop 0 := by
    refine tendstoInMeasure_restrict_of_abs_le_mul hEm (fun n => (hRm n).sub (hR₁m n)) hWi
      hWint ?_
    filter_upwards [hrw] with ω h4 hωE
    obtain ⟨M, hM⟩ := h4 hωE
    refine ⟨√(a + 1) * ((a + 2) ^ ρ * ‖u‖ * M), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h7 : √(a + n) * ⟪u, Y n ω⟫ = ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k ω⟫ +
        (√(a + n) * ⟪u, stepProd A a N n (Y N ω)⟫ +
          ∑ k ∈ range n, ⟪stateRow a A u N n k, r k ω⟫) :=
      sqrt_mul_inner_eq_sum_stateRow u hN (y := fun i => Y i ω) (ξ := fun i => ξ i ω)
        (r := fun i => r i ω) (fun i => hrec i ω) hn
    have h8 : R n ω - R₁ n ω = ∑ k ∈ range n, ⟪stateRow a A u N n k, r k ω⟫ := by
      rw [hRn, hR₁n, hZn, h7]
      ring
    have h9 := abs_sum_inner_stateRow_le u ha hρ hρ1 hN hc (r := fun k => r k ω)
      (ζ := fun k => |w k ω|) hM (hN.trans hn)
    change |R n ω - R₁ n ω| ≤ _
    rw [h8, abs_of_nonneg (hW0 n ω), hWn]
    refine h9.trans (le_of_eq ?_)
    ring
  have hR0 : TendstoInMeasure (μ.restrict E) R atTop 0 :=
    (tendstoInMeasure_add_zero h1 h2).congr_left fun n =>
      .of_forall fun ω => add_sub_cancel _ _
  have hS := tendsto_setIntegral_cexp_add_of_tendstoInMeasure (t := t) hZm hRm hR0 (by
    rw [hZdef]
    exact hmart)
  refine hS.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change Complex.exp ((t * (Z n ω + R n ω) : ℝ) * Complex.I) =
    Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I)
  rw [hRn, add_sub_cancel]








theorem tendsto_setIntegral_cexp_state_of_second_remainder [IsFiniteMeasure μ] {a ρ : ℝ}
    {N : ℕ} {A : H →L[ℝ] H} {Y ξ r q : ℕ → Ω → H} {E : Set Ω} {w w' : ℕ → Ω → ℝ} {ℓ : ℂ}
    (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + (r n ω + q n ω)))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hq : ∀ k, AEStronglyMeasurable (q k) μ) (hEm : MeasurableSet E)
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ, √(a + n + 1) * ‖r n ω‖ ≤ M * |w n ω|)
    (hw' : ∀ n, Integrable (w' n) μ) (hw'0 : Tendsto (fun n => ∫ ω, |w' n ω| ∂μ) atTop (𝓝 0))
    (hqw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ,
      √((a + (n : ℝ))⁻¹) * ‖∑ k ∈ range n, q k ω‖ ≤ M * |w' n ω|) (u : H) (t : ℝ)
    (hmart : Tendsto (fun n : ℕ => ∫ ω in E, Complex.exp
      ((t * ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop (𝓝 ℓ) := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Ω → H, S = fun n ω => ∑ k ∈ range n, q k ω := ⟨_, rfl⟩
  have hSn (n : ℕ) (ω : Ω) : S n ω = ∑ k ∈ range n, q k ω := by rw [hSdef]
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) μ := by
    rw [hSdef]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => hq k
  have hsum0 : Tendsto (fun n => ∫ ω, |(|w n ω| + |w' n ω|)| ∂μ) atTop (𝓝 0) := by
    have h := hw0.add hw'0
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [← integral_add (hw n).abs (hw' n).abs]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
  have hdom : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ,
      √(a + n + 1) * ‖r n ω + (a + (n : ℝ))⁻¹ • (1 - A) (S n ω)‖ ≤
        M * |(|w n ω| + |w' n ω|)| := by
    filter_upwards [hrw, hqw] with ω h1 h2 hωE
    obtain ⟨M₁, hM₁⟩ := h1 hωE
    obtain ⟨M₂, hM₂⟩ := h2 hωE
    refine ⟨max |M₁| (√2 * ‖1 - A‖ * |M₂|), fun n => ?_⟩
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (w n ω)) (abs_nonneg (w' n ω)))]
    have h3 : √(a + n + 1) * ‖(a + (n : ℝ))⁻¹ • (1 - A) (S n ω)‖ ≤
        √2 * ‖1 - A‖ * |M₂| * |w' n ω| := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hSn, range_zero, sum_empty, map_zero, smul_zero, norm_zero, mul_zero]
        positivity
      · refine (sqrt_mul_norm_inv_smul_le ha A hn (S n ω)).trans ?_
        rw [mul_assoc (√2 * ‖1 - A‖)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hSn]
        exact (hM₂ n).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    calc √(a + n + 1) * ‖r n ω + (a + (n : ℝ))⁻¹ • (1 - A) (S n ω)‖
        ≤ √(a + n + 1) * ‖r n ω‖ + √(a + n + 1) * ‖(a + (n : ℝ))⁻¹ • (1 - A) (S n ω)‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
      _ ≤ |M₁| * |w n ω| + √2 * ‖1 - A‖ * |M₂| * |w' n ω| :=
          add_le_add ((hM₁ n).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))) h3
      _ ≤ max |M₁| (√2 * ‖1 - A‖ * |M₂|) * (|w n ω| + |w' n ω|) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hA := tendsto_setIntegral_cexp_state_of_tendsto_martingale_of_le (μ := μ) (A := A)
    (Y := fun n ω => Y n ω - (a + (n : ℝ))⁻¹ • S n ω) (ξ := ξ)
    (r := fun n ω => r n ω + (a + (n : ℝ))⁻¹ • (1 - A) (S n ω))
    (w := fun n ω => |w n ω| + |w' n ω|) ha hρ hρ1 hN hc
    (fun n ω => by
      simp only [hSn]
      exact sub_smul_sum_succ_eq ha (y := fun i => Y i ω) (ξ := fun i => ξ i ω)
        (r := fun i => r i ω) (q := fun i => q i ω) (fun i => hrec i ω) n)
    (fun n => (hY n).sub ((hSm n).const_smul _)) hξ hEm
    (fun n => (hw n).abs.add (hw' n).abs) hsum0 hdom u t hmart
  have hZm (n : ℕ) : AEStronglyMeasurable
      (fun ω => √(a + n) * ⟪u, Y n ω - (a + (n : ℝ))⁻¹ • S n ω⟫) μ :=
    (aestronglyMeasurable_const.inner ((hY n).sub ((hSm n).const_smul _))).const_mul _
  have hRm (n : ℕ) : AEStronglyMeasurable
      (fun ω => √(a + n) * ⟪u, (a + (n : ℝ))⁻¹ • S n ω⟫) μ :=
    (aestronglyMeasurable_const.inner ((hSm n).const_smul _)).const_mul _
  have hR0 : TendstoInMeasure (μ.restrict E)
      (fun (n : ℕ) ω => √(a + n) * ⟪u, (a + (n : ℝ))⁻¹ • S n ω⟫) atTop 0 := by
    refine tendstoInMeasure_restrict_of_abs_le_mul hEm hRm hw' hw'0 ?_
    filter_upwards [hqw] with ω h2 hωE
    obtain ⟨M₂, hM₂⟩ := h2 hωE
    refine ⟨‖u‖ * M₂, .of_forall fun n => ?_⟩
    have hs : (0 : ℝ) ≤ a + n := add_nonneg ha (Nat.cast_nonneg n)
    have h4 : √(a + n) * ⟪u, (a + (n : ℝ))⁻¹ • S n ω⟫ = √((a + (n : ℝ))⁻¹) * ⟪u, S n ω⟫ := by
      rw [real_inner_smul_right, ← mul_assoc, sqrt_mul_inv_self hs]
    rw [h4, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √((a + (n : ℝ))⁻¹) * |⟪u, S n ω⟫|
        ≤ √((a + (n : ℝ))⁻¹) * (‖u‖ * ‖S n ω‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.sqrt_nonneg _)
      _ = ‖u‖ * (√((a + (n : ℝ))⁻¹) * ‖S n ω‖) := by ring
      _ ≤ ‖u‖ * (M₂ * |w' n ω|) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [hSn]
          exact hM₂ n
      _ = _ := by ring
  have hS' := tendsto_setIntegral_cexp_add_of_tendstoInMeasure (t := t) hZm hRm hR0 hA
  refine hS'.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change Complex.exp ((t * (√(a + n) * ⟪u, Y n ω - (a + (n : ℝ))⁻¹ • S n ω⟫ +
    √(a + n) * ⟪u, (a + (n : ℝ))⁻¹ • S n ω⟫) : ℝ) * Complex.I) =
      Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I)
  rw [← mul_add, ← inner_add_right, sub_add_cancel]

end CovarianceLoss.ExternalLimit
