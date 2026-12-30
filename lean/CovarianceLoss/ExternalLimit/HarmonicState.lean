import CovarianceLoss.ExternalLimit.LocalizedRecursion
import CovarianceLoss.ExternalLimit.EventSlutsky
import CovarianceLoss.ExternalLimit.MomentArray

























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval LocalizedSampling
  SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Deterministic

variable {a ρ : ℝ} {A : H →L[ℝ] H} {N n : ℕ}

 
noncomputable def stateRow (a : ℝ) (A : H →L[ℝ] H) (u : H) (N n k : ℕ) : H :=
  (√(a + n) / √(n : ℝ)) • Scheme.rowVec a A u N n k

theorem sqrt_div_sqrt_le (ha : 0 ≤ a) (hn : 1 ≤ n) : √(a + n) / √(n : ℝ) ≤ √(a + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith)), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem tendsto_sqrt_div_sqrt_sq (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (√(a + n) / √(n : ℝ)) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => a / (n : ℝ) + 1) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := a)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const 1
    rwa [zero_add] at h
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
  field_simp

 
theorem norm_stateRow_le (u : H) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {k : ℕ} (hkn : k < n) :
    ‖stateRow a A u N n k‖ ≤
      √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) := by
  unfold stateRow
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (sqrt_div_sqrt_le ha (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt hkn)))
    (Scheme.norm_rowVec_le u ha hρ hρ1 hN hc hkn) (norm_nonneg _) (Real.sqrt_nonneg _)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem tendsto_stateRow_bound (u : H) (hρ : 1 / 2 < ρ) (a : ℝ) (N : ℕ) :
    Tendsto (fun n : ℕ => √(a + 1) *
      ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ρ - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((h1.mul_const ((N : ℝ) ^ (ρ - 1))).const_mul ((a + 2) ^ ρ * ‖u‖)).const_mul
    (√(a + 1))
  rwa [zero_mul, mul_zero, mul_zero] at h

 
theorem tendsto_sum_inner_stateRow (u : H) (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1)
    (hN : 1 ≤ N) (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    {G : ℕ → H →L[ℝ] H} {Γ : H →L[ℝ] H} (hG : Tendsto G atTop (𝓝 Γ)) :
    Tendsto (fun n => ∑ k ∈ range n, ⟪stateRow a A u N n k, G k (stateRow a A u N n k)⟫) atTop
      (𝓝 (Scheme.limitVariance A Γ u)) := by
  have h1 := (tendsto_sqrt_div_sqrt_sq ha).mul
    (Scheme.tendsto_sum_covarianceTerm u ha hρ hρ1 hN hc hG)
  rw [one_mul] at h1
  refine h1.congr fun n => ?_
  rw [← Scheme.sum_inner_rowVec A u N n G, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold stateRow
  rw [(G k).map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

 
theorem exists_sum_norm_sq_stateRow_le (u : H) (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1)
    (hN : 1 ≤ N) (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    ∃ C, ∀ n, ∑ k ∈ range n, ‖stateRow a A u N n k‖ ^ 2 ≤ C := by
  have h1 := tendsto_sum_inner_stateRow u ha hρ hρ1 hN hc (G := fun _ => (1 : H →L[ℝ] H))
    tendsto_const_nhds
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  have h2 : ∑ k ∈ range n, ⟪stateRow a A u N n k, (1 : H →L[ℝ] H) (stateRow a A u N n k)⟫ ≤ C :=
    hC (Set.mem_range_self n)
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h2
  have e : (1 : H →L[ℝ] H) (stateRow a A u N n k) = stateRow a A u N n k := rfl
  rw [e, real_inner_self_eq_norm_sq]

 
theorem sqrt_mul_inner_eq_sum_stateRow (u : H) {y ξ r : ℕ → H} (hN : 1 ≤ N)
    (hrec : ∀ i, y (i + 1) = (1 - (a + i + 1)⁻¹ • A) (y i) + (a + i + 1)⁻¹ • (ξ i + r i))
    (hn : N ≤ n) :
    √(a + n) * ⟪u, y n⟫ = ∑ k ∈ range n, ⟪stateRow a A u N n k, ξ k⟫ +
      (√(a + n) * ⟪u, stepProd A a N n (y N)⟫ + ∑ k ∈ range n, ⟪stateRow a A u N n k, r k⟫) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans hn
  have hsn : √(a + n) / √(n : ℝ) * √(n : ℝ) = √(a + n) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hn0).ne'
  have h1 : y n = stepProd A a N n (y N) +
      ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • (ξ i + r i)) :=
    eq_stepProd_add_sum A a (θ := y) (w := fun i => (a + i + 1)⁻¹ • (ξ i + r i)) hn
      fun i _ _ => hrec i
  have h2 (x : ℕ → H) : ∑ k ∈ range n, ⟪stateRow a A u N n k, x k⟫ =
      √(a + n) * ⟪u, ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • x k)⟫ := by
    have h3 : √(a + n) * ⟪u, ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • x k)⟫ =
        √(a + n) / √(n : ℝ) * ∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, x k⟫ := by
      rw [sum_inner_rowVec_apply, ← mul_assoc, hsn]
    rw [h3, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold stateRow
    rw [real_inner_smul_left]
  have h3 : ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • (ξ i + r i)) =
      ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • ξ i) +
        ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • r i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_add, map_add]
  rw [h2 ξ, h2 r, h1, h3, inner_add_right, inner_add_right]
  ring



theorem abs_sum_inner_stateRow_le (u : H) (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1)
    (hN : 1 ≤ N) (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {r : ℕ → H}
    {ζ : ℕ → ℝ} {M : ℝ} (hr : ∀ k : ℕ, √(a + k + 1) * ‖r k‖ ≤ M * ζ k) (hn : 1 ≤ n) :
    |∑ k ∈ range n, ⟪stateRow a A u N n k, r k⟫| ≤
      √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * M *
        ((n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * ζ k)) := by
  have h8 : ∑ k ∈ range n, ⟪stateRow a A u N n k, r k⟫ =
      √(a + n) / √(n : ℝ) * ∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, r k⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold stateRow
    rw [real_inner_smul_left]
  rw [h8, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (sqrt_div_sqrt_le ha hn) (abs_sum_inner_rowVec_le u ha hρ hρ1 hN hc hr n)
    (abs_nonneg _) (Real.sqrt_nonneg _)

end Deterministic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}






theorem tendsto_setIntegral_cexp_state_of_tendsto_martingale [IsFiniteMeasure μ] {a ρ : ℝ}
    {N : ℕ} {A : H →L[ℝ] H} {Y ξ r : ℕ → Ω → H} {E : Set Ω} {bb : ℕ → Ω → ℝ} {z : ℕ → Ω → H}
    {ℓ : ℂ} (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + r n ω))
    (hY : ∀ n, StronglyMeasurable (Y n)) (hξ : ∀ k, StronglyMeasurable (ξ k))
    (hEm : MeasurableSet E) (hbb : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, |bb n ω| ≤ M)
    (hz : ∀ n, Integrable (z n) μ) (hz0 : Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0))
    (hrz : ∀ᵐ ω ∂μ, ω ∈ E → ∀ n : ℕ, √(a + n + 1) • r n ω = bb n ω • z n ω) (u : H) (t : ℝ)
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
  have hZm (n : ℕ) : StronglyMeasurable (Z n) := by
    rw [hZdef]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ => stronglyMeasurable_const.inner (hξ k)
  have hR₁m (n : ℕ) : StronglyMeasurable (R₁ n) := by
    rw [hR₁def]
    exact (stronglyMeasurable_const.inner
      ((stepProd A a N n).continuous.comp_stronglyMeasurable (hY N))).const_mul _
  have hRm (n : ℕ) : StronglyMeasurable (R n) := by
    rw [hRdef]
    exact ((stronglyMeasurable_const.inner (hY n)).const_mul _).sub (hZm n)
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Ω → ℝ, W = fun (n : ℕ) ω =>
      (n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * ‖z k ω‖ := ⟨_, rfl⟩
  have hWn (n : ℕ) (ω : Ω) : W n ω =
      (n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * ‖z k ω‖ := by
    rw [hWdef]
  have hW0 (n : ℕ) (ω : Ω) : 0 ≤ W n ω := by
    rw [hWn]
    positivity
  have hWi (n : ℕ) : Integrable (W n) μ := by
    have h : Integrable (fun ω => (n : ℝ) ^ (-(ρ - 1 / 2)) *
        ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * ‖z k ω‖) μ :=
      (integrable_finsetSum _ fun k _ => (hz k).norm.const_mul _).const_mul _
    rwa [hWdef]
  have hWint : Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_weighted_average (s := ρ - 1 / 2) (by linarith) (by linarith) hN hz0
    refine h.congr fun n => ?_
    rw [integral_congr_ae (.of_forall fun ω => abs_of_nonneg (hW0 n ω))]
    simp only [hWn]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hz k).norm.const_mul _]
    simp only [integral_const_mul]
  have h1 : TendstoInMeasure (μ.restrict E) R₁ atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hR₁m n).aestronglyMeasurable)
      (.of_forall fun ω => by
        rw [Pi.zero_apply, hR₁def]
        exact tendsto_sqrt_mul_inner_stepProd u (Y N ω) ha hρ hN hc)
  have h2 : TendstoInMeasure (μ.restrict E) (fun n ω => R n ω - R₁ n ω) atTop 0 := by
    refine tendstoInMeasure_restrict_of_abs_le_mul hEm
      (fun n => ((hRm n).sub (hR₁m n)).aestronglyMeasurable) hWi hWint ?_
    filter_upwards [hbb, hrz] with ω h4 h5 hωE
    obtain ⟨M, hM⟩ := h4 hωE
    have hr (k : ℕ) : √(a + k + 1) * ‖r k ω‖ ≤ M * ‖z k ω‖ := by
      have h6 := congrArg norm (h5 hωE k)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_eq_abs] at h6
      rw [h6]
      exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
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
    have h9 := abs_sum_inner_stateRow_le u ha hρ hρ1 hN hc hr (hN.trans hn)
    change |R n ω - R₁ n ω| ≤ _
    rw [h8, abs_of_nonneg (hW0 n ω), hWn]
    refine h9.trans (le_of_eq ?_)
    ring
  have hR0 : TendstoInMeasure (μ.restrict E) R atTop 0 :=
    (tendstoInMeasure_add_zero h1 h2).congr_left fun n =>
      .of_forall fun ω => add_sub_cancel _ _
  have hS := tendsto_setIntegral_cexp_add_of_tendstoInMeasure (t := t)
    (fun n => (hZm n).aestronglyMeasurable) (fun n => (hRm n).aestronglyMeasurable) hR0 (by
      rw [hZdef]
      exact hmart)
  refine hS.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change Complex.exp ((t * (Z n ω + R n ω) : ℝ) * Complex.I) =
    Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I)
  rw [hRn, add_sub_cancel]

variable {ℱ : Filtration ℕ m₀}






theorem tendsto_setIntegral_cexp_state_of_moment [IsProbabilityMeasure μ] {a ρ : ℝ} {N : ℕ}
    {A Γ : H →L[ℝ] H} {Y ξ r : ℕ → Ω → H} {Q : ℕ → Ω → H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω}
    {τ : ℝ} {M : ℝ≥0} {bb : ℕ → Ω → ℝ} {z : ℕ → Ω → H} (ha : 0 ≤ a) (hρ : 1 / 2 < ρ)
    (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + r n ω))
    (hY : ∀ n, StronglyMeasurable (Y n)) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 μ) (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hB : ∀ k, MeasurableSet[ℱ k] (B k)) (hτ : 0 < τ)
    (hM : ∀ k, ∫⁻ ω in B k, ‖ξ k ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hQ : ∀ k u, μ[fun ω => ⟪u, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪u, Q k ω u⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hEQ : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun k => Q k ω) atTop (𝓝 Γ)) (hΓ : ∀ x, 0 ≤ ⟪x, Γ x⟫)
    (hbb : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n, |bb n ω| ≤ M) (hz : ∀ n, Integrable (z n) μ)
    (hz0 : Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0))
    (hrz : ∀ᵐ ω ∂μ, ω ∈ E → ∀ n : ℕ, √(a + n + 1) • r n ω = bb n ω • z n ω) (u : H) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * Scheme.limitVariance A Γ u)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  obtain ⟨C, hC⟩ := exists_sum_norm_sq_stateRow_le (a := a) (A := A) (N := N) u ha hρ hρ1 hN hc
  have hw : 0 ≤ Scheme.limitVariance A Γ u :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => hΓ _
  have hβ0 (n : ℕ) : 0 ≤ √(a + 1) *
      ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) := by
    positivity
  refine tendsto_setIntegral_cexp_state_of_tendsto_martingale ha hρ hρ1 hN hc hrec hY
    (fun k => (hξ k).mono (ℱ.le _)) hEm hbb hz hz0 hrz u t ?_
  exact tendsto_setIntegral_cexp_inner_of_moment_on (c := stateRow a A u N) hξ hξ2 hξ0 hB hτ hM
    hQ hE hEB hEQ hβ0 (fun n k hk => norm_stateRow_le u ha (by linarith) hρ1 hN hc hk)
    (tendsto_stateRow_bound u hρ a N) hC hw
    (fun G hG => tendsto_sum_inner_stateRow u ha hρ hρ1 hN hc hG) t

end CovarianceLoss.ExternalLimit
