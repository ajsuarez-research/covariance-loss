import CovarianceLoss.ExternalLimit.SecondRemainder
import CovarianceLoss.ExternalLimit.SecondCovariance





















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval LocalizedSampling
  SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Deterministic

 
theorem stepProd_succ_bot {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (a : ℝ) {k n : ℕ}
    (h : k < n) : stepProd A a k n = stepProd A a (k + 1) n * (1 - (a + k + 1)⁻¹ • A) := by
  have hc : Commute (1 - (a + k + 1)⁻¹ • A) (stepProd A a (k + 1) n) :=
    (Commute.one_left _).sub_left ((commute_stepProd A a (k + 1) n).smul_left _)
  rw [← hc.eq]
  unfold stepProd
  rw [prod_eq_prod_Ico_succ_bot h, map_mul, aeval_step]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a : ℝ}
  {A : H →L[ℝ] H} {N n : ℕ}

 
theorem stateRow_sub_stateRow_succ (u : H) (ha : 0 ≤ a) {k : ℕ} (hk : N ≤ k) (hkn : k + 1 < n) :
    stateRow a A u N n k - stateRow a A u N n (k + 1) =
      (a + k + 1)⁻¹ • (1 - star A) (stateRow a A u N n (k + 1)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e0 : a + ((k + 1 : ℕ) : ℝ) + 1 = a + k + 1 + 1 := by
    push_cast
    ring
  have hsc : (a + k + 1)⁻¹ - (a + k + 1 + 1)⁻¹ - (a + k + 1)⁻¹ * (a + k + 1 + 1)⁻¹ = 0 := by
    rw [inv_sub_inv_add_one (by linarith) (by linarith), sub_self]
  obtain ⟨v, hv⟩ : ∃ v : H, v = star (stepProd A a (k + 1 + 1) n) u := ⟨_, rfl⟩
  have e1 : star (stepProd A a (k + 1) n) u = v - (a + k + 1 + 1)⁻¹ • star A v := by
    rw [stepProd_succ_bot A a hkn, star_mul, star_sub, star_one, star_smul, star_trivial, e0, hv]
    rfl
  have e2 (x : H) : (1 - star A) x = x - star A x := rfl
  have key : (√(a + n) / √(n : ℝ) * √(n : ℝ) *
      ((a + k + 1)⁻¹ - (a + k + 1 + 1)⁻¹ - (a + k + 1)⁻¹ * (a + k + 1 + 1)⁻¹)) • v = 0 := by
    rw [hsc, mul_zero, zero_smul]
  unfold stateRow Scheme.rowVec
  rw [ite_eq_left hk, ite_eq_left (hk.trans (Nat.le_succ k)), e1, ← hv, e0, e2, map_smul, map_smul]
  refine sub_eq_zero.1 ?_
  rw [← key]
  module

theorem norm_stateRow_sub_stateRow_succ_le (u : H) (ha : 0 ≤ a) (hN : 1 ≤ N) {k : ℕ}
    (hk : N ≤ k) (hkn : k + 1 < n) :
    ‖stateRow a A u N n k - stateRow a A u N n (k + 1)‖ ≤
      ‖1 - star A‖ * (a + (k : ℝ))⁻¹ * ‖stateRow a A u N n (k + 1)‖ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hN.trans hk
  rw [stateRow_sub_stateRow_succ u ha hk hkn, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  calc (a + k + 1)⁻¹ * ‖(1 - star A) (stateRow a A u N n (k + 1))‖
      ≤ (a + (k : ℝ))⁻¹ * (‖1 - star A‖ * ‖stateRow a A u N n (k + 1)‖) :=
        mul_le_mul (inv_anti₀ (by linarith) (by linarith)) ((1 - star A).le_opNorm _)
          (norm_nonneg _) (inv_nonneg.2 (by linarith))
    _ = _ := by ring

 
theorem norm_stateRow_last_sq (u : H) (ha : 0 ≤ a) (hn : N ≤ n) :
    ‖stateRow a A u N (n + 1) n‖ ^ 2 = (a + n + 1)⁻¹ * ‖u‖ ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) < a + n + 1 := by linarith
  have e0 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
    push_cast
    ring
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e1 : √(a + n + 1) / √((n + 1 : ℕ) : ℝ) * (√((n + 1 : ℕ) : ℝ) * (a + n + 1)⁻¹) =
      √((a + n + 1)⁻¹) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 hn1).ne', sqrt_mul_inv_self hs.le]
  unfold stateRow Scheme.rowVec
  rw [ite_eq_left hn, stepProd_self, star_one, e0, smul_smul, e1, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.2 hs.le)]
  rfl

end Deterministic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}











theorem tendsto_setIntegral_cexp_state_of_moment_of_partial_sums [IsProbabilityMeasure μ]
    {a ρ : ℝ} {N K : ℕ} {A Γ : H →L[ℝ] H} {Y ξ r q : ℕ → Ω → H}
    {G₁ G₂ : ℕ → Ω → H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω} {τ : ℝ} {M : ℝ≥0}
    {w w' : ℕ → Ω → ℝ} (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + (r n ω + q n ω)))
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 μ) (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hq : ∀ k, AEStronglyMeasurable (q k) μ) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (hτ : 0 < τ) (hM : ∀ k, ∫⁻ ω in B k, ‖ξ k ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hQ : ∀ k x, μ[fun ω => ⟪x, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => ⟪x, (Γ + G₁ k ω + G₂ k ω) x⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hG₁ : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun k => G₁ k ω) atTop (𝓝 0))
    (hΓ : ∀ x, 0 ≤ ⟪x, Γ x⟫) (hG₂ : ∀ k, AEStronglyMeasurable (G₂ k) μ)
    (hΞi : ∀ k ≥ K, IntegrableOn (fun ω => ∑ j ∈ Icc 1 k, G₂ j ω) E μ)
    (hΞ0 : Tendsto (fun k : ℕ => (a + (k : ℝ))⁻¹ * ∫ ω in E, ‖∑ j ∈ Icc 1 k, G₂ j ω‖ ∂μ) atTop
      (𝓝 0))
    (hw : ∀ n, Integrable (w n) μ) (hw0 : Tendsto (fun n => ∫ ω, |w n ω| ∂μ) atTop (𝓝 0))
    (hrw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ, √(a + n + 1) * ‖r n ω‖ ≤ M * |w n ω|)
    (hw' : ∀ n, Integrable (w' n) μ) (hw'0 : Tendsto (fun n => ∫ ω, |w' n ω| ∂μ) atTop (𝓝 0))
    (hqw : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ n : ℕ,
      √((a + (n : ℝ))⁻¹) * ‖∑ k ∈ range n, q k ω‖ ≤ M * |w' n ω|) (u : H) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω in E,
      Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * Scheme.limitVariance A Γ u)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  obtain ⟨C, hC⟩ := exists_sum_norm_sq_stateRow_le (a := a) (A := A) (N := N) u ha hρ hρ1 hN hc
  have hv : 0 ≤ Scheme.limitVariance A Γ u :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => hΓ _
  have hβ0 (n : ℕ) : 0 ≤ √(a + 1) *
      ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) := by
    positivity
  have hcβ (n : ℕ) (k : ℕ) (hk : k < n) : ‖stateRow a A u N n k‖ ≤ √(a + 1) *
      ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) :=
    norm_stateRow_le u ha (by linarith) hρ1 hN hc hk
  refine tendsto_setIntegral_cexp_state_of_second_remainder ha hρ hρ1 hN hc hrec hY
    (fun k => ((hξ k).mono (ℱ.le _)).aestronglyMeasurable) hq hEm hw hw0 hrw hw' hw'0 hqw u t ?_
  refine tendsto_setIntegral_cexp_inner_of_moment_on_of_tendstoInMeasure
    (c := stateRow a A u N) (Q := fun k ω => Γ + G₁ k ω + G₂ k ω) hξ hξ2 hξ0 hB hτ hM hQ hE hEB
    hβ0 hcβ (tendsto_stateRow_bound u hρ a N) hC hv ?_ t
  have h1 : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n,
      ⟪stateRow a A u N n k, (Γ + G₁ k ω) (stateRow a A u N n k)⟫) atTop
      fun _ => Scheme.limitVariance A Γ u := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have e : (fun ω => ⟪stateRow a A u N n k, (Γ + G₁ k ω) (stateRow a A u N n k)⟫) =
          fun ω => ⟪stateRow a A u N n k, (Γ + G₁ k ω + G₂ k ω) (stateRow a A u N n k)⟫ -
            ⟪stateRow a A u N n k, G₂ k ω (stateRow a A u N n k)⟫ := by
        funext ω
        have e' : (Γ + G₁ k ω + G₂ k ω) (stateRow a A u N n k) =
            (Γ + G₁ k ω) (stateRow a A u N n k) + G₂ k ω (stateRow a A u N n k) := rfl
        rw [e', inner_add_right, add_sub_cancel_right]
      rw [e]
      exact (((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable.congr
        (hQ k (stateRow a A u N n k))).sub
          (aestronglyMeasurable_const.inner ((hG₂ k).apply_continuousLinearMap _))).restrict
    · rw [ae_restrict_iff' hEm]
      filter_upwards [hG₁] with ω h3 hωE
      refine tendsto_sum_inner_stateRow u ha hρ hρ1 hN hc ?_
      have h4 := (h3 hωE).const_add Γ
      rwa [add_zero] at h4
  have h2 : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n,
      ⟪stateRow a A u N n k, G₂ k ω (stateRow a A u N n k)⟫) atTop 0 := by
    refine tendstoInMeasure_sum_inner_of_partial_sums (ν := μ.restrict E) (G := G₂)
      (c := stateRow a A u N) (g := fun k : ℕ => (a + (k : ℝ))⁻¹) (C := C)
      (K₀ := ‖1 - star A‖) (K₁ := ‖u‖ ^ 2) (K := max K N) (fun k => (hG₂ k).restrict)
      (fun k hk => hΞi k (le_of_max_le_left hk)) hΞ0
      (fun k => inv_nonneg.2 (add_nonneg ha (Nat.cast_nonneg k))) (norm_nonneg _)
      (sq_nonneg _) hcβ (tendsto_stateRow_bound u hρ a N) hC (fun n k hk hkn => ?_)
      fun n hn => ?_
    · exact norm_stateRow_sub_stateRow_succ_le u ha hN (le_of_max_le_right hk) hkn
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans (le_of_max_le_right hn)
      rw [norm_stateRow_last_sq u ha (le_of_max_le_right hn)]
      calc (a + n + 1)⁻¹ * ‖u‖ ^ 2 ≤ (a + (n : ℝ))⁻¹ * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (sq_nonneg _)
        _ = ‖u‖ ^ 2 * (a + (n : ℝ))⁻¹ := mul_comm _ _
  refine (tendstoInMeasure_add_zero h1 h2).congr_left fun n => .of_forall fun ω => ?_
  change ∑ k ∈ range n, ⟪stateRow a A u N n k, (Γ + G₁ k ω) (stateRow a A u N n k)⟫ +
    ∑ k ∈ range n, ⟪stateRow a A u N n k, G₂ k ω (stateRow a A u N n k)⟫ =
      ∑ k ∈ range n, ⟪stateRow a A u N n k, (Γ + G₁ k ω + G₂ k ω) (stateRow a A u N n k)⟫
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← inner_add_right]
  rfl

end CovarianceLoss.ExternalLimit
