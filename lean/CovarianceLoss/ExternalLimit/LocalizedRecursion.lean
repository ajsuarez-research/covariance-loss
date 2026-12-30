import CovarianceLoss.ExternalLimit.LocalizedArray
import CovarianceLoss.LocalizedSampling.MartingaleArray






















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval LocalizedSampling
  SpectralCollapse
open scoped Topology ENNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Deterministic

variable {a ρ : ℝ} {A : H →L[ℝ] H} {N n : ℕ}

 
theorem sum_inner_rowVec_apply (a : ℝ) (A : H →L[ℝ] H) (u : H) (N n : ℕ) (x : ℕ → H) :
    ∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, x k⟫ =
      √(n : ℝ) * ⟪u, ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • x k)⟫ := by
  have h (k : ℕ) : ⟪Scheme.rowVec a A u N n k, x k⟫ =
      if N ≤ k then √(n : ℝ) * ⟪u, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • x k)⟫ else 0 := by
    unfold Scheme.rowVec
    split_ifs with hk
    · rw [(stepProd A a (k + 1) n).map_smul, real_inner_smul_left, real_inner_smul_right,
        inner_star_apply]
      ring
    · rw [inner_zero_left]
  simp only [h]
  rw [inner_sum, mul_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

 
theorem norm_rowVec_le_rpow (u : H) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {k : ℕ} (hk : N ≤ k)
    (hkn : k < n) :
    ‖Scheme.rowVec a A u N n k‖ ≤
      (a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (k : ℝ) ^ (ρ - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
  have h1 : ‖star (stepProd A a (k + 1) n) u‖ ≤ ‖stepProd A a (k + 1) n‖ * ‖u‖ := by
    have h2 := (star (stepProd A a (k + 1) n)).le_opNorm u
    rwa [norm_star_eq] at h2
  have h2 := inv_mul_norm_stepProd_le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)) ha hρ hρ1
    hN hc hk hkn
  have hs : 0 ≤ (a + k + 1)⁻¹ := by positivity
  have h4 : √(n : ℝ) * (n : ℝ) ^ (-ρ) = (n : ℝ) ^ (-(ρ - 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    congr 1
    ring
  unfold Scheme.rowVec
  rw [ite_eq_left hk, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs)]
  calc √(n : ℝ) * (a + k + 1)⁻¹ * ‖star (stepProd A a (k + 1) n) u‖
      ≤ √(n : ℝ) * (a + k + 1)⁻¹ * (‖stepProd A a (k + 1) n‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg _) hs)
    _ = √(n : ℝ) * ‖u‖ * ((a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖) := by ring
    _ ≤ √(n : ℝ) * ‖u‖ * ((a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (a + 2) ^ ρ * ‖u‖ * ((√(n : ℝ) * (n : ℝ) ^ (-ρ)) * (k : ℝ) ^ (ρ - 1)) := by ring
    _ = _ := by rw [h4]



theorem abs_sum_inner_rowVec_le (u : H) (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {r : ℕ → H} {ζ : ℕ → ℝ}
    {M : ℝ} (hr : ∀ k : ℕ, √(a + k + 1) * ‖r k‖ ≤ M * ζ k) (n : ℕ) :
    |∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, r k⟫| ≤
      (a + 2) ^ ρ * ‖u‖ * M *
        ((n : ℝ) ^ (-(ρ - 1 / 2)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * ζ k) := by
  have hsum : ∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, r k⟫ =
      ∑ k ∈ Ico N n, ⟪Scheme.rowVec a A u N n k, r k⟫ := by
    have h (k : ℕ) : ⟪Scheme.rowVec a A u N n k, r k⟫ =
        if N ≤ k then ⟪Scheme.rowVec a A u N n k, r k⟫ else 0 := by
      split_ifs with hk
      · rfl
      · unfold Scheme.rowVec
        rw [ite_eq_right hk, inner_zero_left]
    rw [sum_congr rfl fun k _ => h k, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hsum, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hNk, hkn⟩ := mem_Ico.1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans hNk
  have h1 := norm_rowVec_le_rpow u ha (by linarith) hρ1 hN hc hNk hkn
  have h3 : 0 < √(a + k + 1) := Real.sqrt_pos.2 (by positivity)
  have hMζ : 0 ≤ M * ζ k := (mul_nonneg h3.le (norm_nonneg _)).trans (hr k)
  have h2 : ‖r k‖ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * (M * ζ k) := by
    have h4 : (√(a + k + 1))⁻¹ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.2 hk0) (Real.sqrt_le_sqrt (by linarith))
    calc ‖r k‖ = (√(a + k + 1))⁻¹ * (√(a + k + 1) * ‖r k‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul]
      _ ≤ (√(a + k + 1))⁻¹ * (M * ζ k) :=
          mul_le_mul_of_nonneg_left (hr k) (inv_nonneg.2 h3.le)
      _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * (M * ζ k) := mul_le_mul_of_nonneg_right h4 hMζ
  have h5 : (k : ℝ) ^ (ρ - 1) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = (k : ℝ) ^ (ρ - 1 / 2 - 1) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  calc |⟪Scheme.rowVec a A u N n k, r k⟫|
      ≤ ‖Scheme.rowVec a A u N n k‖ * ‖r k‖ := abs_real_inner_le_norm _ _
    _ ≤ ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (k : ℝ) ^ (ρ - 1))) *
          ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (M * ζ k)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (a + 2) ^ ρ * ‖u‖ * M * ((n : ℝ) ^ (-(ρ - 1 / 2)) *
          (((k : ℝ) ^ (ρ - 1) * (k : ℝ) ^ (-(1 / 2 : ℝ))) * ζ k)) := by ring
    _ = _ := by rw [h5]

omit [CompleteSpace H] in
 
theorem tendsto_sqrt_mul_inner_stepProd (u y : H) (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    Tendsto (fun n : ℕ => √(a + n) * ⟪u, stepProd A a N n y⟫) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √(a + 1) * ‖u‖ * (a + 2) ^ ρ * ‖y‖ * (N : ℝ) ^ ρ *
      (n : ℝ) ^ (-(ρ - 1 / 2))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < ρ - 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (√(a + 1) * ‖u‖ * (a + 2) ^ ρ * ‖y‖ * (N : ℝ) ^ ρ)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := norm_stepProd_le (A := A) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)) ha
    (by linarith : 0 ≤ ρ) hc hN le_rfl hn
  have h3 : √(a + n) ≤ √(a + 1) * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h4 : √(n : ℝ) * ((N : ℝ) / n) ^ ρ = (N : ℝ) ^ ρ * (n : ℝ) ^ (-(ρ - 1 / 2)) := by
    rw [Real.div_rpow hN0.le hn0.le, Real.sqrt_eq_rpow, neg_sub, Real.rpow_sub hn0]
    ring
  have h5 : |⟪u, stepProd A a N n y⟫| ≤ ‖u‖ * (((a + 2) ^ ρ * ((N : ℝ) / n) ^ ρ) * ‖y‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((stepProd A a N n).le_opNorm y).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
      (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √(a + n) * |⟪u, stepProd A a N n y⟫|
      ≤ (√(a + 1) * √(n : ℝ)) * (‖u‖ * (((a + 2) ^ ρ * ((N : ℝ) / n) ^ ρ) * ‖y‖)) :=
        mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
    _ = √(a + 1) * ‖u‖ * (a + 2) ^ ρ * ‖y‖ * (√(n : ℝ) * ((N : ℝ) / n) ^ ρ) := by ring
    _ = _ := by
        rw [h4]
        ring

end Deterministic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}








theorem tendsto_setIntegral_cexp_state [IsProbabilityMeasure μ] {a ρ : ℝ} {N : ℕ}
    {A Γ : H →L[ℝ] H} {Y ξ r : ℕ → Ω → H} {Q : ℕ → Ω → H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω}
    {b : ℝ} {bb : ℕ → Ω → ℝ} {z : ℕ → Ω → H} (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1)
    (hN : 1 ≤ N) (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hrec : ∀ n ω, Y (n + 1) ω =
      (1 - (a + n + 1)⁻¹ • A) (Y n ω) + (a + n + 1)⁻¹ • (ξ n ω + r n ω))
    (hY : ∀ n, StronglyMeasurable (Y n)) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 μ) (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hB : ∀ k, MeasurableSet[ℱ k] (B k)) (hb : ∀ k, ∀ᵐ ω ∂μ, ω ∈ B k → ‖ξ k ω‖ ≤ b)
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
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => √(a + n) / √(n : ℝ) := ⟨_, rfl⟩
  have hs (n : ℕ) : s n = √(a + n) / √(n : ℝ) := by rw [hsdef]
  have hs0 (n : ℕ) : 0 ≤ s n := by
    rw [hs]
    positivity
  have hs1 (n : ℕ) (hn : 1 ≤ n) : s n ≤ √(a + 1) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hs, div_le_iff₀ (Real.sqrt_pos.2 (by linarith)), ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsn (n : ℕ) (hn : 1 ≤ n) : s n * √(n : ℝ) = √(a + n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hs, div_mul_cancel₀ _ (Real.sqrt_pos.2 hn').ne']
  have hs2 : Tendsto (fun n => s n ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => a / (n : ℝ) + 1) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := a)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).add_const 1
      rwa [zero_add] at h
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hs, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
    field_simp
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℕ → H, c = fun n k => s n • Scheme.rowVec a A u N n k :=
    ⟨_, rfl⟩
  have hck (n k : ℕ) : c n k = s n • Scheme.rowVec a A u N n k := by rw [hcdef]
  obtain ⟨β, hβdef⟩ : ∃ β : ℕ → ℝ, β = fun n : ℕ =>
      √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) :=
    ⟨_, rfl⟩
  have hβn (n : ℕ) : β n =
      √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1))) := by
    rw [hβdef]
  have hβ0 (n : ℕ) : 0 ≤ β n := by
    rw [hβn]
    positivity
  have hcβ (n k : ℕ) (hk : k < n) : ‖c n k‖ ≤ β n := by
    rw [hck, norm_smul, Real.norm_of_nonneg (hs0 n), hβn]
    exact mul_le_mul (hs1 n (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt hk)))
      (Scheme.norm_rowVec_le u ha hρ0 hρ1 hN hc hk) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ρ - 1 / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := ((h1.mul_const ((N : ℝ) ^ (ρ - 1))).const_mul ((a + 2) ^ ρ * ‖u‖)).const_mul
      (√(a + 1))
    rw [zero_mul, mul_zero, mul_zero] at h
    rw [hβdef]
    exact h
  have hw : 0 ≤ Scheme.limitVariance A Γ u :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => hΓ _
  have hcw (G : ℕ → H →L[ℝ] H) (hG : Tendsto G atTop (𝓝 Γ)) :
      Tendsto (fun n => ∑ k ∈ range n, ⟪c n k, G k (c n k)⟫) atTop
        (𝓝 (Scheme.limitVariance A Γ u)) := by
    have h1 := hs2.mul (Scheme.tendsto_sum_covarianceTerm u ha hρ hρ1 hN hc hG)
    rw [one_mul] at h1
    refine h1.congr fun n => ?_
    rw [← Scheme.sum_inner_rowVec A u N n G, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hck, (G k).map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hA := tendsto_setIntegral_cexp_inner_of_bounded_on (μ := μ) (ℱ := ℱ) (c := c) hξ hξ2 hξ0
    hB hb hQ hE hEB hEQ hβ0 hcβ hβ hw hcw t
  have hdec (n : ℕ) (hn : N ≤ n) (ω : Ω) : √(a + n) * ⟪u, Y n ω⟫ =
      ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ +
        (√(a + n) * ⟪u, stepProd A a N n (Y N ω)⟫ + ∑ k ∈ range n, ⟪c n k, r k ω⟫) := by
    have h1 : Y n ω = stepProd A a N n (Y N ω) +
        ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • (ξ i ω + r i ω)) :=
      eq_stepProd_add_sum A a (θ := fun i => Y i ω)
        (w := fun i => (a + i + 1)⁻¹ • (ξ i ω + r i ω)) hn fun i _ _ => hrec i ω
    have h2 (x : ℕ → H) : ∑ k ∈ range n, ⟪c n k, x k⟫ =
        √(a + n) * ⟪u, ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • x k)⟫ := by
      rw [← hsn n (hN.trans hn), mul_assoc, ← sum_inner_rowVec_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hck, real_inner_smul_left]
    have h3 : ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • (ξ i ω + r i ω)) =
        ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • ξ i ω) +
          ∑ i ∈ Ico N n, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • r i ω) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_add, map_add]
    rw [h2 fun k => ξ k ω, h2 fun k => r k ω, h1, h3, inner_add_right, inner_add_right]
    ring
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
  have hWint : Tendsto (fun n => ∫ ω, W n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_weighted_average (s := ρ - 1 / 2) (by linarith) (by linarith) hN hz0
    refine h.congr fun n => ?_
    simp only [hWn]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hz k).norm.const_mul _]
    simp only [integral_const_mul]
  have hcexp {f : Ω → ℝ} (hf : StronglyMeasurable f) :
      StronglyMeasurable fun ω => Complex.exp ((t * f ω : ℝ) * Complex.I) :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((t * s : ℝ) * Complex.I)).comp_stronglyMeasurable hf
  have hnorm (x : ℝ) : ‖Complex.exp ((t * x : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hYm (n : ℕ) : StronglyMeasurable fun ω => √(a + n) * ⟪u, Y n ω⟫ :=
    (stronglyMeasurable_const.inner (hY n)).const_mul _
  have hZm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      (stronglyMeasurable_const.inner (hξ k)).mono (ℱ.le _)
  have hsub : Tendsto (fun n : ℕ => ∫ ω in E,
      (Complex.exp ((t * (√(a + n) * ⟪u, Y n ω⟫) : ℝ) * Complex.I) -
        Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I)) ∂μ) atTop
      (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have h1 : TendstoInMeasure μ (fun i => W (ns i)) atTop 0 := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
      have h2 : Tendsto (fun i => ENNReal.ofReal (∫ ω, W (ns i) ω ∂μ)) atTop (𝓝 0) := by
        have h := ENNReal.tendsto_ofReal (hWint.comp hns)
        rwa [ENNReal.ofReal_zero] at h
      refine h2.congr fun i => ?_
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hWi _).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hWi _)]
      congr 1
      exact integral_congr_ae (.of_forall fun ω => (Real.norm_of_nonneg (hW0 _ ω)).symm)
    obtain ⟨ms, hms, hae⟩ := h1.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hnm : Tendsto (fun i => ns (ms i)) atTop atTop := hns.comp hms.tendsto_atTop
    have hlim : ∀ᵐ ω ∂μ.restrict E, Tendsto (fun i =>
        Complex.exp ((t * (√(a + (ns (ms i) : ℕ)) * ⟪u, Y (ns (ms i)) ω⟫) : ℝ) * Complex.I) -
          Complex.exp ((t * ∑ k ∈ range (ns (ms i)), ⟪c (ns (ms i)) k, ξ k ω⟫ : ℝ) *
            Complex.I)) atTop (𝓝 0) := by
      rw [ae_restrict_iff' hEm]
      filter_upwards [hae, hbb, hrz] with ω h3 h4 h5 hωE
      obtain ⟨M, hM⟩ := h4 hωE
      have hr (k : ℕ) : √(a + k + 1) * ‖r k ω‖ ≤ M * ‖z k ω‖ := by
        have h6 := congrArg norm (h5 hωE k)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_eq_abs] at h6
        rw [h6]
        exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
      have h7 (n : ℕ) (hn : 1 ≤ n) : |∑ k ∈ range n, ⟪c n k, r k ω⟫| ≤
          √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * M * W n ω) := by
        have h8 : ∑ k ∈ range n, ⟪c n k, r k ω⟫ =
            s n * ∑ k ∈ range n, ⟪Scheme.rowVec a A u N n k, r k ω⟫ := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [hck, real_inner_smul_left]
        have h9 := abs_sum_inner_rowVec_le u ha hρ hρ1 hN hc hr n
        rw [← hWn] at h9
        rw [h8, abs_mul, abs_of_nonneg (hs0 n)]
        exact mul_le_mul (hs1 n hn) h9 (abs_nonneg _) (Real.sqrt_nonneg _)
      have h10 : Tendsto (fun i => √(a + 1) * ((a + 2) ^ ρ * ‖u‖ * M * W (ns (ms i)) ω))
          atTop (𝓝 0) := by
        have h := (h3.const_mul ((a + 2) ^ ρ * ‖u‖ * M)).const_mul (√(a + 1))
        rwa [Pi.zero_apply, mul_zero, mul_zero] at h
      have h11 : Tendsto (fun i => ∑ k ∈ range (ns (ms i)), ⟪c (ns (ms i)) k, r k ω⟫) atTop
          (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h10
        filter_upwards [hnm.eventually (eventually_ge_atTop 1)] with i hi
        exact h7 _ hi
      have h12 := ((tendsto_sqrt_mul_inner_stepProd u (Y N ω) ha hρ hN hc).comp hnm).add h11
      rw [add_zero] at h12
      have h13 := h12.abs.const_mul |t|
      rw [abs_zero, mul_zero] at h13
      refine squeeze_zero_norm' ?_ h13
      filter_upwards [hnm.eventually (eventually_ge_atTop N)] with i hi
      refine (norm_cexp_sub_cexp_le t _ _).trans (le_of_eq ?_)
      rw [abs_sub_comm, hdec _ hi ω]
      simp only [Function.comp_apply]
      congr 2
      ring
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => (2 : ℝ))
      (fun i => ((hcexp (hYm (ns (ms i)))).sub
        (hcexp (hZm (ns (ms i))))).aestronglyMeasurable)
      (integrable_const _) (fun i => .of_forall fun ω => by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, hnorm]
        norm_num) hlim
    rwa [integral_zero] at h
  have hsum := hsub.add hA
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [integral_sub
    (.of_bound (hcexp (hYm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le))
    (.of_bound (hcexp (hZm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le)),
    sub_add_cancel]

end CovarianceLoss.ExternalLimit
