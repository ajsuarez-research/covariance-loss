import CovarianceLoss.LocalizedSampling.StoppedScheme
















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

 
theorem eventually_coefficient_le {a ρ d : ℝ} (ha : 0 ≤ a) (hd : d < 2 * ρ) :
    ∀ᶠ k : ℕ in atTop, (1 - ρ * (a + k + 1)⁻¹) ^ 2 ≤ 1 - d / k := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually_ge_atTop ((2 * |ρ| * (a + 1) + ρ ^ 2) / (2 * ρ - d)),
    h.eventually_gt_atTop 0] with k h1 h2
  have h3 : 0 < 2 * ρ - d := by linarith
  rw [div_le_iff₀ h3] at h1
  have hs : 0 < a + k + 1 := by linarith
  have h4 : ρ * (a + 1) ≤ |ρ| * (a + 1) := mul_le_mul_of_nonneg_right (le_abs_self ρ) (by linarith)
  have key : 0 ≤ (1 - d / k) - (1 - ρ * (a + k + 1)⁻¹) ^ 2 := by
    have e : (1 - d / k) - (1 - ρ * (a + k + 1)⁻¹) ^ 2 =
        ((2 * ρ * (a + k + 1) - ρ ^ 2) * k - d * (a + k + 1) ^ 2) / (k * (a + k + 1) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine div_nonneg ?_ (by positivity)
    have h5 : 0 ≤ (2 * ρ - d) * k - 2 * ρ * (a + 1) - ρ ^ 2 := by linarith
    have h6 : 0 ≤ ρ ^ 2 * (a + 1) := by positivity
    have e2 : (2 * ρ * (a + k + 1) - ρ ^ 2) * k - d * (a + k + 1) ^ 2 =
        ((2 * ρ - d) * k - 2 * ρ * (a + 1) - ρ ^ 2) * (a + k + 1) + ρ ^ 2 * (a + 1) +
          (2 * ρ - d) * (a + 1) * (a + k + 1) := by
      ring
    rw [e2]
    have h7 : 0 ≤ (2 * ρ - d) * (a + 1) * (a + k + 1) := by positivity
    have h8 := mul_nonneg h5 hs.le
    linarith
  linarith

 
theorem exists_le_div {u : ℕ → ℝ} {d C : ℝ} (hd : 1 < d) (hu : ∀ k, 0 ≤ u k)
    (h : ∀ᶠ k : ℕ in atTop, u (k + 1) ≤ (1 - d / k) * u k + C / k ^ 2) :
    ∃ M, 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → u k ≤ M / k := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (h.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop d))
  set M : ℝ := |C| / (d - 1) + ∑ k ∈ range (k₁ + 2), k * u k with hM
  have hd' : 0 < d - 1 := by linarith
  have h1 : 0 ≤ ∑ k ∈ range (k₁ + 2), (k : ℝ) * u k :=
    sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (hu k)
  have h2 : 0 ≤ |C| / (d - 1) := div_nonneg (abs_nonneg _) hd'.le
  have hCM : |C| ≤ M * (d - 1) := by
    rw [← div_le_iff₀ hd']
    linarith
  refine ⟨M, add_nonneg h2 h1, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk0, mul_comm]
  rcases le_or_gt k (k₁ + 1) with h3 | h3
  · have h4 := single_le_sum (f := fun k : ℕ => (k : ℝ) * u k)
      (fun k _ => mul_nonneg k.cast_nonneg (hu k)) (mem_range.2 (show k < k₁ + 2 by omega))
    have h5 : (k : ℝ) * u k ≤ ∑ k ∈ range (k₁ + 2), (k : ℝ) * u k := h4
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = k₁ + 1 + j := ⟨k - (k₁ + 1), by omega⟩
    clear hk hk0 h3
    induction j with
    | zero =>
      have h4 := single_le_sum (f := fun k : ℕ => (k : ℝ) * u k)
        (fun k _ => mul_nonneg k.cast_nonneg (hu k)) (mem_range.2 (show k₁ + 1 < k₁ + 2 by omega))
      have h5 : ((k₁ + 1 : ℕ) : ℝ) * u (k₁ + 1) ≤ ∑ k ∈ range (k₁ + 2), (k : ℝ) * u k := h4
      rw [add_zero]
      linarith
    | succ j ih =>
      obtain ⟨h4, h5⟩ := hk₁ (k₁ + 1 + j) (by omega)
      set k := k₁ + 1 + j with hkdef
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hk0 : (0 : ℝ) < k := by linarith
      have e : ((k₁ + 1 + (j + 1) : ℕ) : ℝ) = k + 1 := by
        rw [hkdef]
        push_cast
        ring
      have e2 : k₁ + 1 + (j + 1) = k + 1 := by omega
      rw [e, e2]
      have h6 : 0 ≤ 1 - d / k := by
        rw [sub_nonneg, div_le_one hk0]
        exact h5
      have h7 : u k ≤ M / k := by
        rw [le_div_iff₀ hk0, mul_comm]
        exact ih
      have h8 : (1 - d / k) * u k ≤ (1 - d / k) * (M / k) := mul_le_mul_of_nonneg_left h7 h6
      have h9 : C / k ^ 2 ≤ M * (d - 1) / k ^ 2 := by
        gcongr
        exact (le_abs_self C).trans hCM
      have h10 : u (k + 1) ≤ (1 - d / k) * (M / k) + M * (d - 1) / k ^ 2 := by linarith
      have e3 : (1 - d / k) * (M / k) + M * (d - 1) / k ^ 2 = M * (k - 1) / k ^ 2 := by
        field_simp
        ring
      rw [e3, le_div_iff₀ (by positivity)] at h10
      have h11 : 0 ≤ M := add_nonneg h2 h1
      have h12 : 0 ≤ u (k + 1) := hu _
      have h13 : (k + 1) * u (k + 1) * k ^ 2 ≤ M * k ^ 2 := by
        have h14 := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ k + 1 by linarith)
        nlinarith
      exact le_of_mul_le_mul_right h13 (by positivity)

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℝ}
  (S : Scheme μ ℱ H a)

theorem memLp_state (k : ℕ) (p : ENNReal) : MemLp (S.state k) p μ :=
  MemLp.of_bound ((S.stronglyMeasurable_state k).mono (ℱ.le k)).aestronglyMeasurable
    (S.stateBound k) (.of_forall (S.norm_state_le k))

theorem memLp_noise (k : ℕ) (p : ENNReal) : MemLp (S.noise k) p μ :=
  MemLp.of_bound ((S.adapted_noise k).mono (ℱ.le (k + 1))).aestronglyMeasurable S.noiseBound
    (.of_forall (S.norm_noise_le k))



theorem integral_inner_noise [CompleteSpace H] (k : ℕ) {F : Ω → H} (hF : StronglyMeasurable[ℱ k] F)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) : ∫ ω, ⟪F ω, S.noise k ω⟫ ∂μ = 0 := by
  have hi : Integrable (S.noise k) μ := (S.memLp_noise k 1).integrable le_rfl
  have hp : μ[fun ω => ⟪F ω, S.noise k ω⟫ | ℱ k] =ᵐ[μ] fun ω => ⟪F ω, μ[S.noise k | ℱ k] ω⟫ :=
    condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le k) hF hi C (.of_forall hC)
  rw [← integral_condExp (ℱ.le k), integral_congr_ae hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [S.centred k] with ω hω
  rw [hω]
  simp



theorem integral_sq_succ_le [CompleteSpace H] (k : ℕ) {c : ℝ}
    (hc : ∀ ω, ‖1 - (a + k + 1)⁻¹ • S.drift k ω‖ ≤ c) :
    ∫ ω, ‖S.state (k + 1) ω‖ ^ 2 ∂μ ≤
      c ^ 2 * ∫ ω, ‖S.state k ω‖ ^ 2 ∂μ + S.noiseBound ^ 2 * ((a + k + 1)⁻¹) ^ 2 := by
  set γ : ℝ := (a + k + 1)⁻¹
  set F : Ω → H := fun ω => (1 - γ • S.drift k ω) (S.state k ω) with hFdef
  have hFk : StronglyMeasurable[ℱ k] F := by
    have h3 : StronglyMeasurable[ℱ k] fun ω => 1 - γ • S.drift k ω :=
      stronglyMeasurable_const.sub ((S.adapted_drift k).const_smul γ)
    have h4 : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    exact h4.comp_stronglyMeasurable (h3.prodMk (S.stronglyMeasurable_state k))
  have hF1 (ω : Ω) : ‖F ω‖ ≤ c * ‖S.state k ω‖ := ContinuousLinearMap.le_of_opNorm_le _ (hc ω) _
  have hF2 (ω : Ω) : ‖F ω‖ ≤ c * S.stateBound k :=
    (hF1 ω).trans (mul_le_mul_of_nonneg_left (S.norm_state_le k ω) ((norm_nonneg _).trans (hc ω)))
  have hF : MemLp F 2 μ :=
    MemLp.of_bound (hFk.mono (ℱ.le k)).aestronglyMeasurable _ (.of_forall hF2)
  have hξ : MemLp (S.noise k) 2 μ := S.memLp_noise k 2
  have i1 : Integrable (fun ω => ‖F ω‖ ^ 2) μ := hF.norm.integrable_sq
  have i2 : Integrable (fun ω => ‖S.noise k ω‖ ^ 2) μ := hξ.norm.integrable_sq
  have i3 : Integrable (fun ω => ⟪F ω, S.noise k ω⟫) μ :=
    GaussianInterval.integrable_inner_of_memLp hF hξ
  have i4 : Integrable (fun ω => ‖S.state k ω‖ ^ 2) μ := (S.memLp_state k 2).norm.integrable_sq
  have e : (fun ω => ‖S.state (k + 1) ω‖ ^ 2) = fun ω =>
      (‖F ω‖ ^ 2 + (2 * γ) * ⟪F ω, S.noise k ω⟫) + γ ^ 2 * ‖S.noise k ω‖ ^ 2 := by
    funext ω
    rw [S.step, norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  have i5 : Integrable (fun ω => (2 * γ) * ⟪F ω, S.noise k ω⟫) μ := i3.const_mul _
  have i6 : Integrable (fun ω => ‖F ω‖ ^ 2 + (2 * γ) * ⟪F ω, S.noise k ω⟫) μ := i1.add i5
  have i7 : Integrable (fun ω => γ ^ 2 * ‖S.noise k ω‖ ^ 2) μ := i2.const_mul _
  rw [e, integral_add i6 i7, integral_add i1 i5, integral_const_mul, integral_const_mul,
    S.integral_inner_noise k hFk hF2, mul_zero, add_zero]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono i1 (i4.const_mul _) fun ω => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF1 ω) 2
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (integral_mono i2 (integrable_const (S.noiseBound ^ 2)) fun ω => ?_).trans (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (S.norm_noise_le k ω) 2



theorem exists_second_moment_le [CompleteSpace H] (ha : 0 ≤ a) {ρ : ℝ} (hρ : 1 / 2 < ρ) {N : ℕ}
    (hc : ∀ k ≥ N, ∀ ω, ‖1 - (a + k + 1)⁻¹ • S.drift k ω‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    ∃ M, 0 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → ∫ ω, ‖S.state k ω‖ ^ 2 ∂μ ≤ M / k := by
  have hd : 1 / 2 + ρ < 2 * ρ := by linarith
  refine exists_le_div (d := 1 / 2 + ρ) (C := S.noiseBound ^ 2) (by linarith)
    (fun k => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [eventually_coefficient_le ha hd, eventually_ge_atTop N, eventually_gt_atTop 0]
    with k h1 h2 h3
  have hk : (0 : ℝ) < k := by exact_mod_cast h3
  refine (S.integral_sq_succ_le k (hc k h2)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right h1 (integral_nonneg fun ω => sq_nonneg _)
  · rw [div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
    exact inv_anti₀ hk (by linarith)

end Scheme

end CovarianceLoss.LocalizedSampling
