import CovarianceLoss.MeanSquareLimit

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ℕ → Ω → H} {Θ : Ω → H} {G : ℕ → MeasurableSpace Ω}

omit [IsFiniteMeasure μ] in
theorem reverse_memLp (hX : MemLp (X 0) 2 μ)
    (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)]) (k : ℕ) :
    MemLp (X k) 2 μ := by
  induction k with
  | zero => exact hX
  | succ k ih => exact (ih.condExp (by norm_num)).ae_eq (hrev k).symm

theorem reverse_cross (hG : ∀ k, G k ≤ m₀) (hdec : Antitone G)
    (hX : MemLp (X 0) 2 μ) (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)])
    {i j : ℕ} (hij : i < j) (u v : H) :
    (∫ ω, ⟪u, X i ω - X (i + 1) ω⟫ * ⟪v, X j ω - X (j + 1) ω⟫ ∂μ) = 0 := by
  have hx := reverse_memLp hX hrev
  have had (k : ℕ) : AEStronglyMeasurable[G (k + 1)] (X (k + 1)) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr (hrev k).symm
  have hj : AEStronglyMeasurable[G (i + 1)] (X j) μ := by
    cases j with
    | zero => omega
    | succ j => exact (had j).mono (hdec hij)
  have hj' := (had j).mono (hdec (show i + 1 ≤ j + 1 by omega))
  have hw : MemLp (fun ω ↦ ⟪v, (X j - X (j + 1)) ω⟫ • u) 2 μ :=
    (((hx j).sub (hx (j + 1))).const_inner (𝕜 := ℝ) v).smul (memLp_const (p := ⊤) u)
  have h := residual_orthogonal (hG (i + 1)) (hx i) (hrev i) hw
    ((aestronglyMeasurable_const.inner (hj.sub hj')).smul_const u)
  simpa only [Pi.sub_apply, real_inner_smul_left, mul_comm] using h

theorem reverse_squared_error_sum (hG : ∀ k, G k ≤ m₀)
    (hX : MemLp (X 0) 2 μ) (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)])
    (hΘ : MemLp Θ 2 μ) (hmeas : ∀ k, AEStronglyMeasurable[G (k + 1)] Θ μ)
    (hlim : Tendsto (fun k ↦ ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    HasSum (fun k ↦ ∫ ω, ‖X k ω - X (k + 1) ω‖ ^ 2 ∂μ)
      (∫ ω, ‖X 0 ω - Θ ω‖ ^ 2 ∂μ) := by
  let e (k : ℕ) := ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ
  have he (k : ℕ) : (∫ ω, ‖X k ω - X (k + 1) ω‖ ^ 2 ∂μ) = e k - e (k + 1) :=
    squared_error (hG (k + 1)) (reverse_memLp hX hrev k) (hrev k) hΘ (hmeas k)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) _).2 ?_
  have ht : Tendsto (fun k ↦ e 0 - e k) atTop (𝓝 (e 0)) := by
    simpa only [sub_zero] using hlim.const_sub (e 0)
  refine ht.congr fun k ↦ ?_
  exact (Finset.sum_range_sub' e k).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ (he i).symm)

omit [IsFiniteMeasure μ] [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem mean_square_transfer {Y : ℕ → Ω → H}
    (hX : ∀ k, MemLp (X k) 2 μ) (hY : ∀ k, MemLp (Y k) 2 μ) (hΘ : MemLp Θ 2 μ)
    (hXY : Tendsto (fun k ↦ ∫ ω, ‖X k ω - Y k ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hYΘ : Tendsto (fun k ↦ ∫ ω, ‖Y k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have ht := (hXY.add hYΘ).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have h₁ := ((hX k).sub (hY k)).norm.integrable_sq
  have h₂ := ((hY k).sub hΘ).norm.integrable_sq
  simp only [Pi.sub_apply] at h₁ h₂
  have hsum : Integrable (fun ω ↦ ‖X k ω - Y k ω‖ ^ 2 + ‖Y k ω - Θ ω‖ ^ 2) μ := h₁.add h₂
  dsimp only
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  refine integral_mono (((hX k).sub hΘ).norm.integrable_sq) (hsum.const_mul 2) fun ω ↦ ?_
  have h := norm_add_le (X k ω - Y k ω) (Y k ω - Θ ω)
  rw [sub_add_sub_cancel] at h
  nlinarith [sq_nonneg (‖X k ω - Y k ω‖ - ‖Y k ω - Θ ω‖), norm_nonneg (X k ω - Θ ω)]

omit [IsFiniteMeasure μ] [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem vanishing_tail {Y : ℕ → Ω → H} (a : ℝ) (n : ℕ) (B : ℝ)
    (h : ∀ k, (∫ ω, ‖X k ω - Y k ω‖ ^ 2 ∂μ) ≤ B / (a + (n + k : ℕ) + 1)) :
    Tendsto (fun k ↦ ∫ ω, ‖X k ω - Y k ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ ↦ a + (n + k : ℕ) + 1) atTop atTop := by
    simp only [Nat.cast_add]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht.const_div_atTop B)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h

theorem reverse_weighted_sum (ℱ : Filtration ℕ m₀) (n : ℕ) (a : ℝ) (d : ℕ → Ω → ℝ)
    (hG : ∀ k, G k ≤ m₀) (hX : MemLp (X 0) 2 μ)
    (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)])
    (hΘ : MemLp Θ 2 μ) (hmeas : ∀ k, AEStronglyMeasurable[G (k + 1)] Θ μ)
    (hlim : Tendsto (fun k ↦ ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hstep : ∀ k, μ[fun ω ↦ ‖X k ω - X (k + 1) ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ d (n + k) ω / ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))) :
    HasSum (fun k : ℕ ↦ (∫ ω, d (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))) (∫ ω, ‖X 0 ω - Θ ω‖ ^ 2 ∂μ) := by
  refine (reverse_squared_error_sum hG hX hrev hΘ hmeas hlim).congr_fun fun k ↦ ?_
  rw [← integral_div]
  exact (integral_congr_ae (hstep k).symm).trans (integral_condExp (ℱ.le k))

theorem reverse_coupling_cost [TopologicalSpace.SeparableSpace H]
    (ℱ : Filtration ℕ m₀) (Q : ℕ → Ω → H) (n : ℕ) (a B : ℝ) (d : ℕ → Ω → ℝ)
    (hG : ∀ k, G k ≤ m₀) (hsub : ∀ k, (⨆ j, ℱ j) ≤ G (k + 1))
    (hX : MemLp (X 0) 2 μ) (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)])
    (hQ : ∀ k, Q (n + k) =ᵐ[μ] μ[X 0 | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Q (n + k) ω) atTop (𝓝 (Θ ω)))
    (htail : ∀ k, (∫ ω, ‖X k ω - Q (n + k) ω‖ ^ 2 ∂μ) ≤ B / (a + (n + k : ℕ) + 1))
    (hstep : ∀ k, μ[fun ω ↦ ‖X k ω - X (k + 1) ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ d (n + k) ω / ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)))
    (c : H) :
    (∫ ω, ‖Real.sqrt n • (Θ ω - c) - Real.sqrt n • (X 0 ω - c)‖ ^ 2 ∂μ) =
      n * ∑' k : ℕ, (∫ ω, d (n + k) ω ∂μ) /
        ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)) := by
  have he := terminal_condExp ℱ Q n Θ hQ hΘ
  have hΘ₂ : MemLp Θ 2 μ := (hX.condExp (by norm_num)).ae_eq he.symm
  have hm : AEStronglyMeasurable[⨆ j, ℱ j] Θ μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr he.symm
  have hlim := mean_square_transfer (Y := fun k ↦ Q (n + k)) (reverse_memLp hX hrev)
    (fun k ↦ (hX.condExp (by norm_num)).ae_eq (hQ k).symm) hΘ₂
    (vanishing_tail a n B htail) (feature_mean_square_limit ℱ Q n Θ hX hQ hΘ)
  have hs := reverse_weighted_sum ℱ n a d hG hX hrev hΘ₂
    (fun k ↦ hm.mono (hsub k)) hlim hstep
  rw [rescale_cost, hs.tsum_eq]

end CovarianceLoss.HilbertCoupling
