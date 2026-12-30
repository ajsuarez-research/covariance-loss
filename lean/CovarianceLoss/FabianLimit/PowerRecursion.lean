import CovarianceLoss.FabianLimit.PowerSteps
















namespace CovarianceLoss.FabianLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
def nextFiltration (𝒢 : Filtration ℕ m₀) : Filtration ℕ m₀ where
  seq k := 𝒢 (k + 1)
  mono' _ _ h := 𝒢.mono (Nat.succ_le_succ h)
  le' k := 𝒢.le (k + 1)






structure PowerRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (α β : ℝ) (U V T : ℕ → Ω → H)
    (D F : ℕ → Ω → H →L[ℝ] H) (Γ Φ Q₀ : H →L[ℝ] H) (t : H) : Prop where
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  coercive : ∃ b > 0, ∀ x, (b + betaPlus α β / 2) * ‖x‖ ^ 2 ≤ ⟪x, Γ x⟫
  measurable_state : ∀ n, 1 ≤ n → AEStronglyMeasurable (U n) μ
  measurable_drift : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (D n)
  measurable_multiplier : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (F n)
  measurable_innovation : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 (n + 1)] (V n)
  memLp_innovation : ∀ n, 1 ≤ n → MemLp (V n) 2 μ
  tendsto_drift : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 Γ)
  tendsto_multiplier : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 Φ)
  remainder : (∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 t)) ∨
    (∀ n, 1 ≤ n → Integrable (T n) μ) ∧ Tendsto (fun n => ∫ ω, ‖T n ω - t‖ ∂μ) atTop (𝓝 0)
  centred : ∀ n, 1 ≤ n → μ[V n | 𝒢 n] =ᵐ[μ] 0
  covariance_bounded : ∃ C, ∀ n, 1 ≤ n → ∀ u, ∀ᵐ ω ∂μ,
    |(μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, Q₀ u⟫| ≤ C * ‖u‖ ^ 2
  tendsto_covariance : ∀ u, ∀ᵐ ω ∂μ,
    Tendsto (fun n => (μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω) atTop (𝓝 ⟪u, Q₀ u⟫)
  lindeberg : (∀ r > 0, Tendsto (fun j : ℕ =>
      ∫ ω in {ω | r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2}, ‖V j ω‖ ^ 2 ∂μ) atTop (𝓝 0)) ∨
    α = 1 ∧ ∀ r > 0, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
      ∫ ω in {ω | r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2}, ‖V j ω‖ ^ 2 ∂μ) atTop (𝓝 0)
  recursion : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, U (n + 1) ω = U n ω - (n : ℝ) ^ (-α) • D n ω (U n ω) +
    (n : ℝ) ^ (-(α + β) / 2) • F n ω (V n ω) + (n : ℝ) ^ (-α - β / 2) • T n ω

theorem sum_Icc_one_eq (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Icc 1 n, f j = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]



theorem condExp_norm_sq_le_of_forall [FiniteDimensional ℝ H] {m : MeasurableSpace Ω} {X : Ω → H}
    (hX : MemLp X 2 μ) {Q₀ : H →L[ℝ] H} {C : ℝ}
    (h : ∀ u, ∀ᵐ ω ∂μ, |(μ[fun ω => ⟪u, X ω⟫ ^ 2 | m]) ω - ⟪u, Q₀ u⟫| ≤ C * ‖u‖ ^ 2) :
    μ[fun ω => ‖X ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ =>
      ∑ i, (⟪stdOrthonormalBasis ℝ H i, Q₀ (stdOrthonormalBasis ℝ H i)⟫ + C) := by
  set e := stdOrthonormalBasis ℝ H
  have h1 : (fun ω => ‖X ω‖ ^ 2) = ∑ i, fun ω => ⟪e i, X ω⟫ ^ 2 := by
    funext ω
    rw [Finset.sum_apply, ← e.sum_sq_norm_inner_right (X ω)]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h2 := condExp_finsetSum (m := m) (μ := μ) (s := univ)
    (f := fun i ω => ⟪e i, X ω⟫ ^ 2) fun i _ => (hX.const_inner (e i)).integrable_sq
  rw [← h1] at h2
  filter_upwards [h2, ae_all_iff.2 fun i => h (e i)] with ω h3 h4
  rw [h3, Finset.sum_apply]
  refine sum_le_sum fun i _ => ?_
  have h5 := (abs_le.1 (h4 i)).2
  rw [e.orthonormal.1 i] at h5
  linarith

namespace PowerRecursion

variable {𝒢 : Filtration ℕ m₀} {α β : ℝ} {U V T : ℕ → Ω → H} {D F : ℕ → Ω → H →L[ℝ] H}
  {Γ Φ Q₀ M : H →L[ℝ] H} {t w : H}

 
theorem negligibleForcing (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) {r : ℝ} (hr : 0 < r) :
    NegligibleForcing (powerStep α) fun k =>
      ∫ ω in {ω | r ≤ powerStep α k * ‖V (k + 1) ω‖ ^ 2}, ‖V (k + 1) ω‖ ^ 2 ∂μ := by
  have e (k : ℕ) : {ω | r ≤ powerStep α k * ‖V (k + 1) ω‖ ^ 2} =
      {ω | r * ((k + 1 : ℕ) : ℝ) ^ α ≤ ‖V (k + 1) ω‖ ^ 2} := by
    ext ω
    have h1 := rpow_mul_powerStep α k
    have h2 : 0 < ((k : ℝ) + 1) ^ α := Real.rpow_pos_of_pos (by positivity) _
    have h3 : powerStep α k = (((k : ℝ) + 1) ^ α)⁻¹ := eq_inv_of_mul_eq_one_left h1
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
    rw [h3, inv_mul_eq_div, le_div_iff₀ h2]
  simp_rw [e]
  rcases h.lindeberg with hL | ⟨rfl, hL⟩
  · exact Or.inl ((hL r hr).comp (tendsto_add_atTop_nat 1))
  · refine Or.inr ⟨powerStep_one, (hL r hr).congr fun n => ?_⟩
    rw [sum_Icc_one_eq]

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ H]

 
theorem innovations (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) :
    Innovations μ (nextFiltration 𝒢) (powerStep α) (fun k => V (k + 1)) Q₀ := by
  obtain ⟨C, hC⟩ := h.covariance_bounded
  refine
    { measurable := fun k => h.measurable_innovation (k + 1) (by omega)
      memLp := fun k => h.memLp_innovation (k + 1) (by omega)
      centred := fun k => h.centred (k + 1) (by omega)
      moment_le := ⟨_, fun k => condExp_norm_sq_le_of_forall
        (h.memLp_innovation (k + 1) (by omega)) (hC (k + 1) (by omega))⟩
      variance := fun u => ?_
      lindeberg := fun r hr => h.negligibleForcing hr }
  have h1 : Tendsto (fun k => ∫ ω, |(μ[fun ω => ⟪u, V (k + 1) ω⟫ ^ 2 | 𝒢 (k + 1)]) ω -
      ⟪u, Q₀ u⟫| ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * ‖u‖ ^ 2)
      (fun k => (integrable_condExp.sub (integrable_const _)).abs.1) (integrable_const _)
      (fun k => ?_) ?_
    · filter_upwards [hC (k + 1) (by omega) u] with ω hω
      rwa [Real.norm_eq_abs, abs_abs]
    · filter_upwards [h.tendsto_covariance u] with ω hω
      have h2 := ((hω.comp (tendsto_add_atTop_nat 1)).sub_const ⟪u, Q₀ u⟫).abs
      rw [sub_self, abs_zero] at h2
      exact h2
  rw [integral_zero] at h1
  exact h1

end PowerRecursion

section Normalization

 
theorem normalized_step {x y z τ : H} {r a p c q₁ q₂ s : ℝ} (h1 : a * q₁ = s) (h2 : a * q₂ = p)
    (h3 : p * c = 1) : (r * a) • (x - p • y + q₁ • z + q₂ • τ) =
      a • x - p • (r • (a • y) - (c * (r - 1)) • (a • x)) + s • (r • z) + p • (r • τ) := by
  match_scalars
  · linear_combination (-(r - 1) * a) * h3
  · ring
  · linear_combination r * h1
  · linear_combination r * h2

omit [InnerProductSpace ℝ H] in
theorem tendsto_stepRatio_smul [NormedSpace ℝ H] (s : ℝ) {A : ℕ → H} {a : H}
    (h : Tendsto A atTop (𝓝 a)) : Tendsto (fun k => stepRatio s k • A (k + 1)) atTop (𝓝 a) := by
  simpa using (tendsto_stepRatio s).smul (h.comp (tendsto_add_atTop_nat 1))

theorem tendsto_normalized_drift {α : ℝ} (h1 : α ≤ 1) (β : ℝ) {A : ℕ → H →L[ℝ] H}
    {Γ : H →L[ℝ] H} (h : Tendsto A atTop (𝓝 Γ)) :
    Tendsto (fun k : ℕ => stepRatio (β / 2) k • A (k + 1) -
      (((k : ℝ) + 1) ^ α * (stepRatio (β / 2) k - 1)) • (1 : H →L[ℝ] H)) atTop
      (𝓝 (Γ - (betaPlus α β / 2) • (1 : H →L[ℝ] H))) :=
  (tendsto_stepRatio_smul (β / 2) h).sub ((tendsto_drift_shift h1 β).smul_const _)

 
theorem tendsto_integral_normalized_remainder [IsProbabilityMeasure μ] (s : ℝ) {T : ℕ → Ω → H}
    {t : H} (hTi : ∀ n, 1 ≤ n → Integrable (T n) μ)
    (hT : Tendsto (fun n => ∫ ω, ‖T n ω - t‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, ‖stepRatio s k • T (k + 1) ω - t‖ ∂μ) atTop (𝓝 0) := by
  have hr := tendsto_stepRatio s
  have hTi' (k : ℕ) : Integrable (T (k + 1)) μ := hTi (k + 1) (by omega)
  have h1 : Tendsto (fun k => stepRatio s k * ∫ ω, ‖T (k + 1) ω - t‖ ∂μ +
      |stepRatio s k - 1| * ‖t‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => |stepRatio s k - 1|) atTop (𝓝 0) := by
      simpa using (hr.sub_const 1).abs
    simpa using (hr.mul (hT.comp (tendsto_add_atTop_nat 1))).add (h2.mul_const ‖t‖)
  refine squeeze_zero (fun k => integral_nonneg fun ω => norm_nonneg _) (fun k => ?_) h1
  have i1 : Integrable (fun ω => ‖T (k + 1) ω - t‖) μ := ((hTi' k).sub (integrable_const t)).norm
  have h3 (ω : Ω) : ‖stepRatio s k • T (k + 1) ω - t‖ ≤
      stepRatio s k * ‖T (k + 1) ω - t‖ + |stepRatio s k - 1| * ‖t‖ := by
    have e : stepRatio s k • T (k + 1) ω - t =
        stepRatio s k • (T (k + 1) ω - t) + (stepRatio s k - 1) • t := by module
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (stepRatio_pos _ _).le, Real.norm_eq_abs]
  refine (integral_mono (((hTi' k).smul _).sub (integrable_const t)).norm
    ((i1.const_mul _).add (integrable_const _)) h3).trans_eq ?_
  rw [integral_add' (i1.const_mul _) (integrable_const _), integral_const_mul]
  simp

 
theorem normalized_recursion (α β : ℝ) (k : ℕ) {u u' v τ : H} {D F : H →L[ℝ] H}
    (h : u' = u - ((k + 1 : ℕ) : ℝ) ^ (-α) • D u + ((k + 1 : ℕ) : ℝ) ^ (-(α + β) / 2) • F v +
      ((k + 1 : ℕ) : ℝ) ^ (-α - β / 2) • τ) :
    (((k + 1 : ℕ) : ℝ) + 1) ^ (β / 2) • u' = ((k : ℝ) + 1) ^ (β / 2) • u -
      powerStep α k • (stepRatio (β / 2) k • D -
        (((k : ℝ) + 1) ^ α * (stepRatio (β / 2) k - 1)) • (1 : H →L[ℝ] H))
          (((k : ℝ) + 1) ^ (β / 2) • u) +
      √(powerStep α k) • (stepRatio (β / 2) k • F) v + powerStep α k • stepRatio (β / 2) k • τ := by
  have e1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have e2 : (((k + 1 : ℕ) : ℝ) + 1) ^ (β / 2) =
      stepRatio (β / 2) k * ((k : ℝ) + 1) ^ (β / 2) := by
    rw [← rpow_succ_eq, e1]
    congr 1
    ring
  have e3 (r c a : ℝ) : (r • D - c • (1 : H →L[ℝ] H)) (a • u) = r • (a • D u) - c • (a • u) := by
    rw [← map_smul]
    rfl
  rw [e2, h, e1, e3]
  exact normalized_step (rpow_mul_noise_weight α β k) (rpow_mul_remainder_weight α β k)
    (rpow_mul_powerStep α k)

end Normalization

namespace PowerRecursion

variable {𝒢 : Filtration ℕ m₀} {α β : ℝ} {U V T : ℕ → Ω → H} {D F : ℕ → Ω → H →L[ℝ] H}
  {Γ Φ Q₀ M : H →L[ℝ] H} {t w : H} [IsProbabilityMeasure μ] [FiniteDimensional ℝ H]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] in
theorem coercive_shift (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) :
    ∃ b > 0, ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, (Γ - (betaPlus α β / 2) • (1 : H →L[ℝ] H)) x⟫ := by
  obtain ⟨b, hb, hB⟩ := h.coercive
  refine ⟨b, hb, fun x => ?_⟩
  have e : (Γ - (betaPlus α β / 2) • (1 : H →L[ℝ] H)) x = Γ x - (betaPlus α β / 2) • x := by simp
  rw [e, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [hB x]

omit [FiniteDimensional ℝ H] in
theorem normalized_remainder (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) :
    (∀ᵐ ω ∂μ, Tendsto (fun k => stepRatio (β / 2) k • T (k + 1) ω) atTop (𝓝 t)) ∨
      (∀ k, Integrable (fun ω => stepRatio (β / 2) k • T (k + 1) ω) μ) ∧
        Tendsto (fun k => ∫ ω, ‖stepRatio (β / 2) k • T (k + 1) ω - t‖ ∂μ) atTop (𝓝 0) :=
  h.remainder.imp (fun hT => hT.mono fun _ hω => tendsto_stepRatio_smul (β / 2) hω)
    fun hT => ⟨fun k => (hT.1 (k + 1) (by omega)).smul _,
      tendsto_integral_normalized_remainder (β / 2) hT.1 hT.2⟩

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] in
theorem stronglyMeasurable_normalized_drift (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t)
    (r c : ℝ) (k : ℕ) :
    StronglyMeasurable[𝒢 (k + 1)] fun ω => r • D (k + 1) ω - c • (1 : H →L[ℝ] H) :=
  ((h.measurable_drift (k + 1) (by omega)).const_smul r).sub stronglyMeasurable_const

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] in
theorem stronglyMeasurable_normalized_multiplier (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t)
    (r : ℝ) (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] fun ω => r • F (k + 1) ω :=
  (h.measurable_multiplier (k + 1) (by omega)).const_smul r

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ H] in
theorem aestronglyMeasurable_normalized_state (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t)
    (r : ℝ) (k : ℕ) : AEStronglyMeasurable (fun ω => r • U (k + 1) ω) μ :=
  (h.measurable_state (k + 1) (by omega)).const_smul r



theorem scaledRecursion (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) :
    ScaledRecursion μ (nextFiltration 𝒢) (powerStep α)
      (fun k ω => ((k : ℝ) + 1) ^ (β / 2) • U (k + 1) ω) (fun k => V (k + 1))
      (fun k ω => stepRatio (β / 2) k • T (k + 1) ω)
      (fun k ω => stepRatio (β / 2) k • D (k + 1) ω -
        (((k : ℝ) + 1) ^ α * (stepRatio (β / 2) k - 1)) • (1 : H →L[ℝ] H))
      (fun k ω => stepRatio (β / 2) k • F (k + 1) ω) (Γ - (betaPlus α β / 2) • (1 : H →L[ℝ] H))
      Φ Q₀ t where
  steps := stepSizes_powerStep h.alpha_pos h.alpha_le_one
  coercive := h.coercive_shift
  innovations := h.innovations
  measurable_state k := h.aestronglyMeasurable_normalized_state _ k
  measurable_drift k := h.stronglyMeasurable_normalized_drift _ _ k
  measurable_multiplier k := h.stronglyMeasurable_normalized_multiplier _ k
  tendsto_drift := h.tendsto_drift.mono fun _ hω => tendsto_normalized_drift h.alpha_le_one β hω
  tendsto_multiplier := h.tendsto_multiplier.mono fun _ hω => tendsto_stepRatio_smul (β / 2) hω
  remainder := h.normalized_remainder
  step k := (h.recursion (k + 1) (by omega)).mono fun _ hω => normalized_recursion α β k hω




theorem tendstoInDistribution [MeasurableSpace H] [BorelSpace H]
    (h : PowerRecursion μ 𝒢 α β U V T D F Γ Φ Q₀ t) (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint (Γ - (betaPlus α β / 2) • 1) v)⟫ +
      ⟪ContinuousLinearMap.adjoint (Γ - (betaPlus α β / 2) • 1) v, M v⟫ =
        ⟪v, (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) v⟫)
    (hw : (Γ - (betaPlus α β / 2) • (1 : H →L[ℝ] H)) w = t)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → H}
    (hY : AEMeasurable Y P')
    (hYc : ∀ u, charFun (P'.map Y) u = (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)) :
    TendstoInDistribution (fun (k : ℕ) ω => ((k : ℝ) + 1) ^ (β / 2) • U (k + 1) ω) atTop
      (fun ω' => Y ω' + w) (fun _ => μ) P' :=
  h.scaledRecursion.tendstoInDistribution hM hlyap hw hY hYc

end PowerRecursion

end CovarianceLoss.FabianLimit
