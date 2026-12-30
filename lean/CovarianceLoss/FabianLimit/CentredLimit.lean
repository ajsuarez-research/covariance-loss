import CovarianceLoss.FabianLimit.CharacteristicStep
import CovarianceLoss.Intervention.DeficitTrace

















namespace CovarianceLoss.FabianLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]




structure CentredRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (γ : ℕ → ℝ) (Z ξ : ℕ → Ω → H)
    (D : ℕ → Ω → H →L[ℝ] H) (B S : H →L[ℝ] H) (b : ℝ) : Prop where
  steps : StepSizes γ
  pos : 0 < b
  coercive : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫
  start : ∀ ω, Z 0 ω = 0
  step : ∀ n ω, Z (n + 1) ω = Z n ω - γ n • D n ω (Z n ω) + √(γ n) • ξ n ω
  measurable_drift : ∀ n, StronglyMeasurable[𝒢 n] (D n)
  drift_close : ∀ n ω, ‖D n ω - B‖ ≤ b / 2
  tendsto_drift : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 B)
  measurable_noise : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (ξ n)
  memLp_noise : ∀ n, MemLp (ξ n) 2 μ
  centred : ∀ n, μ[ξ n | 𝒢 n] =ᵐ[μ] 0
  moment : ∃ K, ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ K
  variance : ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ n u,
    ∫ ω, |(μ[fun ω => ⟪u, ξ n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, S u⟫| ∂μ ≤ κ n * ‖u‖ ^ 2
  lindeberg : ∀ r > 0, NegligibleForcing γ fun n =>
    ∫ ω in {ω | r ≤ γ n * ‖ξ n ω‖ ^ 2}, ‖ξ n ω‖ ^ 2 ∂μ



theorem abs_gaussian_step_le [CompleteSpace H] {B S M : H →L[ℝ] H} (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    (hS : ∀ v, 0 ≤ ⟪v, S v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint B v)⟫ +
      ⟪ContinuousLinearMap.adjoint B v, M v⟫ = ⟪v, S v⟫) {γ R : ℝ} (hγ : 0 ≤ γ)
    (hγR : γ * (‖S‖ * R ^ 2) ≤ 1) {u : H} (hu : ‖u‖ ≤ R) :
    |Real.exp (-(⟪u, M u⟫ / 2)) - (1 - γ / 2 * ⟪u, S u⟫) *
        Real.exp (-(⟪u - γ • ContinuousLinearMap.adjoint B u,
          M (u - γ • ContinuousLinearMap.adjoint B u)⟫ / 2))| ≤
      γ * (γ * (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)) * ‖u‖ := by
  set w : H := ContinuousLinearMap.adjoint B u with hw
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hq (T : H →L[ℝ] H) (v : H) : ⟪v, T v⟫ ≤ ‖T‖ * ‖v‖ ^ 2 := by
    calc ⟪v, T v⟫ ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
      _ = ‖T‖ * ‖v‖ ^ 2 := by ring
  have hu2 : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hs1 : ⟪u, S u⟫ ≤ ‖S‖ * ‖u‖ ^ 2 := hq S u
  have hs2 : ⟪u, S u⟫ ≤ ‖S‖ * R ^ 2 := hs1.trans (mul_le_mul_of_nonneg_left hu2 (norm_nonneg _))
  have hγs : γ / 2 * ⟪u, S u⟫ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs2 hγ
    nlinarith [mul_nonneg hγ (hS u)]
  have hwn : ‖w‖ ≤ ‖B‖ * ‖u‖ := by
    have := (ContinuousLinearMap.adjoint B).le_opNorm u
    rwa [LinearIsometryEquiv.norm_map] at this
  have he : ⟪u - γ • w, M (u - γ • w)⟫ = ⟪u, M u⟫ - γ * ⟪u, S u⟫ + γ ^ 2 * ⟪w, M w⟫ := by
    rw [← hlyap u, ← hw, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [he]
  refine (abs_exp_step_le (hM u) (hS u) (hM w) hγ hγs).trans ?_
  have h1 : ⟪u, S u⟫ ^ 2 ≤ ‖S‖ ^ 2 * R ^ 3 * ‖u‖ := by
    calc ⟪u, S u⟫ ^ 2 ≤ (‖S‖ * R ^ 2) * (‖S‖ * ‖u‖ ^ 2) := by
          rw [sq]
          exact mul_le_mul hs2 hs1 (hS u) (by positivity)
      _ = ‖S‖ ^ 2 * R ^ 2 * (‖u‖ * ‖u‖) := by ring
      _ ≤ ‖S‖ ^ 2 * R ^ 2 * (R * ‖u‖) := by gcongr
      _ = ‖S‖ ^ 2 * R ^ 3 * ‖u‖ := by ring
  have h2 : ⟪w, M w⟫ ≤ ‖M‖ * ‖B‖ ^ 2 * R * ‖u‖ := by
    calc ⟪w, M w⟫ ≤ ‖M‖ * ‖w‖ ^ 2 := hq M w
      _ ≤ ‖M‖ * (‖B‖ * ‖u‖) ^ 2 := by gcongr
      _ = ‖M‖ * ‖B‖ ^ 2 * (‖u‖ * ‖u‖) := by ring
      _ ≤ ‖M‖ * ‖B‖ ^ 2 * (R * ‖u‖) := by gcongr
      _ = ‖M‖ * ‖B‖ ^ 2 * R * ‖u‖ := by ring
  calc γ ^ 2 * (⟪u, S u⟫ ^ 2 / 4 + ⟪w, M w⟫ / 2)
      ≤ γ ^ 2 * (‖S‖ ^ 2 * R ^ 3 * ‖u‖ / 4 + ‖M‖ * ‖B‖ ^ 2 * R * ‖u‖ / 2) := by gcongr
    _ = γ * (γ * (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)) * ‖u‖ := by ring

namespace CentredRecursion

variable {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {Z ξ : ℕ → Ω → H} {D : ℕ → Ω → H →L[ℝ] H}
  {B S M : H →L[ℝ] H} {b : ℝ}

theorem stronglyMeasurable (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (Z n) := by
  induction n with
  | zero =>
    have e : Z 0 = fun _ => 0 := funext h.start
    rw [e]
    exact stronglyMeasurable_const
  | succ n ih =>
    have hc : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    have h1 : StronglyMeasurable[𝒢 n] fun ω => Z n ω - γ n • D n ω (Z n ω) :=
      ih.sub ((hc.comp_stronglyMeasurable ((h.measurable_drift n).prodMk ih)).const_smul _)
    have e : Z (n + 1) = fun ω => Z n ω - γ n • D n ω (Z n ω) + √(γ n) • ξ n ω :=
      funext (h.step n)
    rw [e]
    exact (h1.mono (𝒢.mono n.le_succ)).add ((h.measurable_noise n).const_smul _)

 
theorem stronglyMeasurable_position (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) :
    StronglyMeasurable[𝒢 n] fun ω => (1 - γ n • D n ω) (Z n ω) := by
  have hc : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  have h1 : StronglyMeasurable[𝒢 n] fun ω => 1 - γ n • D n ω :=
    stronglyMeasurable_const.sub ((h.measurable_drift n).const_smul (γ n))
  exact hc.comp_stronglyMeasurable (h1.prodMk (h.stronglyMeasurable n))

theorem step' (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) (ω : Ω) :
    Z (n + 1) ω = (1 - γ n • D n ω) (Z n ω) + √(γ n) • ξ n ω := by
  rw [h.step]
  simp

theorem norm_drift_le (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) (ω : Ω) :
    ‖D n ω‖ ≤ ‖B‖ + b / 2 := by
  calc ‖D n ω‖ = ‖B + (D n ω - B)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B‖ + b / 2 := (norm_add_le _ _).trans (by linarith [h.drift_close n ω])

theorem memLp_position (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) {n : ℕ} (hZ : MemLp (Z n) 2 μ) :
    MemLp (fun ω => (1 - γ n • D n ω) (Z n ω)) 2 μ := by
  refine MemLp.of_le_mul (c := 1 + γ n * (‖B‖ + b / 2)) hZ
    ((h.stronglyMeasurable_position n).mono (𝒢.le n)).aestronglyMeasurable (.of_forall fun ω => ?_)
  refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_sub_le _ _).trans ?_) _
  refine add_le_add ContinuousLinearMap.norm_id_le ?_
  rw [norm_smul, Real.norm_of_nonneg (h.steps.nonneg n)]
  exact mul_le_mul_of_nonneg_left (h.norm_drift_le n ω) (h.steps.nonneg n)

theorem memLp (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) : MemLp (Z n) 2 μ := by
  induction n with
  | zero =>
    have e : Z 0 = 0 := funext h.start
    rw [e]
    exact MemLp.zero
  | succ n ih =>
    have e : Z (n + 1) = fun ω => (1 - γ n • D n ω) (Z n ω) + √(γ n) • ξ n ω :=
      funext (h.step' n)
    rw [e]
    exact (h.memLp_position ih).add ((h.memLp_noise n).const_smul _)

 
theorem eventually_contraction (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) :
    ∀ᶠ n in atTop, (∀ ω, ‖1 - γ n • D n ω‖ ≤ 1 - b / 4 * γ n) ∧
      ‖1 - γ n • B‖ ≤ 1 - b / 4 * γ n := by
  filter_upwards [eventually_norm_one_sub_smul_le h.pos h.coercive h.steps] with n hn
  exact ⟨fun ω => hn _ (h.drift_close n ω), hn B (by simpa using (half_pos h.pos).le)⟩

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem eventually_integral_sq_le (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) :
    ∀ᶠ n in atTop, ∫ ω, ‖Z (n + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b / 4 * γ n) * ∫ ω, ‖Z n ω‖ ^ 2 ∂μ + γ n * ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
  filter_upwards [h.eventually_contraction] with n hn
  have hγ := h.steps.nonneg n
  set F : Ω → H := fun ω => (1 - γ n • D n ω) (Z n ω) with hFdef
  have hF : MemLp F 2 μ := h.memLp_position (h.memLp n)
  have hξ := h.memLp_noise n
  have i1 : Integrable (fun ω => ‖F ω‖ ^ 2) μ := hF.norm.integrable_sq
  have i2 : Integrable (fun ω => ‖ξ n ω‖ ^ 2) μ := hξ.norm.integrable_sq
  have i3 : Integrable (fun ω => ⟪F ω, ξ n ω⟫) μ := integrable_inner_of_memLp hF hξ
  have i4 : Integrable (fun ω => ‖Z n ω‖ ^ 2) μ := (h.memLp n).norm.integrable_sq
  have h0 : ∫ ω, ⟪F ω, ξ n ω⟫ ∂μ = 0 :=
    Intervention.integral_inner_eq_zero (𝒢.le n) (h.stronglyMeasurable_position n)
      (hξ.integrable one_le_two) i3 (h.centred n)
  have e (ω : Ω) : ‖Z (n + 1) ω‖ ^ 2 =
      ‖F ω‖ ^ 2 + 2 * √(γ n) * ⟪F ω, ξ n ω⟫ + γ n * ‖ξ n ω‖ ^ 2 := by
    rw [h.step', norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hγ]
    ring
  have h1 : 0 ≤ 1 - b / 4 * γ n := (norm_nonneg _).trans hn.2
  have h2 : 1 - b / 4 * γ n ≤ 1 := by
    have := mul_nonneg (by linarith [h.pos] : 0 ≤ b / 4) hγ
    linarith
  have h3 : ∫ ω, ‖F ω‖ ^ 2 ∂μ ≤ (1 - b / 4 * γ n) * ∫ ω, ‖Z n ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono i1 (i4.const_mul _) fun ω => ?_
    have h4 : ‖F ω‖ ≤ (1 - b / 4 * γ n) * ‖Z n ω‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hn.1 ω) _
    calc ‖F ω‖ ^ 2 ≤ ((1 - b / 4 * γ n) * ‖Z n ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = (1 - b / 4 * γ n) * ((1 - b / 4 * γ n) * ‖Z n ω‖ ^ 2) := by ring
      _ ≤ (1 - b / 4 * γ n) * ‖Z n ω‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ h1
        exact mul_le_of_le_one_left (sq_nonneg _) h2
  have i5 : Integrable (fun ω => ‖F ω‖ ^ 2 + 2 * √(γ n) * ⟪F ω, ξ n ω⟫) μ :=
    i1.add (i3.const_mul _)
  simp_rw [e]
  rw [integral_add i5 (i2.const_mul _), integral_add i1 (i3.const_mul _), integral_const_mul,
    integral_const_mul, h0, mul_zero, add_zero]
  linarith

 
theorem exists_moment_bound (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) :
    ∃ C, ∀ n, ∫ ω, ‖Z n ω‖ ^ 2 ∂μ ≤ C := by
  obtain ⟨K, hK⟩ := h.moment
  have hb : 0 < b / 4 := by linarith [h.pos]
  refine exists_bound_of_contraction (p := fun n => b / 4 * γ n) (K := K / (b / 4)) ?_ ?_
  · filter_upwards [h.steps.eventually_mul_le (b / 4) one_pos] with n hn
    exact ⟨mul_nonneg hb.le (h.steps.nonneg n), by linarith⟩
  · filter_upwards [h.eventually_integral_sq_le] with n hn
    refine hn.trans (add_le_add le_rfl ?_)
    calc γ n * ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ γ n * K :=
          mul_le_mul_of_nonneg_left (hK n) (h.steps.nonneg n)
      _ = b / 4 * γ n * (K / (b / 4)) := by
        rw [mul_comm (b / 4), mul_assoc, mul_div_cancel₀ _ hb.ne']

omit [CompleteSpace H] in
theorem integrable_drift_error (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (n : ℕ) :
    Integrable (fun ω => ‖D n ω - B‖ * ‖Z n ω‖) μ := by
  have h1 : AEStronglyMeasurable (fun ω => ‖D n ω - B‖) μ :=
    (((h.measurable_drift n).mono (𝒢.le n)).sub stronglyMeasurable_const).norm.aestronglyMeasurable
  refine ((h.memLp n).integrable one_le_two).norm.bdd_mul h1 (c := b / 2) (.of_forall fun ω => ?_)
  rw [norm_norm]
  exact h.drift_close n ω

 
theorem tendsto_drift_error (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) :
    Tendsto (fun n => ∫ ω, ‖D n ω - B‖ * ‖Z n ω‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.exists_moment_bound
  have h1 (n : ℕ) : AEStronglyMeasurable (fun ω => ‖D n ω - B‖) μ :=
    (((h.measurable_drift n).mono (𝒢.le n)).sub stronglyMeasurable_const).norm.aestronglyMeasurable
  have h2 : Tendsto (fun n => ∫ ω, ‖D n ω - B‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ∫ ω, ‖D n ω - B‖ ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (b / 2) ^ 2)
        (fun n => (h1 n).pow 2) (integrable_const _) (fun n => .of_forall fun ω => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (h.drift_close n ω) 2
      · filter_upwards [h.tendsto_drift] with ω hω
        have h4 : Tendsto (fun n => ‖D n ω - B‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.1 hω
        simpa using h4.pow 2
    simpa using h3
  have h5 : Tendsto (fun n => √(∫ ω, ‖D n ω - B‖ ^ 2 ∂μ) * √C) atTop (𝓝 0) := by
    simpa using (h2.sqrt).mul_const √C
  refine squeeze_zero (fun n => integral_nonneg fun ω => by positivity) (fun n => ?_) h5
  have h6 : MemLp (fun ω => ‖D n ω - B‖) 2 μ :=
    MemLp.of_bound (h1 n) (b / 2) (.of_forall fun ω => by
      rw [norm_norm]
      exact h.drift_close n ω)
  have h7 := Intervention.integral_norm_mul_norm_le h6 (h.memLp n).norm
  simp only [norm_norm] at h7
  exact h7.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC n)) (Real.sqrt_nonneg _))

omit [CompleteSpace H] in
 
theorem covariance_nonneg (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (u : H) : 0 ≤ ⟪u, S u⟫ := by
  obtain ⟨κ, hκ, hle⟩ := h.variance
  have h1 : Tendsto (fun n => κ n * ‖u‖ ^ 2) atTop (𝓝 0) := by
    simpa using hκ.mul_const (‖u‖ ^ 2)
  have h2 (n : ℕ) : -⟪u, S u⟫ ≤ κ n * ‖u‖ ^ 2 := by
    refine le_trans ?_ (hle n u)
    have h3 : 0 ≤ᵐ[μ] μ[fun ω => ⟪u, ξ n ω⟫ ^ 2 | 𝒢 n] :=
      condExp_nonneg (.of_forall fun ω => sq_nonneg _)
    have h4 : ∫ _, -⟪u, S u⟫ ∂μ = -⟪u, S u⟫ := by simp
    rw [← h4]
    refine integral_mono_ae (integrable_const _)
      (integrable_condExp.sub (integrable_const _)).abs ?_
    filter_upwards [h3] with ω hω
    have h5 : (0 : ℝ) ≤ (μ[fun ω => ⟪u, ξ n ω⟫ ^ 2 | 𝒢 n]) ω := hω
    refine le_trans ?_ (le_abs_self _)
    linarith
  have := ge_of_tendsto' h1 h2
  linarith



noncomputable def stepError (μ : Measure Ω) (γ : ℕ → ℝ) (Z ξ : ℕ → Ω → H)
    (D : ℕ → Ω → H →L[ℝ] H) (B S M : H →L[ℝ] H) (κ : ℕ → ℝ) (R : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ‖D n ω - B‖ * ‖Z n ω‖ ∂μ + R / 2 * |κ n| +
    4 * R * ∫ ω, ‖ξ n ω‖ ^ 2 * min 1 (√(γ n) * R * ‖ξ n ω‖) ∂μ +
    γ n * (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem stepError_nonneg (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (κ : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) : 0 ≤ stepError μ γ Z ξ D B S M κ R n := by
  have h1 : 0 ≤ ∫ ω, ‖D n ω - B‖ * ‖Z n ω‖ ∂μ := integral_nonneg fun ω => by positivity
  have h2 : 0 ≤ ∫ ω, ‖ξ n ω‖ ^ 2 * min 1 (√(γ n) * R * ‖ξ n ω‖) ∂μ :=
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity))
  have h3 := h.steps.nonneg n
  unfold stepError
  positivity

theorem negligibleForcing_stepError (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) {R : ℝ} (hR : 0 ≤ R) :
    NegligibleForcing γ (stepError μ γ Z ξ D B S M κ R) := by
  obtain ⟨K, hK⟩ := h.moment
  have h1 : Tendsto (fun n => R / 2 * |κ n|) atTop (𝓝 0) := by
    simpa using hκ.abs.const_mul (R / 2)
  have h2 : Tendsto (fun n => γ n * (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)) atTop (𝓝 0) := by
    simpa using h.steps.tendsto_zero.mul_const (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)
  exact (((NegligibleForcing.of_tendsto h.tendsto_drift_error).add (.of_tendsto h1)).add
    ((negligibleForcing_truncated h.steps.nonneg h.memLp_noise hK h.lindeberg hR).const_mul
      (4 * R))).add (.of_tendsto h2)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] [CompleteSpace H] in
 
theorem norm_sub_le_of_step {φ' φ g g' c : ℂ} {a₁ a₂ a₃ : ℝ} (h1 : ‖φ' - c * φ‖ ≤ a₁)
    (h2 : ‖φ - g'‖ ≤ a₂) (hc : ‖c‖ ≤ 1) (h3 : ‖g - c * g'‖ ≤ a₃) :
    ‖φ' - g‖ ≤ a₁ + a₂ + a₃ := by
  have e : φ' - g = (φ' - c * φ) + c * (φ - g') - (g - c * g') := by ring
  have h4 : ‖c * (φ - g')‖ ≤ a₂ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h2
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h4)) h3)

 
theorem noise_error_le {γ κ R x I J V : ℝ} (hγ : 0 ≤ γ) (hV : V ≤ κ * x ^ 2) (hJ : J ≤ x ^ 2 * I)
    (hx : x ≤ R) (hI : 0 ≤ I) (hx0 : 0 ≤ x) :
    γ / 2 * V + 4 * γ * J ≤ γ * (R / 2 * |κ| + 4 * R * I) * x := by
  have h1 : x ^ 2 ≤ R * x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx hx0
  have h2 : V ≤ |κ| * (R * x) :=
    hV.trans (mul_le_mul (le_abs_self _) h1 (sq_nonneg _) (abs_nonneg _))
  have h3 : J ≤ R * x * I := hJ.trans (mul_le_mul_of_nonneg_right h1 hI)
  calc γ / 2 * V + 4 * γ * J ≤ γ / 2 * (|κ| * (R * x)) + 4 * γ * (R * x * I) := by gcongr
    _ = γ * (R / 2 * |κ| + 4 * R * I) * x := by ring




theorem norm_sub_gaussian_succ_le (h : CentredRecursion μ 𝒢 γ Z ξ D B S b)
    (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint B v)⟫ +
      ⟪ContinuousLinearMap.adjoint B v, M v⟫ = ⟪v, S v⟫) {κ : ℕ → ℝ} {n : ℕ}
    (hκ : ∀ u, ∫ ω, |(μ[fun ω => ⟪u, ξ n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, S u⟫| ∂μ ≤ κ n * ‖u‖ ^ 2)
    (hc : ‖1 - γ n • B‖ ≤ 1 - b / 4 * γ n) {R : ℝ} (hγR : γ n * (‖S‖ * R ^ 2) ≤ 1) {d : ℝ}
    (hd : 0 ≤ d) (hind : ∀ u, ‖u‖ ≤ R →
      ‖∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ - (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)‖ ≤
        d * ‖u‖) {u : H} (hu : ‖u‖ ≤ R) :
    ‖∫ ω, Complex.exp ((⟪u, Z (n + 1) ω⟫ : ℂ) * Complex.I) ∂μ -
        (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)‖ ≤
      ((1 - b / 4 * γ n) * d + γ n * stepError μ γ Z ξ D B S M κ R n) * ‖u‖ := by
  have hγ := h.steps.nonneg n
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hs := h.covariance_nonneg u
  have hb1 : 0 ≤ 1 - b / 4 * γ n := (norm_nonneg _).trans hc
  have hb2 : 1 - b / 4 * γ n ≤ 1 := by
    have := mul_nonneg (by linarith [h.pos] : 0 ≤ b / 4) hγ
    linarith
  have hs2 : ⟪u, S u⟫ ≤ ‖S‖ * R ^ 2 := by
    calc ⟪u, S u⟫ ≤ ‖u‖ * ‖S u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S‖ * ‖u‖) := mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg _)
      _ = ‖S‖ * ‖u‖ ^ 2 := by ring
      _ ≤ ‖S‖ * R ^ 2 := by gcongr
  have hγs : γ n / 2 * ⟪u, S u⟫ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs2 hγ
    nlinarith [mul_nonneg hγ hs]
  set v : H := u - γ n • ContinuousLinearMap.adjoint B u with hv
  have hvn : ‖v‖ ≤ (1 - b / 4 * γ n) * ‖u‖ := by
    have e : v = ContinuousLinearMap.adjoint (1 - γ n • B) u := by
      refine ext_inner_right ℝ fun w => ?_
      simp [hv, inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hvR : ‖v‖ ≤ R := hvn.trans ((mul_le_of_le_one_left (norm_nonneg _) hb2).trans hu)
  have h1 := norm_integral_cexp_inner_step_le (𝒢.le n) (h.stronglyMeasurable n)
    (h.measurable_drift n) (h.memLp_noise n) (h.centred n) (h.integrable_drift_error n) hγ hs hγs u
  have h2 := (hind v hvR).trans (mul_le_mul_of_nonneg_left hvn hd)
  have h3 := abs_gaussian_step_le hM h.covariance_nonneg hlyap hγ hγR hu
  have h4 := integral_inner_sq_mul_min_le (h.memLp_noise n) (Real.sqrt_nonneg (γ n)) hu
  have h5 : ‖((1 - γ n / 2 * ⟪u, S u⟫ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_nonneg hγ hs]
  simp_rw [← h.step n] at h1
  rw [← hv] at h1 h3
  have h6 : ‖(Real.exp (-(⟪u, M u⟫ / 2)) : ℂ) -
      ((1 - γ n / 2 * ⟪u, S u⟫ : ℝ) : ℂ) * (Real.exp (-(⟪v, M v⟫ / 2)) : ℂ)‖ ≤
      γ n * (γ n * (‖S‖ ^ 2 * R ^ 3 / 4 + ‖M‖ * ‖B‖ ^ 2 * R / 2)) * ‖u‖ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h3
  have h7 := noise_error_le hγ (hκ u) h4 hu (integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity))) (norm_nonneg u)
  refine (norm_sub_le_of_step (h1.trans (add_le_add le_rfl h7)) h2 h5 h6).trans_eq ?_
  unfold stepError
  ring

omit [CompleteSpace H] in
 
theorem exists_initial_bound (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ u, ‖u‖ ≤ R →
      ‖∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ - (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)‖ ≤
        a * ‖u‖ := by
  have hZ : Integrable (Z n) μ := (h.memLp n).integrable one_le_two
  have hI : 0 ≤ ∫ ω, ‖Z n ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg _
  refine ⟨∫ ω, ‖Z n ω‖ ∂μ + ‖M‖ * R / 2, by positivity, fun u hu => ?_⟩
  have h1 : ‖∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ - 1‖ ≤ ‖u‖ * ∫ ω, ‖Z n ω‖ ∂μ := by
    have e : ∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ - 1 =
        ∫ ω, (Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) - 1) ∂μ := by
      rw [integral_sub (integrable_cexp_mul_I (hZ.const_inner u).aestronglyMeasurable)
        (integrable_const _)]
      simp
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hZ.norm.const_mul _) (.of_forall fun ω => ?_)
    have h2 := norm_cexp_sub_cexp_le ⟪u, Z n ω⟫ 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h2
    exact h2.trans (abs_real_inner_le_norm _ _)
  have h3 : ‖(1 : ℂ) - (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)‖ ≤ ‖M‖ * R / 2 * ‖u‖ := by
    have h4 : ⟪u, M u⟫ ≤ ‖M‖ * R * ‖u‖ := by
      calc ⟪u, M u⟫ ≤ ‖u‖ * ‖M u‖ := real_inner_le_norm _ _
        _ ≤ R * (‖M‖ * ‖u‖) := mul_le_mul hu (M.le_opNorm u) (norm_nonneg _) hR
        _ = ‖M‖ * R * ‖u‖ := by ring
    have h5 := Real.one_sub_le_exp_neg (⟪u, M u⟫ / 2)
    have h6 : Real.exp (-(⟪u, M u⟫ / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hM u])
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
      (by linarith)]
    linarith
  calc _ = ‖(∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ - 1) +
        ((1 : ℂ) - (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ))‖ := by
        congr 1
        ring
    _ ≤ ‖u‖ * ∫ ω, ‖Z n ω‖ ∂μ + ‖M‖ * R / 2 * ‖u‖ := (norm_add_le _ _).trans (add_le_add h1 h3)
    _ = (∫ ω, ‖Z n ω‖ ∂μ + ‖M‖ * R / 2) * ‖u‖ := by ring



theorem tendsto_integral_cexp (h : CentredRecursion μ 𝒢 γ Z ξ D B S b) (hM : ∀ v, 0 ≤ ⟪v, M v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint B v)⟫ +
      ⟪ContinuousLinearMap.adjoint B v, M v⟫ = ⟪v, S v⟫) (u : H) :
    Tendsto (fun n => ∫ ω, Complex.exp ((⟪u, Z n ω⟫ : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (Real.exp (-(⟪u, M u⟫ / 2)) : ℂ)) := by
  obtain ⟨κ, hκ, hle⟩ := h.variance
  have hR : 0 ≤ ‖u‖ := norm_nonneg u
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_contraction.and
    (h.steps.eventually_mul_le (‖S‖ * ‖u‖ ^ 2) one_pos))
  obtain ⟨d, hd, hrec⟩ := exists_seq_of_step
    (P := fun n a => 0 ≤ a ∧ ∀ v, ‖v‖ ≤ ‖u‖ →
      ‖∫ ω, Complex.exp ((⟪v, Z n ω⟫ : ℂ) * Complex.I) ∂μ - (Real.exp (-(⟪v, M v⟫ / 2)) : ℂ)‖ ≤
        a * ‖v‖)
    (f := fun n a => (1 - b / 4 * γ n) * a + γ n * stepError μ γ Z ξ D B S M κ ‖u‖ n) (N := N)
    (h.exists_initial_bound hM hR) fun n hn a ha =>
      ⟨add_nonneg (mul_nonneg ((norm_nonneg _).trans (hN n hn).1.2) ha.1)
        (mul_nonneg (h.steps.nonneg n) (h.stepError_nonneg κ hR n)), fun v hv =>
        h.norm_sub_gaussian_succ_le hM hlyap (hle n) (hN n hn).1.2 (hN n hn).2 ha.1 ha.2 hv⟩
  have h0 : Tendsto d atTop (𝓝 0) :=
    (h.negligibleForcing_stepError hκ hR).tendsto_zero h.steps
      (by linarith [h.pos] : 0 < b / 4) (fun n => (hd n).1)
      (eventually_atTop.2 ⟨N, fun n hn => (hrec n hn).le⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hd n).2 u le_rfl)
    (by simpa using h0.mul_const ‖u‖)

end CentredRecursion

end CovarianceLoss.FabianLimit
