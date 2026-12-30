import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Martingale.Convergence











namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

section PullOut

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem integral_condExp_mul [IsFiniteMeasure μ] (hm : m ≤ m₀) {Z : Ω → ℝ}
    (hZ : Integrable Z μ) {W : Ω → ℂ} (hW : StronglyMeasurable[m] W) {L : ℝ}
    (hL : ∀ ω, ‖W ω‖ ≤ L) :
    ∫ ω, ((μ[Z | m]) ω : ℂ) * W ω ∂μ = ∫ ω, (Z ω : ℂ) * W ω ∂μ := by
  have hreal {w : Ω → ℝ} (hw : StronglyMeasurable[m] w) (hb : ∀ ω, |w ω| ≤ L) :
      ∫ ω, (μ[Z | m]) ω * w ω ∂μ = ∫ ω, Z ω * w ω ∂μ := by
    have h1 : Integrable (Z * w) μ :=
      hZ.mul_bdd (hw.mono hm).aestronglyMeasurable (ae_of_all _ hb)
    have h2 := condExp_mul_of_stronglyMeasurable_right hw h1 hZ
    rw [← integral_condExp hm (f := fun ω => Z ω * w ω)]
    exact (integral_congr_ae h2).symm
  have hsplit {V : Ω → ℝ} (hV : Integrable V μ) : ∫ ω, (V ω : ℂ) * W ω ∂μ =
      ((∫ ω, V ω * (W ω).re ∂μ : ℝ) : ℂ) + ((∫ ω, V ω * (W ω).im ∂μ : ℝ) : ℂ) * Complex.I := by
    have h1 : Integrable (fun ω => (V ω : ℂ) * W ω) μ :=
      hV.ofReal.mul_bdd (hW.mono hm).aestronglyMeasurable (ae_of_all _ hL)
    rw [← integral_re_add_im h1]
    simp
  have hre : StronglyMeasurable[m] fun ω => (W ω).re :=
    Complex.continuous_re.comp_stronglyMeasurable hW
  have him : StronglyMeasurable[m] fun ω => (W ω).im :=
    Complex.continuous_im.comp_stronglyMeasurable hW
  rw [hsplit integrable_condExp, hsplit hZ,
    hreal hre fun ω => (Complex.abs_re_le_norm _).trans (hL ω),
    hreal him fun ω => (Complex.abs_im_le_norm _).trans (hL ω)]

end PullOut

section Product

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {ψ : ℕ → Ω → ℝ} {C : ℝ}

 
noncomputable def mcleish (ψ : ℕ → Ω → ℝ) (s : ℝ) (j : ℕ) (ω : Ω) : ℂ :=
  ∏ k ∈ range j, (1 + ((s * ψ k ω : ℝ) : ℂ) * Complex.I)

theorem norm_one_add_mul_I_le (x : ℝ) : ‖1 + (x : ℂ) * Complex.I‖ ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := Complex.norm_add_mul_I 1 x
  rw [Complex.ofReal_one] at h1
  rw [h1, one_pow, Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_natCast_mul]
  have h2 := Real.add_one_le_exp (x ^ 2)
  have h3 : ((2 : ℕ) : ℝ) * (x ^ 2 / 2) = x ^ 2 := by push_cast; ring
  rw [h3]
  linarith

theorem norm_mcleish_le (hb : ∀ k ω, |ψ k ω| ≤ C) (s : ℝ) (j : ℕ) (ω : Ω) :
    ‖mcleish ψ s j ω‖ ≤ Real.exp (j * (s ^ 2 * C ^ 2 / 2)) := by
  rw [mcleish, norm_prod]
  have h0 : ∏ k ∈ range j, ‖1 + ((s * ψ k ω : ℝ) : ℂ) * Complex.I‖ ≤
      ∏ _k ∈ range j, Real.exp (s ^ 2 * C ^ 2 / 2) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
      (norm_one_add_mul_I_le _).trans (Real.exp_le_exp.2 ?_)
    have h1 : ψ k ω ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb k ω) 2
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
  rwa [prod_const, card_range, ← Real.exp_natCast_mul] at h0

theorem stronglyMeasurable_mcleish (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (s : ℝ)
    (j : ℕ) : StronglyMeasurable[ℱ j] (mcleish ψ s j) := by
  refine Finset.stronglyMeasurable_fun_prod _ fun k hk => ?_
  have h1 := (hψ k).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hk)))
  exact stronglyMeasurable_const.add
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (h1.const_mul s)).mul_const _)

variable [IsProbabilityMeasure μ]

 
theorem integral_mul_mcleish_succ (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k))
    (hb : ∀ k ω, |ψ k ω| ≤ C) (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {Z : Ω → ℝ} {j : ℕ}
    (hZ : StronglyMeasurable[ℱ j] Z) {D : ℝ} (hD : ∀ ω, |Z ω| ≤ D) (s : ℝ) :
    ∫ ω, (Z ω : ℂ) * mcleish ψ s (j + 1) ω ∂μ = ∫ ω, (Z ω : ℂ) * mcleish ψ s j ω ∂μ := by
  have hP := stronglyMeasurable_mcleish (ℱ := ℱ) hψ s j
  set L := Real.exp (j * (s ^ 2 * C ^ 2 / 2)) with hL
  have hPb := norm_mcleish_le hb s j
  have hψi : Integrable (ψ j) μ :=
    Integrable.of_bound ((hψ j).mono (ℱ.le _)).aestronglyMeasurable C (ae_of_all _ (hb j))
  set W : Ω → ℂ := fun ω => (Z ω : ℂ) * mcleish ψ s j ω * ((s : ℂ) * Complex.I) with hW
  have hZP : StronglyMeasurable[ℱ j] fun ω => (Z ω : ℂ) * mcleish ψ s j ω :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ).mul hP
  have hZPb (ω : Ω) : ‖(Z ω : ℂ) * mcleish ψ s j ω‖ ≤ D * L := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hD ω) (hPb ω) (norm_nonneg _) ((abs_nonneg _).trans (hD ω))
  have hWm : StronglyMeasurable[ℱ j] W := hZP.mul_const _
  have hWb (ω : Ω) : ‖W ω‖ ≤ D * L * |s| := by
    rw [hW]
    simp only [norm_mul, Complex.norm_I, mul_one]
    rw [← norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hZPb ω) (abs_nonneg _)
  have h0 : ∫ ω, (ψ j ω : ℂ) * W ω ∂μ = 0 := by
    rw [← integral_condExp_mul (ℱ.le j) hψi hWm hWb]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc j] with ω hω
    rw [hω, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  have hi1 : Integrable (fun ω => (Z ω : ℂ) * mcleish ψ s j ω) μ :=
    Integrable.of_bound (hZP.mono (ℱ.le j)).aestronglyMeasurable (D * L) (ae_of_all _ hZPb)
  have hi2 : Integrable (fun ω => (ψ j ω : ℂ) * W ω) μ :=
    hψi.ofReal.mul_bdd (hWm.mono (ℱ.le j)).aestronglyMeasurable (ae_of_all _ hWb)
  have he (ω : Ω) : (Z ω : ℂ) * mcleish ψ s (j + 1) ω =
      (Z ω : ℂ) * mcleish ψ s j ω + (ψ j ω : ℂ) * W ω := by
    rw [mcleish, prod_range_succ, ← mcleish, hW]
    push_cast
    ring
  simp only [he]
  rw [integral_add hi1 hi2, h0, add_zero]

 
theorem integral_mul_mcleish_eq (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k))
    (hb : ∀ k ω, |ψ k ω| ≤ C) (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {Z : Ω → ℝ} {m : ℕ}
    (hZ : StronglyMeasurable[ℱ m] Z) {D : ℝ} (hD : ∀ ω, |Z ω| ≤ D) (s : ℝ) {j : ℕ} (hj : m ≤ j) :
    ∫ ω, (Z ω : ℂ) * mcleish ψ s j ω ∂μ = ∫ ω, (Z ω : ℂ) * mcleish ψ s m ω ∂μ := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [integral_mul_mcleish_succ hψ hb hc (hZ.mono (ℱ.mono hj)) hD, ih]

theorem tendsto_div_sqrt (t : ℝ) : Tendsto (fun n : ℕ => t / √(n : ℝ)) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop t

theorem norm_mcleish_div_sqrt_le (hb : ∀ k ω, |ψ k ω| ≤ C) (t : ℝ) {j n : ℕ} (hj : j ≤ n) (ω : Ω) :
    ‖mcleish ψ (t / √(n : ℝ)) j ω‖ ≤ Real.exp (t ^ 2 * C ^ 2 / 2) := by
  refine (norm_mcleish_le hb _ j ω).trans (Real.exp_le_exp.2 ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : (j : ℝ) ≤ n := Nat.cast_le.2 hj
    rw [div_pow, Real.sq_sqrt hn'.le]
    calc (j : ℝ) * (t ^ 2 / n * C ^ 2 / 2) ≤ n * (t ^ 2 / n * C ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = t ^ 2 * C ^ 2 / 2 := by field_simp

 
theorem tendsto_integral_mul_mcleish_of_measurable
    (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (hb : ∀ k ω, |ψ k ω| ≤ C)
    (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {Z : Ω → ℝ} {m : ℕ} (hZ : StronglyMeasurable[ℱ m] Z) {D : ℝ}
    (hD : ∀ ω, |Z ω| ≤ D) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) * mcleish ψ (t / √(n : ℝ)) n ω ∂μ) atTop
      (𝓝 (∫ ω, (Z ω : ℂ) ∂μ)) := by
  have h1 : Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) * mcleish ψ (t / √(n : ℝ)) m ω ∂μ) atTop
      (𝓝 (∫ ω, (Z ω : ℂ) ∂μ)) := by
    have hZm := Complex.continuous_ofReal.comp_stronglyMeasurable (hZ.mono (ℱ.le m))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => D * Real.exp (t ^ 2 * C ^ 2 / 2)) (Eventually.of_forall fun n => ?_) ?_
      (integrable_const _) (ae_of_all _ fun ω => ?_)
    · exact (hZm.mul ((stronglyMeasurable_mcleish (ℱ := ℱ) hψ _ m).mono
        (ℱ.le m))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop m] with n hn
      refine ae_of_all _ fun ω => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hD ω) (norm_mcleish_div_sqrt_le hb t hn ω) (norm_nonneg _)
        ((abs_nonneg _).trans (hD ω))
    · have h2 : Continuous fun s : ℝ => (Z ω : ℂ) * mcleish ψ s m ω := by
        unfold mcleish
        fun_prop
      have h3 := (h2.tendsto 0).comp (tendsto_div_sqrt t)
      have h4 : (Z ω : ℂ) * mcleish ψ 0 m ω = Z ω := by simp [mcleish]
      rw [h4] at h3
      exact h3
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (integral_mul_mcleish_eq hψ hb hc hZ hD _ hn).symm

 
theorem tendsto_integral_mul_mcleish (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k))
    (hb : ∀ k ω, |ψ k ω| ≤ C) (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {Z : Ω → ℝ} (hZ : Measurable Z)
    {D : ℝ} (hD : ∀ ω, |Z ω| ≤ D) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) * mcleish ψ (t / √(n : ℝ)) n ω ∂μ) atTop
      (𝓝 (∫ ω, (Z ω : ℂ) ∂μ)) := by
  set L := Real.exp (t ^ 2 * C ^ 2 / 2) with hL
  have hL0 : 0 < L := Real.exp_pos _
  have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable D (ae_of_all _ hD)
  have hle : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
  set P : ℕ → Ω → ℂ := fun n => mcleish ψ (t / √(n : ℝ)) n with hP
  have hPm (n : ℕ) : StronglyMeasurable[⨆ n, ℱ n] (P n) :=
    (stronglyMeasurable_mcleish (ℱ := ℱ) hψ _ n).mono (le_iSup ℱ n)
  have hPb (n : ℕ) (ω : Ω) : ‖P n ω‖ ≤ L := norm_mcleish_div_sqrt_le hb t le_rfl ω
  have hdist : Tendsto (fun m => ∫ ω, |(μ[Z | ℱ m]) ω - (μ[Z | ⨆ n, ℱ n]) ω| ∂μ) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ) Z)
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun m => ?_
    have h2 : AEStronglyMeasurable (μ[Z | ℱ m] - μ[Z | ⨆ n, ℱ n]) μ :=
      (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm h2,
      ← integral_norm_eq_lintegral_eNorm h2]
    rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (hdist.eventually (gt_mem_nhds (show 0 < ε / 2 / L by positivity))).exists
  set V : Ω → ℝ := fun ω => max (-D) (min D ((μ[Z | ℱ m]) ω)) with hV
  have hD0 (ω : Ω) : 0 ≤ D := (abs_nonneg _).trans (hD ω)
  have hVm : StronglyMeasurable[ℱ m] V :=
    (show Continuous fun x : ℝ => max (-D) (min D x) by fun_prop).comp_stronglyMeasurable
      stronglyMeasurable_condExp
  have hVb (ω : Ω) : |V ω| ≤ D :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [hD0 ω]) (min_le_left _ _)⟩
  have hVe : V =ᵐ[μ] μ[Z | ℱ m] := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ m) (ae_of_all μ hD)] with ω hω
    obtain ⟨h1, h2⟩ := abs_le.1 hω
    rw [hV]
    simp only
    rw [min_eq_right h2, max_eq_right h1]
  have hlim := tendsto_integral_mul_mcleish_of_measurable (μ := μ) hψ hb hc hVm hVb t
  have hVZ : ∫ ω, (V ω : ℂ) ∂μ = ∫ ω, (Z ω : ℂ) ∂μ := by
    have h1 : ∫ ω, V ω ∂μ = ∫ ω, Z ω ∂μ := by
      rw [integral_congr_ae hVe, integral_condExp (ℱ.le m)]
    rw [integral_complex_ofReal, integral_complex_ofReal, h1]
  rw [hVZ] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖∫ ω, (Z ω : ℂ) * P n ω ∂μ - ∫ ω, (V ω : ℂ) * P n ω ∂μ‖ < ε / 2 := by
    have hPn : AEStronglyMeasurable (P n) μ := ((hPm n).mono hle).aestronglyMeasurable
    have hVi : Integrable V μ :=
      Integrable.of_bound (hVm.mono (ℱ.le m)).aestronglyMeasurable D (ae_of_all _ hVb)
    have hcI : Integrable (μ[Z | ⨆ n, ℱ n]) μ := integrable_condExp
    have hi1 : Integrable (fun ω => ((μ[Z | ⨆ n, ℱ n]) ω : ℂ) * P n ω) μ :=
      hcI.ofReal.mul_bdd hPn (ae_of_all _ (hPb n))
    have hi2 : Integrable (fun ω => (V ω : ℂ) * P n ω) μ :=
      hVi.ofReal.mul_bdd hPn (ae_of_all _ (hPb n))
    have hi3 : Integrable (fun ω => |(μ[Z | ℱ m]) ω - (μ[Z | ⨆ n, ℱ n]) ω| * L) μ :=
      (integrable_condExp.sub hcI).abs.mul_const L
    rw [← integral_condExp_mul hle hZi (hPm n) (hPb n), ← integral_sub hi1 hi2]
    refine (norm_integral_le_of_norm_le hi3 ?_).trans_lt ?_
    · filter_upwards [hVe] with ω hω
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hω,
        abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hPb n ω) (abs_nonneg _)
    · rw [integral_mul_const]
      exact (lt_div_iff₀ hL0).1 hm
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 ⊢
  have h3 := norm_add_le (∫ ω, (Z ω : ℂ) * P n ω ∂μ - ∫ ω, (V ω : ℂ) * P n ω ∂μ)
    (∫ ω, (V ω : ℂ) * P n ω ∂μ - ∫ ω, (Z ω : ℂ) ∂μ)
  rw [sub_add_sub_cancel] at h3
  exact h3.trans_lt (by linarith)

end Product

end CovarianceLoss.FixedKernel
