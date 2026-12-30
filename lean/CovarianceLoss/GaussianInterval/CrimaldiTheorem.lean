import CovarianceLoss.GaussianInterval.BlockMaximal
import CovarianceLoss.GaussianInterval.ConditionalConvergence
import CovarianceLoss.GaussianInterval.MartingaleArray

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

section RandomNormal

 
noncomputable def randomNormal (Z U : Ω → ℝ) (ω : Ω) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal (Z ω) (U ω).toNNReal, inferInstance⟩

theorem measurable_randomNormal {m₀ : MeasurableSpace Ω} {Z U : Ω → ℝ} (hZ : Measurable Z)
    (hU : Measurable U) : Measurable (randomNormal Z U) :=
  Measurable.subtype_mk (measurable_gaussianReal.comp (hZ.prodMk hU.real_toNNReal))

theorem charFun_randomNormal {Z U : Ω → ℝ} {ω : Ω} (h : 0 ≤ U ω) (t : ℝ) :
    charFun (randomNormal Z U ω : Measure ℝ) t =
      Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ) := by
  have h1 : charFun (randomNormal Z U ω : Measure ℝ) t =
      Complex.exp (t * Z ω * Complex.I - ((U ω).toNNReal : ℝ≥0) * t ^ 2 / 2) :=
    charFun_gaussianReal t
  have h2 : (((U ω).toNNReal : ℝ≥0) : ℂ) = ((U ω : ℝ) : ℂ) :=
    congrArg Complex.ofReal (Real.coe_toNNReal _ h)
  rw [h1, h2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem randomNormal_congr {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {Z Z' U U' : Ω → ℝ}
    (hZ : Z =ᵐ[μ] Z') (hU : U =ᵐ[μ] U') : randomNormal Z U =ᵐ[μ] randomNormal Z' U' := by
  filter_upwards [hZ, hU] with ω h1 h2
  unfold randomNormal
  congr 2
  rw [h2]

end RandomNormal

theorem measurable_tsum_ofReal_sq {m : MeasurableSpace Ω} {ψ : ℕ → Ω → ℝ}
    (h : ∀ j, Measurable (ψ j)) : Measurable fun ω => ∑' j, ENNReal.ofReal (ψ j ω ^ 2) :=
  Measurable.tsum fun j => ((h j).pow_const 2).ennreal_ofReal

variable {𝒰 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

section Array

variable {F : ℕ → Filtration ℕ m₀} {T : ℕ → Ω → ℝ} {k : ℕ → ℕ} {W U : Ω → ℝ}

theorem ArrayConditions.convergesConditionally {ψ : ℕ → ℕ → Ω → ℝ}
    (h : ArrayConditions μ F ψ T k 𝒰 W U) :
    ConvergesConditionally μ (fun n => F n (k n)) T (randomNormal 0 U) := by
  refine (convergesConditionally_iff_condExp_exp (fun n => (F n).le _)
    (fun n => (h.sum_meas n).aemeasurable)
    (measurable_randomNormal measurable_zero (h.limit_field.mono h.field_le le_rfl))).2 fun t => ?_
  filter_upwards [h.tendsto_condExp_exp t, h.limit_nonneg] with ω h1 h2
  rw [charFun_randomNormal h2, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]
  exact h1







theorem crimaldi_array {M : ℕ → ℕ → Ω → ℝ} (hM : ∀ n, Martingale (M n) (F n) μ)
    (h0 : ∀ n, M n 0 =ᵐ[μ] 0) (hTi : ∀ n, Integrable (T n) μ)
    (hT : ∀ n, Tendsto (fun h => eLpNorm (M n h - T n) 1 μ) atTop (𝓝 0)) (hk : ∀ n, 1 ≤ k n)
    (h𝒰 : 𝒰 ≤ m₀) (has : AsymptoticField μ (fun n => F n (k n)) 𝒰) (hW : Integrable W μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ n j, |M n (j + 1) ω - M n j ω| ≤ W ω)
    (hsmall : ∀ᵐ ω ∂μ, Tendsto (fun n => (k n : ℝ) * ⨆ j, |M n (j + 1) ω - M n j ω|) atTop (𝓝 0))
    (hU : Measurable[𝒰] U) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hsq : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑' j, ENNReal.ofReal ((M n (j + 1) ω - M n j ω) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (U ω)))) :
    ConvergesConditionally μ (fun n => F n (k n)) T (randomNormal 0 U) := by
  refine ArrayConditions.convergesConditionally (ψ := fun n j => M n (j + 1) - M n j) (W := W)
    { field_le := h𝒰
      asymptotic := has
      adapted := fun n j => ((hM n).stronglyAdapted (j + 1)).sub
        (((hM n).stronglyAdapted j).mono ((F n).mono (Nat.le_succ j)))
      integrable := fun n j => ((hM n).integrable (j + 1)).sub ((hM n).integrable j)
      centred := fun n j => ?_
      sum_meas := fun n => (hTi n).aestronglyMeasurable
      sum_limit := fun n => ?_
      dominating := hW
      dominated := hdom
      small := ?_
      small_start := hsmall
      squares := hsq
      limit_field := hU
      limit_nonneg := hU0 }
  · have h1 := condExp_sub ((hM n).integrable (j + 1)) ((hM n).integrable j) (F n j)
    filter_upwards [h1, (hM n).condExp_ae_eq (Nat.le_succ j), (hM n).condExp_ae_eq (le_refl j)]
      with ω h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, sub_self, Pi.zero_apply]
  · refine (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hT n)).congr_left fun h => ?_
    filter_upwards [h0 n] with ω hω
    simp only [Pi.sub_apply]
    rw [sum_range_sub (fun j => M n j ω), hω, Pi.zero_apply, sub_zero]
  · filter_upwards [hsmall] with ω hω
    have h1 (n : ℕ) : 0 ≤ ⨆ j, |M n (j + 1) ω - M n j ω| := Real.iSup_nonneg fun j => abs_nonneg _
    refine squeeze_zero h1 (fun n => ?_) hω
    exact le_mul_of_one_le_left (h1 n) (by exact_mod_cast hk n)

end Array

section Tail

variable {𝒢 : Filtration ℕ m₀} {V : ℕ → Ω → ℝ} {V' U W : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
 
theorem exists_measurable_version {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, Measurable[𝒰] (S n))
    (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω) atTop (𝓝 (ENNReal.ofReal (U ω)))) :
    ∃ U' : Ω → ℝ, Measurable[𝒰] U' ∧ U =ᵐ[μ] U' := by
  refine ⟨fun ω => (limsup (fun n => S n ω) atTop).toReal, (Measurable.limsup hS).ennreal_toReal,
    ?_⟩
  filter_upwards [hU0, h] with ω h1 h2
  rw [h2.limsup_eq, ENNReal.toReal_ofReal h1]






theorem convergesConditionally_martingale_tail {b : ℕ → ℝ} (hV : Martingale V 𝒢 μ)
    (hV' : Integrable V' μ) (hlim : Tendsto (fun n => eLpNorm (V n - V') 1 μ) atTop (𝓝 0))
    (hW : Integrable W μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ n j, |b n * (V (n + j) ω - V (n + j + 1) ω)| ≤ W ω)
    (hsmall : ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ j, |b n * (V (n + j) ω - V (n + j + 1) ω)|) atTop
      (𝓝 0)) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hsq : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ∑' j, ENNReal.ofReal ((b n * (V (n + j) ω - V (n + j + 1) ω)) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (U ω)))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => b n * (V n ω - V' ω))
      (randomNormal 0 U) := by
  have hVm (n : ℕ) : Measurable[⨆ n, 𝒢 n] (V n) :=
    ((hV.stronglyAdapted n).mono (le_iSup (fun n => 𝒢 n) n)).measurable
  obtain ⟨U', hU'm, hUU'⟩ := exists_measurable_version (𝒰 := ⨆ n, 𝒢 n) (μ := μ) (fun n =>
    measurable_tsum_ofReal_sq fun j => ((hVm (n + j)).sub (hVm (n + j + 1))).const_mul (b n))
      hU0 hsq
  refine ConvergesConditionally.congr_limit ?_
    (randomNormal_congr (EventuallyEq.refl _ (0 : Ω → ℝ)) hUU'.symm)
  refine ArrayConditions.convergesConditionally (F := fun n => laterFiltration 𝒢 n)
    (k := fun _ => 0) (ψ := fun n j ω => b n * (V (n + j) ω - V (n + j + 1) ω)) (W := W)
    (𝒰 := ⨆ n, 𝒢 n)
    { field_le := iSup_le 𝒢.le
      asymptotic := asymptoticField_iSup 𝒢
      adapted := fun n j => (((hV.stronglyAdapted (n + j)).mono (𝒢.mono (Nat.le_succ _))).sub
        (hV.stronglyAdapted (n + j + 1))).const_mul (b n)
      integrable := fun n j =>
        ((hV.integrable (n + j)).sub (hV.integrable (n + j + 1))).const_mul (b n)
      centred := fun n j => ?_
      sum_meas := fun n => (((hV.integrable n).sub hV').const_mul (b n)).aestronglyMeasurable
      sum_limit := fun n => ?_
      dominating := hW
      dominated := hdom
      small := hsmall
      small_start := ae_of_all _ fun ω => by simp
      squares := ?_
      limit_field := hU'm
      limit_nonneg := ?_ }
  · have h1 := condExp_sub (hV.integrable (n + j)) (hV.integrable (n + j + 1)) (𝒢 (n + j))
    have h2 := condExp_smul (μ := μ) (b n) (V (n + j) - V (n + j + 1)) (𝒢 (n + j))
    filter_upwards [h1, h2, hV.condExp_ae_eq (le_refl (n + j)),
      hV.condExp_ae_eq (Nat.le_succ (n + j))] with ω h3 h4 h5 h6
    refine h4.trans ?_
    rw [Pi.smul_apply, h3, Pi.sub_apply, h5, h6, sub_self, smul_zero, Pi.zero_apply]
  · refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h1 (i : ℕ) : (fun ω => ∑ j ∈ range i, b n * (V (n + j) ω - V (n + j + 1) ω)) -
        (fun ω => b n * (V n ω - V' ω)) = (-b n) • (V (n + i) - V') := by
      funext ω
      have h2 := sum_range_sub' (fun j => V (n + j) ω) i
      rw [Pi.sub_apply, ← mul_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      simp only [← add_assoc, add_zero] at h2
      rw [h2]
      ring
    simp only [h1, eLpNorm_const_smul]
    have h2 : Tendsto (fun i => eLpNorm (V (n + i) - V') 1 μ) atTop (𝓝 0) :=
      hlim.comp (tendsto_add_atTop_nat n |>.congr fun i => add_comm i n)
    have h3 := ENNReal.Tendsto.const_mul (a := ‖-b n‖ₑ) h2 (Or.inr (by simp))
    rwa [mul_zero] at h3
  · filter_upwards [hsq, hUU'] with ω h1 h2
    rwa [← h2]
  · filter_upwards [hU0, hUU'] with ω h1 h2
    rwa [← h2]

end Tail

section Root

theorem tsum_tail_succ (g : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' k, g (n + k) = g n + ∑' k, g (n + 1 + k) := by
  have h1 := tsum_eq_zero_add' (f := fun k => g (n + k)) CompleteLattice.summable
  have h2 : ∑' k, g (n + (k + 1)) = ∑' k, g (n + 1 + k) :=
    tsum_congr fun k => by rw [show n + (k + 1) = n + 1 + k by lia]
  rw [h2] at h1
  exact h1

 
theorem tendsto_mul_sub_succ {t : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * t n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (t n - t (n + 1))) atTop (𝓝 0) := by
  have h1 := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul (h.comp (tendsto_add_atTop_nat 1))
  have h2 := h.sub h1
  rw [one_mul, sub_self] at h2
  refine h2.congr fun n => ?_
  have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Function.comp_apply]
  push_cast
  field_simp



theorem tendsto_sqrt_mul_abs_of_tail {d : ℕ → ℝ} {u : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ∑' k, ENNReal.ofReal (d (n + k) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal u))) : Tendsto (fun n : ℕ => √(n : ℝ) * |d n|) atTop (𝓝 0) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0∞, τ = fun n => ∑' k, ENNReal.ofReal (d (n + k) ^ 2) := ⟨_, rfl⟩
  have h1 (n : ℕ) : τ n = ENNReal.ofReal (d n ^ 2) + τ (n + 1) := by
    rw [hτ]
    exact tsum_tail_succ (fun k => ENNReal.ofReal (d k ^ 2)) n
  have h2 : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * τ n) atTop (𝓝 (ENNReal.ofReal u)) := by
    rw [hτ]
    exact h
  have h3 : ∀ᶠ n : ℕ in atTop, τ n ≠ ∞ := by
    filter_upwards [h2.eventually (gt_mem_nhds ENNReal.ofReal_lt_top), eventually_gt_atTop 0]
      with n h3 h4 h5
    rw [h5, ENNReal.mul_top (by exact_mod_cast h4.ne')] at h3
    exact lt_irrefl _ h3
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (τ n).toReal) atTop (𝓝 (ENNReal.ofReal u).toReal) := by
    refine ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2).congr fun n => ?_
    rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h5 : Tendsto (fun n : ℕ => (n : ℝ) * d n ^ 2) atTop (𝓝 0) := by
    refine (tendsto_mul_sub_succ h4).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h3] with n h6
    rw [h1 n, ENNReal.toReal_add ENNReal.ofReal_ne_top h6, ENNReal.toReal_ofReal (sq_nonneg _),
      add_sub_cancel_right]
  have h6 := (Real.continuous_sqrt.tendsto _).comp h5
  rw [Real.sqrt_zero] at h6
  refine h6.congr fun n => ?_
  rw [Function.comp_apply, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

 
theorem tendsto_iSup_sqrt_mul {d : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => √(n : ℝ) * |d n|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ⨆ j, |√(n : ℝ) * d (n + j)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun j => abs_nonneg _)]
  refine lt_of_le_of_lt (ciSup_le fun j => ?_) (half_lt_self hε)
  have h1 := hN (n + j) (hn.trans (Nat.le_add_right n j))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)) h1.le
  exact_mod_cast Nat.le_add_right n j

variable {𝒢 : Filtration ℕ m₀} {V : ℕ → Ω → ℝ} {V' U : Ω → ℝ}





theorem crimaldi_martingale (hV : Martingale V 𝒢 μ) (hV' : Integrable V' μ)
    (hlim : Tendsto (fun n => eLpNorm (V n - V') 1 μ) atTop (𝓝 0))
    (ha : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) * |V k ω - V (k + 1) ω|) ∂μ ≠ ∞)
    (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ≥0∞) *
      ∑' k, ENNReal.ofReal ((V (n + k) ω - V (n + k + 1) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (U ω)))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) * (V n ω - V' ω))
      (randomNormal 0 U) := by
  set S : Ω → ℝ≥0∞ := fun ω => ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) * |V k ω - V (k + 1) ω|) with hS
  have hVm (n : ℕ) : Measurable (V n) := ((hV.stronglyAdapted n).mono (𝒢.le n)).measurable
  have hSm : Measurable S := Measurable.iSup fun k =>
    (((hVm k).sub (hVm (k + 1))).norm.const_mul _).ennreal_ofReal
  have hY : ∀ᵐ ω ∂μ, ∀ k : ℕ, √(k : ℝ) * |V k ω - V (k + 1) ω| ≤ (S ω).toReal := by
    filter_upwards [ae_lt_top hSm ha] with ω hω k
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1
      (le_iSup (fun k : ℕ => ENNReal.ofReal (√(k : ℝ) * |V k ω - V (k + 1) ω|)) k)
  refine convergesConditionally_martingale_tail (b := fun n : ℕ => √(n : ℝ)) hV hV' hlim
    (integrable_toReal_of_lintegral_ne_top hSm.aemeasurable ha) ?_ ?_ hU0 ?_
  · filter_upwards [hY] with ω hω n j
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)) (hω (n + j))
    exact_mod_cast Nat.le_add_right n j
  · filter_upwards [hb] with ω hω
    exact tendsto_iSup_sqrt_mul (d := fun n => V n ω - V (n + 1) ω)
      (tendsto_sqrt_mul_abs_of_tail (d := fun n => V n ω - V (n + 1) ω) hω)
  · filter_upwards [hb] with ω hω
    refine hω.congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]

end Root

end CovarianceLoss.GaussianInterval
