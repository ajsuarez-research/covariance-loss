import CovarianceLoss.ExternalLimit.StoppedRow



















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal symmDiff RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

 
theorem norm_cexp_sub_cexp_le (t a b : ℝ) :
    ‖Complex.exp ((t * a : ℝ) * Complex.I) - Complex.exp ((t * b : ℝ) * Complex.I)‖ ≤
      |t| * |b - a| := by
  have e : Complex.exp ((t * a : ℝ) * Complex.I) - Complex.exp ((t * b : ℝ) * Complex.I) =
      Complex.exp ((t * b : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * ((t * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]

section Pointwise

variable {x V : ℕ → ℕ → Ω → ℝ} {β : ℕ → ℝ} {w M : ℝ} {ω : Ω}



theorem tendsto_stopSum_variance (j : ℕ) (hwM : w < M) (hβ : Tendsto β atTop (𝓝 0))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω) (hVb : ∀ n, ∀ k < n, V n k ω ≤ β n ^ 2)
    (hlim : Tendsto (fun n => ∑ k ∈ range n, V n k ω) atTop (𝓝 w)) :
    Tendsto (fun n => stopSum (V n) (V n) j M n ω) atTop (𝓝 w) := by
  have h1 : Tendsto (fun n => ∑ k ∈ range j, V n k ω) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (j : ℝ) * β n ^ 2) atTop (𝓝 0) := by
      have h := (hβ.pow 2).const_mul (j : ℝ)
      rwa [zero_pow two_ne_zero, mul_zero] at h
    refine squeeze_zero' (.of_forall fun n => sum_nonneg fun k _ => hV0 n k ω) ?_ h2
    filter_upwards [eventually_ge_atTop j] with n hn
    calc ∑ k ∈ range j, V n k ω ≤ ∑ _k ∈ range j, β n ^ 2 :=
          sum_le_sum fun k hk => hVb n k ((mem_range.1 hk).trans_le hn)
      _ = j * β n ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have h3 := hlim.sub h1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop j, hlim.eventually_le_const hwM] with n hn hM
  exact (stopSum_eq_sub (hV0 n) hn hM).symm

 
theorem tendsto_stopSum_sub (j : ℕ) (hwM : w < M) (hβ : Tendsto β atTop (𝓝 0))
    (hV0 : ∀ n i ω, 0 ≤ V n i ω) (hxb : ∀ n, ∀ k < n, |x n k ω| ≤ β n)
    (hlim : Tendsto (fun n => ∑ k ∈ range n, V n k ω) atTop (𝓝 w)) :
    Tendsto (fun n => stopSum (x n) (V n) j M n ω - ∑ k ∈ range n, x n k ω) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => -∑ k ∈ range j, x n k ω) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (j : ℝ) * β n) atTop (𝓝 0) := by
      have h := hβ.const_mul (j : ℝ)
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [norm_neg, Real.norm_eq_abs]
    calc |∑ k ∈ range j, x n k ω| ≤ ∑ k ∈ range j, |x n k ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range j, β n :=
          sum_le_sum fun k hk => hxb n k ((mem_range.1 hk).trans_le hn)
      _ = j * β n := by rw [sum_const, card_range, nsmul_eq_mul]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop j, hlim.eventually_le_const hwM] with n hn hM
  rw [stopSum_eq_sub (hV0 n) hn hM]
  ring

end Pointwise

variable [IsProbabilityMeasure μ]




theorem tendsto_setIntegral_cexp_of_bounded_rows {x v : ℕ → ℕ → Ω → ℝ} {β : ℕ → ℝ} {E : Set Ω}
    {w : ℝ} (hx : ∀ n, ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (x n k)) (hβ0 : ∀ n, 0 ≤ β n)
    (hb : ∀ n, ∀ k < n, ∀ᵐ ω ∂μ, |x n k ω| ≤ β n) (hc : ∀ n, ∀ k < n, μ[x n k | ℱ k] =ᵐ[μ] 0)
    (hv : ∀ n, ∀ k < n, μ[fun ω => x n k ω ^ 2 | ℱ k] =ᵐ[μ] v n k)
    (hβ : Tendsto β atTop (𝓝 0)) (hE : MeasurableSet[⨆ k, ℱ k] E) (hw : 0 ≤ w)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun n => ∑ k ∈ range n, v n k ω) atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => ∫ ω in E, Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → ℕ → Ω → ℝ,
      V = fun n k ω => |(μ[fun ω => x n k ω ^ 2 | ℱ k]) ω| := ⟨_, rfl⟩
  have hV0 (n i : ℕ) (ω : Ω) : 0 ≤ V n i ω := by
    rw [hVdef]
    exact abs_nonneg _
  have hVm (n k : ℕ) : StronglyMeasurable[ℱ k] (V n k) := by
    rw [hVdef]
    exact continuous_abs.comp_stronglyMeasurable stronglyMeasurable_condExp
  have hxi (n k : ℕ) (hk : k < n) : MemLp (x n k) 2 μ :=
    MemLp.of_bound ((hx n k hk).mono (ℱ.le _)).aestronglyMeasurable (β n) (hb n k hk)
  have hVv (n k : ℕ) (hk : k < n) : μ[fun ω => x n k ω ^ 2 | ℱ k] =ᵐ[μ] V n k := by
    have h1 : 0 ≤ᵐ[μ] μ[fun ω => x n k ω ^ 2 | ℱ k] :=
      condExp_nonneg (.of_forall fun ω => sq_nonneg _)
    filter_upwards [h1] with ω hω
    rw [hVdef]
    exact (abs_of_nonneg hω).symm
  have hVβ (n k : ℕ) (hk : k < n) : ∀ᵐ ω ∂μ, V n k ω ≤ β n ^ 2 := by
    have h1 := condExp_mono (μ := μ) (m := ℱ k) (hxi n k hk).integrable_sq
      (integrable_const (β n ^ 2)) (by
        filter_upwards [hb n k hk] with ω hω
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    rw [condExp_const (ℱ.le k)] at h1
    filter_upwards [h1, hVv n k hk] with ω h2 h3
    rwa [← h3]
  have hae : ∀ᵐ ω ∂μ, ∀ n k, k < n →
      V n k ω = v n k ω ∧ V n k ω ≤ β n ^ 2 ∧ |x n k ω| ≤ β n := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    by_cases hk : k < n
    · filter_upwards [hVv n k hk, hv n k hk, hVβ n k hk, hb n k hk] with ω h1 h2 h3 h4 _
      exact ⟨h1.symm.trans h2, h3, h4⟩
    · exact .of_forall fun _ h => absurd h hk
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = w + 1 := ⟨_, rfl⟩
  have hwM : w < M := by
    rw [hMdef]
    linarith
  have hM0 : 0 ≤ M := hw.trans hwM.le
  have hrow (j n : ℕ) :
      MartingaleRow μ ℱ (stopSum (x n) (V n) j M) (stopInc (V n) (V n) j M) (β n) n :=
    martingaleRow_stopSum j M (hx n) (hb n) (hc n) (fun k _ => hVm n k) (hVv n)
  have hSm (j n : ℕ) : StronglyMeasurable (stopSum (x n) (V n) j M n) :=
    ((hrow j n).adapted n le_rfl).mono (ℱ.le n)
  have hUm (j n : ℕ) : StronglyMeasurable (stopSum (V n) (V n) j M n) :=
    ((hrow j n).stronglyMeasurable_sum_variance n.le_succ le_rfl).mono (ℱ.le n)
  have hAm (j n : ℕ) : StronglyMeasurable fun ω => |stopSum (V n) (V n) j M n ω - w| :=
    continuous_abs.comp_stronglyMeasurable ((hUm j n).sub stronglyMeasurable_const)
  have hAb (j n : ℕ) (ω : Ω) : ‖|stopSum (V n) (V n) j M n ω - w|‖ ≤ M + w := by
    have h1 := stopSum_le (hV0 n) j hM0 n ω
    have h2 := stopSum_nonneg (V := V n) (j := j) (hV0 n) M n ω
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  have hXm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, x n k ω :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk => (hx n k (mem_range.1 hk)).mono (ℱ.le _)
  have hcexp {f : Ω → ℝ} (hf : StronglyMeasurable f) :
      StronglyMeasurable fun ω => Complex.exp ((t * f ω : ℝ) * Complex.I) :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((t * s : ℝ) * Complex.I)).comp_stronglyMeasurable hf
  have hnorm (s : ℝ) : ‖Complex.exp ((t * s : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hpath {ω : Ω} (h1 : ∀ n k, k < n →
      V n k ω = v n k ω ∧ V n k ω ≤ β n ^ 2 ∧ |x n k ω| ≤ β n)
      (h2 : Tendsto (fun n => ∑ k ∈ range n, v n k ω) atTop (𝓝 w)) :
      Tendsto (fun n => ∑ k ∈ range n, V n k ω) atTop (𝓝 w) :=
    h2.congr fun n => sum_congr rfl fun k hk => (h1 n k (mem_range.1 hk)).1.symm
  have hlimU (j : ℕ) : ∀ᵐ ω ∂μ.restrict E,
      Tendsto (fun n => |stopSum (V n) (V n) j M n ω - w|) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hae, hlim] with ω h1 h2 hωE
    have h4 := tendsto_stopSum_variance (M := M) j hwM hβ hV0 (fun n k hk => (h1 n k hk).2.1)
      (hpath h1 (h2 hωE))
    have h5 := (h4.sub_const w).abs
    rwa [sub_self, abs_zero] at h5
  have hlimS (j : ℕ) : ∀ᵐ ω ∂μ.restrict E,
      Tendsto (fun n => Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hae, hlim] with ω h1 h2 hωE
    have h4 := tendsto_stopSum_sub (x := x) (M := M) j hwM hβ hV0
      (fun n k hk => (h1 n k hk).2.2) (hpath h1 (h2 hωE))
    have h5 := h4.abs.const_mul |t|
    rw [abs_zero, mul_zero] at h5
    exact squeeze_zero_norm (fun n => norm_cexp_sub_cexp_le t _ _) h5
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Ex, hEx⟩ : ∃ Ex : ℝ, Ex = Real.exp (t ^ 2 / 2 * M) := ⟨_, rfl⟩
  have hEx0 : 0 < Ex := by
    rw [hEx]
    exact Real.exp_pos _
  have hMw : 0 ≤ M + w := add_nonneg hM0 hw
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 + Ex * (t ^ 2 / 2 * (M + w)) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    have h := mul_nonneg hEx0.le (mul_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2) hMw)
    rw [hCdef]
    linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (2 * C) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    positivity
  obtain ⟨j, F, hFj, hEF⟩ := exists_measurableSet_measureReal_symmDiff_le (μ := μ) ℱ hE hη0
  have hFm : MeasurableSet F := ℱ.le j F hFj
  have hFE : μ.real (F ∆ E) ≤ η := by rwa [symmDiff_comm]
  have ha : Tendsto (fun n => ∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => (2 : ℝ))
      (fun n => ((hcexp (hXm n)).sub (hcexp (hSm j n))).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, hnorm]
        norm_num) (hlimS j)
    rwa [integral_zero] at h
  have hbn : Tendsto (fun n => ∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ) atTop
      (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => M + w)
      (fun n => (hAm j n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => hAb j n ω) (hlimU j)
    rwa [integral_zero] at h
  have hsmall : Tendsto (fun n => ‖∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) ∂μ‖ +
      Ex * ((4 * |t| ^ 3 * β n + t ^ 4 * β n ^ 2 / 4) * M +
        t ^ 2 / 2 * ∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (4 * |t| ^ 3 * β n + t ^ 4 * β n ^ 2 / 4) * M) atTop (𝓝 0) := by
      have h := ((hβ.const_mul (4 * |t| ^ 3)).add
        (((hβ.pow 2).const_mul (t ^ 4)).div_const 4)).mul_const M
      rwa [mul_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, zero_mul] at h
    have h3 := ha.norm.add ((h2.add (hbn.const_mul (t ^ 2 / 2))).const_mul Ex)
    rwa [norm_zero, mul_zero, add_zero, mul_zero, add_zero] at h3
  filter_upwards [hsmall.eventually_lt_const (half_pos hε)] with n hn
  have hiX : Integrable (fun ω => Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I))
      (μ.restrict E) :=
    .of_bound (hcexp (hXm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le)
  have hiS : Integrable
      (fun ω => Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I))
      (μ.restrict E) :=
    .of_bound (hcexp (hSm j n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le)
  have h1 : ‖∫ ω in E, Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I) ∂μ -
      ∫ ω in F, Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I) ∂μ‖ ≤ η := by
    have h := norm_setIntegral_sub_setIntegral_le (μ := μ) hEm hFm
      (hcexp (hSm j n)).aestronglyMeasurable (C := 1) fun ω => (hnorm _).le
    rw [one_mul] at h
    exact h.trans hEF
  have h2 := norm_setIntegral_cexp_stopSum_sub_le (hrow j n) (hV0 n) (hβ0 n) hw hwM.le hFj t
  have h3 : ∫ ω in F, |stopSum (V n) (V n) j M n ω - w| ∂μ ≤
      ∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ + (M + w) * η := by
    have h := norm_setIntegral_sub_setIntegral_le (μ := μ) hFm hEm
      (hAm j n).aestronglyMeasurable (C := M + w) (hAb j n)
    rw [Real.norm_eq_abs] at h
    have h7 := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hFE hMw))
    linarith
  have h4 : ‖(μ.real F : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) -
      (μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ ≤ η := by
    have h := norm_setIntegral_sub_setIntegral_le (μ := μ) hFm hEm
      (aestronglyMeasurable_const (b := (1 : ℝ))) (C := 1) fun ω => by simp
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      one_mul, Real.norm_eq_abs] at h
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5 : Real.exp (-(t ^ 2 / 2 * w)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    calc |μ.real F - μ.real E| * Real.exp (-(t ^ 2 / 2 * w))
        ≤ |μ.real F - μ.real E| * 1 := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ ≤ η := by
          rw [mul_one]
          exact h.trans hFE
  have h5 : Ex * (t ^ 2 / 2 * ∫ ω in F, |stopSum (V n) (V n) j M n ω - w| ∂μ) ≤
      Ex * (t ^ 2 / 2 * (∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ + (M + w) * η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hEx0.le
  have h6 : C * η = ε / 2 := by
    rw [hηdef]
    field_simp
  rw [← hEx] at h2
  rw [dist_eq_norm]
  have e : ∫ ω in E, Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) ∂μ -
      (μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) =
      ∫ ω in E, (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) ∂μ +
      (∫ ω in E, Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I) ∂μ -
        ∫ ω in F, Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I) ∂μ) +
      (∫ ω in F, Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I) ∂μ -
        (μ.real F : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)) +
      ((μ.real F : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) -
        (μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)) := by
    rw [integral_sub hiX hiS]
    ring
  rw [e]
  refine norm_add₄_le.trans_lt ?_
  rw [hCdef] at h6
  linarith [h1, h2, h4, h5, hn, h6]

end CovarianceLoss.ExternalLimit
