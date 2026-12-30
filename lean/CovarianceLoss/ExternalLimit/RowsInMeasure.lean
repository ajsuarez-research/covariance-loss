import CovarianceLoss.ExternalLimit.LocalizedRow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal symmDiff

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}



theorem abs_stopSum_sub_sum_le {y V : ℕ → Ω → ℝ} {j n : ℕ} {M b : ℝ} {ω : Ω}
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hjn : j ≤ n) (hM : ∑ k ∈ range n, V k ω ≤ M)
    (hb : ∀ k < n, |y k ω| ≤ b) :
    |stopSum y V j M n ω - ∑ k ∈ range n, y k ω| ≤ j * b := by
  rw [stopSum_eq_sub hV0 hjn hM, sub_sub_cancel_left, abs_neg]
  calc |∑ k ∈ range j, y k ω| ≤ ∑ k ∈ range j, |y k ω| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range j, b := sum_le_sum fun k hk => hb k ((mem_range.1 hk).trans_le hjn)
    _ = j * b := by rw [sum_const, card_range, nsmul_eq_mul]

section InMeasure

variable {ν : Measure Ω}

 
theorem tendstoInMeasure_add_zero {f g : ℕ → Ω → ℝ} {c : Ω → ℝ}
    (hf : TendstoInMeasure ν f atTop c) (hg : TendstoInMeasure ν g atTop 0) :
    TendstoInMeasure ν (fun n ω => f n ω + g n ω) atTop c := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h1 := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h2 : ‖f n ω + g n ω - c ω‖ ≤ ‖f n ω - c ω‖ + ‖g n ω‖ := by
    have e : f n ω + g n ω - c ω = (f n ω - c ω) + g n ω := by ring
    rw [e]
    exact norm_add_le _ _
  linarith [hcon.1, hcon.2]

 
theorem tendstoInMeasure_restrict {f : ℕ → Ω → ℝ} {c : Ω → ℝ}
    (hf : TendstoInMeasure ν f atTop c) (E : Set Ω) :
    TendstoInMeasure (ν.restrict E) f atTop c := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε) (fun _ => zero_le)
    fun _ => Measure.restrict_apply_le _ _

 
theorem tendstoInMeasure_of_tendsto_integral_abs {f : ℕ → Ω → ℝ} (hfi : ∀ n, Integrable (f n) ν)
    (hf : Tendsto (fun n => ∫ ω, |f n ω| ∂ν) atTop (𝓝 0)) : TendstoInMeasure ν f atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have h2 : Tendsto (fun n => ENNReal.ofReal (∫ ω, |f n ω| ∂ν)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hf
    rwa [ENNReal.ofReal_zero] at h
  refine h2.congr fun n => ?_
  rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hfi n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hfi n)]
  rfl

end InMeasure

variable [IsProbabilityMeasure μ]




theorem tendsto_setIntegral_cexp_of_bounded_rows_of_tendstoInMeasure {x v : ℕ → ℕ → Ω → ℝ}
    {β : ℕ → ℝ} {E : Set Ω} {w : ℝ}
    (hx : ∀ n, ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (x n k)) (hβ0 : ∀ n, 0 ≤ β n)
    (hb : ∀ n, ∀ k < n, ∀ᵐ ω ∂μ, |x n k ω| ≤ β n) (hc : ∀ n, ∀ k < n, μ[x n k | ℱ k] =ᵐ[μ] 0)
    (hv : ∀ n, ∀ k < n, μ[fun ω => x n k ω ^ 2 | ℱ k] =ᵐ[μ] v n k)
    (hβ : Tendsto β atTop (𝓝 0)) (hE : MeasurableSet[⨆ k, ℱ k] E) (hw : 0 ≤ w)
    (hlim : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n, v n k ω) atTop
      fun _ => w) (t : ℝ) :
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
  have hsub (j : ℕ) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ ms : ℕ → ℕ, ∀ᵐ ω ∂μ.restrict E,
        Tendsto (fun i => stopSum (x (ns (ms i))) (V (ns (ms i))) j M (ns (ms i)) ω -
            ∑ k ∈ range (ns (ms i)), x (ns (ms i)) k ω) atTop (𝓝 0) ∧
          Tendsto (fun i => |stopSum (V (ns (ms i))) (V (ns (ms i))) j M (ns (ms i)) ω - w|)
            atTop (𝓝 0) := by
    obtain ⟨ms, hms, hae'⟩ := (hlim.comp hns).exists_seq_tendsto_ae
    have hφ : Tendsto (fun i => ns (ms i)) atTop atTop := hns.comp hms.tendsto_atTop
    refine ⟨ms, ?_⟩
    filter_upwards [hae', ae_restrict_of_ae hae] with ω h1 h2
    have h3 : Tendsto (fun i => ∑ k ∈ range (ns (ms i)), V (ns (ms i)) k ω) atTop (𝓝 w) :=
      h1.congr fun i => sum_congr rfl fun k hk => ((h2 _ k (mem_range.1 hk)).1).symm
    have hev : ∀ᶠ i in atTop,
        j ≤ ns (ms i) ∧ ∑ k ∈ range (ns (ms i)), V (ns (ms i)) k ω ≤ M :=
      (hφ.eventually (eventually_ge_atTop j)).and (h3.eventually_le_const hwM)
    have hβφ : Tendsto (fun i => β (ns (ms i))) atTop (𝓝 0) := hβ.comp hφ
    constructor
    · have h4 : Tendsto (fun i => (j : ℝ) * β (ns (ms i))) atTop (𝓝 0) := by
        have h := hβφ.const_mul (j : ℝ)
        rwa [mul_zero] at h
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hev] with i hi
      rw [Real.norm_eq_abs]
      exact abs_stopSum_sub_sum_le (hV0 _) hi.1 hi.2 fun k hk => (h2 _ k hk).2.2
    · have h4 : Tendsto (fun i => |∑ k ∈ range (ns (ms i)), V (ns (ms i)) k ω - w| +
          (j : ℝ) * β (ns (ms i)) ^ 2) atTop (𝓝 0) := by
        have h5 := ((h3.sub_const w).abs).add ((hβφ.pow 2).const_mul (j : ℝ))
        rwa [sub_self, abs_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h5
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hev] with i hi
      rw [Real.norm_eq_abs, abs_abs]
      have h6 := abs_stopSum_sub_sum_le (y := V (ns (ms i))) (hV0 _) hi.1 hi.2 fun k hk => by
        rw [abs_of_nonneg (hV0 _ k ω)]
        exact (h2 _ k hk).2.1
      have e : stopSum (V (ns (ms i))) (V (ns (ms i))) j M (ns (ms i)) ω - w =
          (stopSum (V (ns (ms i))) (V (ns (ms i))) j M (ns (ms i)) ω -
            ∑ k ∈ range (ns (ms i)), V (ns (ms i)) k ω) +
          (∑ k ∈ range (ns (ms i)), V (ns (ms i)) k ω - w) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
  have ha (j : ℕ) : Tendsto (fun n => ∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hae'⟩ := hsub j ns hns
    refine ⟨ms, ?_⟩
    have hlim' : ∀ᵐ ω ∂μ.restrict E, Tendsto (fun i =>
        Complex.exp ((t * ∑ k ∈ range (ns (ms i)), x (ns (ms i)) k ω : ℝ) * Complex.I) -
          Complex.exp ((t * stopSum (x (ns (ms i))) (V (ns (ms i))) j M (ns (ms i)) ω : ℝ) *
            Complex.I)) atTop (𝓝 0) := by
      filter_upwards [hae'] with ω hω
      have h5 := hω.1.abs.const_mul |t|
      rw [abs_zero, mul_zero] at h5
      exact squeeze_zero_norm (fun i => norm_cexp_sub_cexp_le t _ _) h5
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => (2 : ℝ))
      (fun i => ((hcexp (hXm (ns (ms i)))).sub
        (hcexp (hSm j (ns (ms i))))).aestronglyMeasurable)
      (integrable_const _) (fun i => .of_forall fun ω => by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, hnorm]
        norm_num) hlim'
    rwa [integral_zero] at h
  have hbn (j : ℕ) : Tendsto (fun n => ∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ) atTop
      (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hae'⟩ := hsub j ns hns
    refine ⟨ms, ?_⟩
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => M + w)
      (fun i => (hAm j (ns (ms i))).aestronglyMeasurable) (integrable_const _)
      (fun i => .of_forall fun ω => hAb j (ns (ms i)) ω) (hae'.mono fun ω hω => hω.2)
    rwa [integral_zero] at h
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
  have hsmall : Tendsto (fun n => ‖∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * stopSum (x n) (V n) j M n ω : ℝ) * Complex.I)) ∂μ‖ +
      Ex * ((4 * |t| ^ 3 * β n + t ^ 4 * β n ^ 2 / 4) * M +
        t ^ 2 / 2 * ∫ ω in E, |stopSum (V n) (V n) j M n ω - w| ∂μ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (4 * |t| ^ 3 * β n + t ^ 4 * β n ^ 2 / 4) * M) atTop (𝓝 0) := by
      have h := ((hβ.const_mul (4 * |t| ^ 3)).add
        (((hβ.pow 2).const_mul (t ^ 4)).div_const 4)).mul_const M
      rwa [mul_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, zero_mul] at h
    have h3 := (ha j).norm.add ((h2.add ((hbn j).const_mul (t ^ 2 / 2))).const_mul Ex)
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
