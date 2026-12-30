import CovarianceLoss.ExternalLimit.RowsInMeasure


















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal symmDiff

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]



theorem tendsto_setIntegral_cexp_add_of_tendstoInMeasure {Z R : ℕ → Ω → ℝ} {E : Set Ω} {ℓ : ℂ}
    {t : ℝ} (hZ : ∀ n, AEStronglyMeasurable (Z n) μ) (hR : ∀ n, AEStronglyMeasurable (R n) μ)
    (hR0 : TendstoInMeasure (μ.restrict E) R atTop 0)
    (hlim : Tendsto (fun n => ∫ ω in E, Complex.exp ((t * Z n ω : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ℓ)) :
    Tendsto (fun n => ∫ ω in E, Complex.exp ((t * (Z n ω + R n ω) : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ℓ) := by
  have hcexp {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun ω => Complex.exp ((t * f ω : ℝ) * Complex.I)) (μ.restrict E) :=
    ((by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((t * s : ℝ) * Complex.I)).comp_aestronglyMeasurable hf).restrict
  have hnorm (s : ℝ) : ‖Complex.exp ((t * s : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hZR (n : ℕ) : AEStronglyMeasurable (fun ω => Z n ω + R n ω) μ := (hZ n).add (hR n)
  have hD : Tendsto (fun n => ∫ ω in E,
      (Complex.exp ((t * (Z n ω + R n ω) : ℝ) * Complex.I) -
        Complex.exp ((t * Z n ω : ℝ) * Complex.I)) ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, hae⟩ := (hR0.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hpt : ∀ᵐ ω ∂μ.restrict E, Tendsto (fun i =>
        Complex.exp ((t * (Z (ns (ms i)) ω + R (ns (ms i)) ω) : ℝ) * Complex.I) -
          Complex.exp ((t * Z (ns (ms i)) ω : ℝ) * Complex.I)) atTop (𝓝 0) := by
      filter_upwards [hae] with ω hω
      have h1 : Tendsto (fun i => |t| * |R (ns (ms i)) ω|) atTop (𝓝 0) := by
        have h := hω.abs.const_mul |t|
        rw [Pi.zero_apply, abs_zero, mul_zero] at h
        exact h
      refine squeeze_zero_norm (fun i => ?_) h1
      refine (norm_cexp_sub_cexp_le t _ _).trans (le_of_eq ?_)
      rw [sub_add_cancel_left, abs_neg]
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => (2 : ℝ))
      (fun i => (hcexp (hZR (ns (ms i)))).sub (hcexp (hZ (ns (ms i)))))
      (integrable_const _) (fun i => .of_forall fun ω => by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, hnorm]
        norm_num) hpt
    rwa [integral_zero] at h
  have hsum := hD.add hlim
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [integral_sub
    (.of_bound (hcexp (hZR n)) 1 (.of_forall fun ω => (hnorm _).le))
    (.of_bound (hcexp (hZ n)) 1 (.of_forall fun ω => (hnorm _).le)), sub_add_cancel]



theorem tendstoInMeasure_restrict_of_abs_le_mul {R W : ℕ → Ω → ℝ} {E : Set Ω}
    (hEm : MeasurableSet E) (hR : ∀ n, AEStronglyMeasurable (R n) μ)
    (hW : ∀ n, Integrable (W n) μ) (hW0 : Tendsto (fun n => ∫ ω, |W n ω| ∂μ) atTop (𝓝 0))
    (hRW : ∀ᵐ ω ∂μ, ω ∈ E → ∃ M, ∀ᶠ n in atTop, |R n ω| ≤ M * |W n ω|) :
    TendstoInMeasure (μ.restrict E) R atTop 0 := by
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n => (hR n).restrict]
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := ((tendstoInMeasure_of_tendsto_integral_abs hW hW0).comp
    hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  rw [ae_restrict_iff' hEm]
  filter_upwards [hae, hRW] with ω h1 h2 hωE
  obtain ⟨M, hM⟩ := h2 hωE
  have h3 : Tendsto (fun i => M * |W (ns (ms i)) ω|) atTop (𝓝 0) := by
    have h := h1.abs.const_mul M
    rw [Pi.zero_apply, abs_zero, mul_zero] at h
    exact h
  have hnm : Tendsto (fun i => ns (ms i)) atTop atTop :=
    hns.tendsto_atTop.comp hms.tendsto_atTop
  rw [Pi.zero_apply]
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [hnm.eventually hM] with i hi
  rwa [Real.norm_eq_abs]



theorem tendsto_setIntegral_of_tendsto_measureReal {E₀ : Set Ω} {Ei : ℕ → Set Ω}
    {f : ℕ → Ω → ℂ} {g : ℂ} (hE₀m : MeasurableSet E₀) (hEim : ∀ i, MeasurableSet (Ei i))
    (hsub : ∀ i, Ei i ⊆ E₀) (hprob : Tendsto (fun i => μ.real (Ei i)) atTop (𝓝 (μ.real E₀)))
    (hfm : ∀ n, AEStronglyMeasurable (f n) μ) (hnorm : ∀ n ω, ‖f n ω‖ ≤ 1)
    (hlim : ∀ i, Tendsto (fun n => ∫ ω in Ei i, f n ω ∂μ) atTop
      (𝓝 ((μ.real (Ei i) : ℂ) * g))) :
    Tendsto (fun n => ∫ ω in E₀, f n ω ∂μ) atTop (𝓝 ((μ.real E₀ : ℂ) * g)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ : ∃ i, (μ.real E₀ - μ.real (Ei i)) * (1 + ‖g‖) < ε / 2 := by
    have h1 := (hprob.const_sub (μ.real E₀)).mul_const (1 + ‖g‖)
    rw [sub_self, zero_mul] at h1
    exact (h1.eventually_lt_const (by positivity)).exists
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hlim i) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = μ.real E₀ - μ.real (Ei i) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact sub_nonneg.2 (measureReal_mono (hsub i))
  have h1 : ‖∫ ω in E₀, f n ω ∂μ - ∫ ω in Ei i, f n ω ∂μ‖ ≤ d := by
    have h := norm_setIntegral_sub_setIntegral_le (μ := μ) hE₀m (hEim i) (hfm n) (C := 1)
      (hnorm n)
    rwa [symmDiff_of_ge (hsub i), measureReal_sdiff (hsub i) (hEim i), one_mul, ← hd] at h
  have h2 := hn₀ n hn
  rw [dist_eq_norm] at h2 ⊢
  have h3 : ‖(μ.real (Ei i) : ℂ) * g - (μ.real E₀ : ℂ) * g‖ = d * ‖g‖ := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, ← hd, abs_of_nonneg hd0]
  have h4 : ∫ ω in E₀, f n ω ∂μ - (μ.real E₀ : ℂ) * g =
      (∫ ω in E₀, f n ω ∂μ - ∫ ω in Ei i, f n ω ∂μ) +
        (∫ ω in Ei i, f n ω ∂μ - (μ.real (Ei i) : ℂ) * g) +
          ((μ.real (Ei i) : ℂ) * g - (μ.real E₀ : ℂ) * g) := by ring
  rw [h4]
  refine (norm_add₃_le).trans_lt ?_
  rw [h3]
  rw [← hd] at hi
  have h5 : d * (1 + ‖g‖) = d + d * ‖g‖ := by ring
  linarith

end CovarianceLoss.ExternalLimit
