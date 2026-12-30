import CovarianceLoss.MartingaleArray.Stopping













namespace CovarianceLoss.MartingaleArray

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped Topology NNReal



theorem norm_integral_cexp_sub_le_measure {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S S' : Ω → ℝ} (hS : AEStronglyMeasurable S μ)
    (hS' : AEStronglyMeasurable S' μ) {B : Set Ω} (hB : NullMeasurableSet B μ)
    (h : ∀ᵐ ω ∂μ, ω ∉ B → S ω = S' ω) (t : ℝ) :
    ‖∫ ω, Complex.exp (((t * S ω : ℝ) : ℂ) * Complex.I) ∂μ -
        ∫ ω, Complex.exp (((t * S' ω : ℝ) : ℂ) * Complex.I) ∂μ‖ ≤ 2 * μ.real B := by
  have hc : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hi {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
      Integrable (fun ω => Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (hc.comp_aestronglyMeasurable hX) 1
      (.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← integral_sub (hi hS) (hi hS')]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator₀ hB) ?_).trans_eq ?_
  · filter_upwards [h] with ω hω
    by_cases h1 : ω ∈ B
    · rw [Set.indicator_of_mem h1]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      norm_num
    · rw [Set.indicator_of_notMem h1, hω h1, sub_self, norm_zero]
  · rw [integral_indicator₀ hB, setIntegral_const, smul_eq_mul, mul_comm]

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {Y : ∀ n, ℕ → Ω n → ℝ}
  {K : ℕ → ℕ} {w : ℝ≥0}

 
theorem tendsto_integral_compensatedExp (h : ∀ n, DifferenceRow (μ n) (ℱ n) (Y n)) {M : ℝ}
    (hM : ∀ n, ∀ᵐ ω ∂μ n, rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω ≤ M)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑ k ∈ range (K n), ∫ ω in {ω | ε ≤ |Y n k ω|}, Y n k ω ^ 2 ∂μ n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ‖∫ ω, compensatedExp t (rowSum (Y n) (K n) ω)
      (rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω) ∂μ n - 1‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : Tendsto (fun ε : ℝ => Real.exp (t ^ 2 / 2 * M) *
      ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * M)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun ε : ℝ => Real.exp (t ^ 2 / 2 * M) *
        ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * M) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h3
  obtain ⟨ε, hε1, hε0⟩ :=
    ((h1.eventually_lt_const (half_pos hδ)).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  have h4 := ((hL ε hε).const_mul (4 * t ^ 2 + t ^ 4 / 4 * M)).const_mul (Real.exp (t ^ 2 / 2 * M))
  rw [mul_zero, mul_zero] at h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually_lt_const (half_pos hδ))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h5 := (h n).norm_integral_compensatedExp_sub_one_le (hM n) t hε
  have h6 := hN n hn
  rw [mul_add] at h5
  linarith




theorem tendsto_integral_cexp_rowSum (h : ∀ n, DifferenceRow (μ n) (ℱ n) (Y n))
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ n {ω | ε ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ∑ k ∈ range (K n), ∫ ω in {ω | ε ≤ |Y n k ω|}, Y n k ω ^ 2 ∂μ n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp (((t * rowSum (Y n) (K n) ω : ℝ) : ℂ) * Complex.I) ∂μ n)
      atTop (𝓝 (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)) := by
  set M : ℝ := w + 1 with hMdef
  have hw := w.coe_nonneg
  have hM0 : 0 ≤ M := by linarith
  set Z : ∀ n, ℕ → Ω n → ℝ := fun n => stoppedRow (μ n) (ℱ n) (Y n) M with hZdef
  have hZ (n : ℕ) : DifferenceRow (μ n) (ℱ n) (Z n) := (h n).stopped M
  have hZM (n : ℕ) : ∀ᵐ ω ∂μ n, rowSum (predVar (μ n) (ℱ n) (Z n)) (K n) ω ≤ M :=
    (rowSum_predVar_stoppedRow_le (h n) hM0).mono fun ω hω => hω (K n)
  have hZ0 (n : ℕ) : ∀ᵐ ω ∂μ n, 0 ≤ rowSum (predVar (μ n) (ℱ n) (Z n)) (K n) ω :=
    (predVar_nonneg (μ n) (ℱ n) (Z n)).mono fun ω hω => sum_nonneg fun k _ => hω k
  have hVm (n : ℕ) := integrable_rowSum_predVar (μ := μ n) (ℱ := ℱ n) (Y := Y n) (K n)
  have hSm (X : ∀ n, ℕ → Ω n → ℝ) (hX : ∀ n, DifferenceRow (μ n) (ℱ n) (X n)) (n : ℕ) :
      AEStronglyMeasurable (rowSum (X n) (K n)) (μ n) :=
    (((hX n).stronglyMeasurable_rowSum (K n)).mono ((ℱ n).le _)).aestronglyMeasurable
  have hB (n : ℕ) (ε : ℝ) : NullMeasurableSet
      {ω | ε ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|} (μ n) :=
    nullMeasurableSet_le aemeasurable_const
      ((hVm n).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable
  have hle (n : ℕ) (ω : Ω n)
      (hω : ¬ 1 ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|) :
      rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω ≤ M := by
    linarith [(abs_lt.1 (not_le.1 hω)).2]
  have hmean : Tendsto (fun n => ∫ ω, |rowSum (predVar (μ n) (ℱ n) (Z n)) (K n) ω - w| ∂μ n) atTop
      (𝓝 0) := by
    refine tendsto_integral_abs_of_tendsto_measure (C := M) (fun n =>
      (integrable_rowSum_predVar (K n)).aestronglyMeasurable.sub aestronglyMeasurable_const)
      (fun n => ?_) fun ε hε => ?_
    · filter_upwards [hZM n, hZ0 n] with ω h1 h2
      rw [abs_le]
      constructor <;> linarith
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hv (min ε 1) (lt_min hε one_pos)) (fun _ => zero_le) fun n => ?_
      refine measure_mono_ae ?_
      filter_upwards [rowSum_stoppedRow_eq (h n) M] with ω h1 h2
      by_contra h3
      have h4 : ¬ min ε 1 ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w| := h3
      rw [min_le_iff, not_or] at h4
      have h5 : ε ≤ |rowSum (predVar (μ n) (ℱ n) (Z n)) (K n) ω - w| := h2
      rw [(h1 (K n) (hle n ω h4.2)).2] at h5
      exact h4.1 h5
  have hcomp := tendsto_integral_compensatedExp hZ hZM (fun ε hε =>
    squeeze_zero (fun n => sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _)
      (fun n => sum_le_sum fun k _ => truncated_stoppedRow_le (h n) M hε k) (hL ε hε)) t
  have hprob : Tendsto (fun n => 2 * (μ n).real
      {ω | 1 ≤ |rowSum (predVar (μ n) (ℱ n) (Y n)) (K n) ω - w|}) atTop (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv 1 one_pos)).const_mul 2
    rw [ENNReal.toReal_zero, mul_zero] at h1
    exact h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hall := hprob.add (hcomp.add ((hmean.const_mul (t ^ 2 / 2)).const_mul
    (Real.exp (t ^ 2 / 2 * M))))
  rw [mul_zero, mul_zero, add_zero, add_zero] at hall
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hall
  rw [← sub_add_sub_cancel _
    (∫ ω, Complex.exp (((t * rowSum (Z n) (K n) ω : ℝ) : ℂ) * Complex.I) ∂μ n) _]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_integral_cexp_sub_le_measure (hSm Y h n) (hSm Z hZ n) (hB n 1) ?_ t
    filter_upwards [rowSum_stoppedRow_eq (h n) M] with ω h1 h2
    exact (h1 (K n) (hle n ω h2)).1.symm
  · exact norm_integral_cexp_sub_le_of_compensatedExp (hSm Z hZ n) (integrable_rowSum_predVar (K n))
      (hZM n) hw (by linarith) t

end CovarianceLoss.MartingaleArray
